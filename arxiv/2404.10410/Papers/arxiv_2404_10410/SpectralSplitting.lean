module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, "On the Stability of
   Generalized Hyperbolic Operators", arXiv:2404.10410, https://arxiv.org/abs/2404.10410.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10410.Defs
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import PaperLib.Analysis.Spectral.HolomorphicProjection
import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Spectral Splitting and Contraction Bounds for Generalized Hyperbolic Operators

This module develops the operator-theoretic and spectral splitting results used in the proof of
Theorem `Main2` in Section 3 of Nilson C. Bernardes Jr., *"On the Stability
of Generalized Hyperbolic Operators"* (`arXiv:2404.10410`):

1. **Gelfand radius and power-decay bounds** (`Manuscript.tex:355-359`):
   `complexSpectrum_subset_ball_iff_gelfandRadius_lt_one`,
   `exists_pow_norm_le_of_complexSpectrum_subset_ball`, and `exists_gh_decay_constants`.
2. **The closed subspace `Y = M + T⁻¹(N)`** (`Manuscript.tex:353, 451, 504`):
   `ghSubspaceY`, `ghSubspaceY_def`, `mem_ghSubspaceY_iff`, `mem_ghSubspaceY_of_mem_left`,
   `mem_ghSubspaceY_of_apply_mem_right`, `mem_ghSubspaceY_iff_proj`, `isClosed_ghSubspaceY`,
   `eq_zero_of_mem_inf_comap`, `proj_left_eq_of_mem_ghSubspaceY`, and
   `proj_right_eq_of_mem_ghSubspaceY`.
3. **Hyperbolicity implies generalized hyperbolicity and `Y = X`** (`Manuscript.tex:244-265, 781`):
   `IsHyperbolic.isGeneralizedHyperbolic` (via Riesz spectral projections on the unit circle and
   complexification descent over `ℝ`), `IsHyperbolic.inf_map_eq_bot`, and
   `IsHyperbolic.ghSubspaceY_eq_top`.
4. **Non-hyperbolic generalized hyperbolic operators** (`Manuscript.tex:832-837`):
   `exists_ne_zero_fixedPoint_of_not_isHyperbolic`, constructing a nonzero fixed point
   `z = ∑_{n = -∞}^∞ T^n y` whenever `¬ IsHyperbolic T`.

## Main declarations

* `Papers.arxiv_2404_10410.complexSpectrum_subset_ball_iff_gelfandRadius_lt_one`
* `Papers.arxiv_2404_10410.exists_pow_norm_le_of_complexSpectrum_subset_ball`
* `Papers.arxiv_2404_10410.exists_gh_decay_constants`
* `Papers.arxiv_2404_10410.ghSubspaceY`, `Papers.arxiv_2404_10410.ghSubspaceY_def`
* `Papers.arxiv_2404_10410.mem_ghSubspaceY_iff`
* `Papers.arxiv_2404_10410.mem_ghSubspaceY_iff_proj`
* `Papers.arxiv_2404_10410.isClosed_ghSubspaceY`
* `Papers.arxiv_2404_10410.IsHyperbolic.isGeneralizedHyperbolic`
* `Papers.arxiv_2404_10410.IsHyperbolic.inf_map_eq_bot`
* `Papers.arxiv_2404_10410.IsHyperbolic.ghSubspaceY_eq_top`
* `Papers.arxiv_2404_10410.exists_ne_zero_fixedPoint_of_not_isHyperbolic`

## Source correspondence

* `Manuscript.tex`:
  - Lines 244–265: `IsHyperbolic.isGeneralizedHyperbolic`.
  - Lines 351–359: `ghSubspaceY`, `isClosed_ghSubspaceY`, `exists_gh_decay_constants`.
  - Lines 451, 504: `mem_ghSubspaceY_iff_proj`, `eq_zero_of_mem_inf_comap`,
    `proj_left_eq_of_mem_ghSubspaceY`, `proj_right_eq_of_mem_ghSubspaceY`.
  - Line 781: `IsHyperbolic.inf_map_eq_bot`, `IsHyperbolic.ghSubspaceY_eq_top`.
  - Lines 832–837: `exists_ne_zero_fixedPoint_of_not_isHyperbolic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2404_10410

/-! ### Spectral radius and Gelfand radius contraction over `[RCLike 𝕜]` -/

section SpectralRadius

private theorem spectrum_subset_ball_iff_gelfandRadius_lt_one_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : E →L[ℂ] E) :
    _root_.spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1 ↔ gelfandRadius B < 1 := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hB0 : B = 0 := Subsingleton.elim B 0
    have hgr0 : gelfandRadius B = 0 := by
      refine le_antisymm ?_ (gelfandRadius_nonneg B)
      calc gelfandRadius B ≤ ‖B‖ := gelfandRadius_le_norm B
        _ = 0 := by simp [hB0]
    have hspec : _root_.spectrum ℂ B = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      apply hz
      refine ⟨⟨1, 1, mul_one 1, one_mul 1⟩, Subsingleton.elim _ _⟩
    simp [hgr0]
  · have : Nontrivial (E →L[ℂ] E) := inferInstance
    constructor
    · intro hB
      have hsr : spectralRadius ℂ B < (1 : ℝ≥0) := by
        refine _root_.spectrum.spectralRadius_lt_of_forall_lt B fun z hz ↦ ?_
        have hzb : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hB hz
        exact_mod_cast hzb
      rw [_root_.spectrum.spectralRadius_eq_gelfandRadius B] at hsr
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hsr)
    · intro hg z hz
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hq : z ∈ quasispectrum ℂ B := by
          rw [quasispectrum_eq_spectrum_union_zero]
          exact Or.inl hz
        have hle : ENNReal.ofReal ‖z‖ ≤ spectralRadius ℂ B :=
          (ENNReal.ofReal_coe_nnreal (p := ‖z‖₊)).trans_le (le_iSup₂_of_le z hq le_rfl)
        rw [_root_.spectrum.spectralRadius_eq_gelfandRadius B] at hle
        have hznorm : ‖z‖ ≤ gelfandRadius B :=
          (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg B)).mp hle
        simpa [Metric.mem_ball] using hznorm.trans_lt hg

private lemma norm_restrictScalars_pow
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) (n : ℕ) :
    let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ‖(T.restrictScalars ℝ) ^ n‖ = ‖T ^ n‖ := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have happ : ∀ (k : ℕ) (x : X), ((T.restrictScalars ℝ) ^ k) x = (T ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change T (((T.restrictScalars ℝ) ^ k) x) = T ((T ^ k) x)
      rw [ih x]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [happ n x]
    exact (T ^ n).le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← happ n x]
    exact ((T.restrictScalars ℝ) ^ n).le_opNorm x

private lemma norm_complexRingEquiv_symm {𝕜 : Type*} [RCLike 𝕜]
    (hIm : RCLike.im (RCLike.I : 𝕜) = 1) (c : ℂ) :
    ‖(RCLike.complexRingEquiv hIm).symm c‖ = ‖c‖ :=
  (RCLike.complexLinearIsometryEquiv hIm).symm.norm_map c

private lemma norm_toComplexCLM_pow
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hIm : RCLike.im (RCLike.I : 𝕜) = 1) (T : X →L[𝕜] X) (n : ℕ) :
    let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    ‖(toComplexCLM hIm T) ^ n‖ = ‖T ^ n‖ := by
  let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
  let : NormedSpace ℂ X :=
    { norm_smul_le := fun c x ↦ by
        rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
          norm_complexRingEquiv_symm hIm c] }
  have happ : ∀ (k : ℕ) (x : X), ((toComplexCLM hIm T) ^ k) x = (T ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change toComplexCLM hIm T (((toComplexCLM hIm T) ^ k) x) = T ((T ^ k) x)
      rw [ih x]
      rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [happ n x]
    exact (T ^ n).le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← happ n x]
    exact ((toComplexCLM hIm T) ^ n).le_opNorm x

/-- The complex spectrum of `T : X →L[𝕜] X` lies inside the open unit disc `Metric.ball 0 1`
if and only if its Gelfand spectral radius is strictly less than `1` (`Manuscript.tex:355-359`). -/
theorem complexSpectrum_subset_ball_iff_gelfandRadius_lt_one
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : X →L[𝕜] X) :
    complexSpectrum T ⊆ Metric.ball (0 : ℂ) 1 ↔ gelfandRadius T < 1 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hIm
  · let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    rw [complexSpectrum_eq_of_I_eq_zero hI T,
      spectrum_subset_ball_iff_gelfandRadius_lt_one_complex (T.restrictScalars ℝ).complexify,
      ContinuousLinearMap.gelfandRadius_complexify (T.restrictScalars ℝ)]
    have hgr : gelfandRadius (T.restrictScalars ℝ) = gelfandRadius T :=
      gelfandRadius_eq_of_norm_pow_eq (norm_restrictScalars_pow T)
    rw [hgr]
  · let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    rw [complexSpectrum_eq_of_im_I_eq_one hIm T,
      spectrum_subset_ball_iff_gelfandRadius_lt_one_complex (toComplexCLM hIm T)]
    have hgr : gelfandRadius (toComplexCLM hIm T) = gelfandRadius T :=
      gelfandRadius_eq_of_norm_pow_eq (norm_toComplexCLM_pow hIm T)
    rw [hgr]

/-- If `complexSpectrum T ⊆ Metric.ball 0 1`, then there exist `a ≥ 1` and `t ∈ (0, 1)` such that
`‖(T ^ n) x‖ ≤ a * t ^ n * ‖x‖` for all `n : ℕ` and `x : X`. -/
theorem exists_pow_norm_le_of_complexSpectrum_subset_ball
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {T : X →L[𝕜] X} (hT : complexSpectrum T ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ (a t : ℝ), 1 ≤ a ∧ 0 < t ∧ t < 1 ∧ ∀ (n : ℕ) (x : X), ‖(T ^ n) x‖ ≤ a * t ^ n * ‖x‖ := by
  have hg : gelfandRadius T < 1 :=
    (complexSpectrum_subset_ball_iff_gelfandRadius_lt_one T).mp hT
  have hgnn : 0 ≤ gelfandRadius T := gelfandRadius_nonneg T
  let t : ℝ := (gelfandRadius T + 1) / 2
  have hgt : gelfandRadius T < t := by dsimp only [t]; linarith
  have ht0 : 0 < t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T (r := t) hgt
  refine ⟨max 1 C, t, le_max_left 1 C, ht0, ht1, fun n x ↦ ?_⟩
  have h1 : ‖(T ^ n) x‖ ≤ ‖T ^ n‖ * ‖x‖ := (T ^ n).le_opNorm x
  have h2 : ‖T ^ n‖ * ‖x‖ ≤ (C * t ^ n) * ‖x‖ :=
    mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x)
  have h3 : (C * t ^ n) * ‖x‖ ≤ (max 1 C * t ^ n) * ‖x‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg ht0.le n))
      (norm_nonneg x)
  calc ‖(T ^ n) x‖ ≤ ‖T ^ n‖ * ‖x‖ := h1
    _ ≤ (C * t ^ n) * ‖x‖ := h2
    _ ≤ max 1 C * t ^ n * ‖x‖ := by simpa [mul_assoc] using h3

private lemma coe_restrictInvariant_pow_apply
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X ≃L[𝕜] X) (W : Submodule 𝕜 X) (hW : ∀ x ∈ W, (T : X →L[𝕜] X) x ∈ W)
    (n : ℕ) (y : W) :
    (((restrictInvariant (T : X →L[𝕜] X) W hW ^ n) y : W) : X) =
      ((T ^ n : X ≃L[𝕜] X) (y : X)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    have hstep : (((restrictInvariant (T : X →L[𝕜] X) W hW *
        restrictInvariant (T : X →L[𝕜] X) W hW ^ n) y : W) : X) =
        (T : X →L[𝕜] X) (((restrictInvariant (T : X →L[𝕜] X) W hW ^ n) y : W) : X) :=
      coe_restrictInvariant_apply (T : X →L[𝕜] X) W hW _
    rw [hstep, ih]
    rfl

/-- Simultaneous exponential decay constants `a ≥ 1` and `t ∈ (0, 1)` for `T^n` on `M` and
`T^{-n}` on `N` under `(GH1)`–`(GH2)` (`Manuscript.tex:355-359`). -/
theorem exists_gh_decay_constants
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hMcl : IsClosed (M : Set X)) (hNcl : IsClosed (N : Set X))
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆
      Metric.ball (0 : ℂ) 1) :
    ∃ (a t : ℝ), 1 ≤ a ∧ 0 < t ∧ t < 1 ∧
      (∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖) ∧
      (∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖) := by
  have : CompleteSpace M := hMcl.completeSpace_coe
  have : CompleteSpace N := hNcl.completeSpace_coe
  obtain ⟨a₁, t₁, ha₁, ht₁0, ht₁1, hdec₁⟩ :=
    exists_pow_norm_le_of_complexSpectrum_subset_ball hMspec
  obtain ⟨a₂, t₂, ha₂, ht₂0, ht₂1, hdec₂⟩ :=
    exists_pow_norm_le_of_complexSpectrum_subset_ball hNspec
  refine ⟨max a₁ a₂, max t₁ t₂, le_trans ha₁ (le_max_left a₁ a₂),
    lt_of_lt_of_le ht₁0 (le_max_left t₁ t₂), max_lt ht₁1 ht₂1, ?_, ?_⟩
  · intro n y hy
    rw [← coe_restrictInvariant_pow_apply T M hM n ⟨y, hy⟩]
    have hcoef : a₁ * t₁ ^ n ≤ max a₁ a₂ * (max t₁ t₂) ^ n :=
      mul_le_mul (le_max_left a₁ a₂) (pow_le_pow_left₀ ht₁0.le (le_max_left t₁ t₂) n)
        (pow_nonneg ht₁0.le n) (zero_le_one.trans (ha₁.trans (le_max_left a₁ a₂)))
    exact (hdec₁ n ⟨y, hy⟩).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg y))
  · intro n z hz
    rw [← coe_restrictInvariant_pow_apply T.symm N hN n ⟨z, hz⟩]
    have hcoef : a₂ * t₂ ^ n ≤ max a₁ a₂ * (max t₁ t₂) ^ n :=
      mul_le_mul (le_max_right a₁ a₂) (pow_le_pow_left₀ ht₂0.le (le_max_right t₁ t₂) n)
        (pow_nonneg ht₂0.le n) (zero_le_one.trans (ha₂.trans (le_max_right a₁ a₂)))
    exact (hdec₂ n ⟨z, hz⟩).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg z))

end SpectralRadius

/-! ### Closed subspace `Y = M + T⁻¹(N)` -/

section SubspaceY

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The subspace `Y = M + T⁻¹(N) = M ⊔ N.comap T` (`Manuscript.tex:353`). -/
@[expose] def ghSubspaceY (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) : Submodule 𝕜 X :=
  M ⊔ N.comap (T : X →ₗ[𝕜] X)

/-- Definitional unfolding of `ghSubspaceY`. -/
theorem ghSubspaceY_def (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) :
    ghSubspaceY T M N = M ⊔ N.comap (T : X →ₗ[𝕜] X) :=
  rfl

/-- Characterization of membership in `ghSubspaceY T M N`. -/
theorem mem_ghSubspaceY_iff {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X} {x : X} :
    x ∈ ghSubspaceY T M N ↔ ∃ m ∈ M, ∃ w : X, T w ∈ N ∧ x = m + w := by
  rw [ghSubspaceY_def, Submodule.mem_sup]
  exact ⟨fun ⟨m, hm, w, hw, h⟩ ↦ ⟨m, hm, w, hw, h.symm⟩,
    fun ⟨m, hm, w, hw, h⟩ ↦ ⟨m, hm, w, hw, h.symm⟩⟩

/-- Every element of `M` lies in `ghSubspaceY T M N`. -/
theorem mem_ghSubspaceY_of_mem_left {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X} {m : X}
    (hm : m ∈ M) : m ∈ ghSubspaceY T M N :=
  Submodule.mem_sup_left hm

/-- Every element `w` with `T w ∈ N` lies in `ghSubspaceY T M N`. -/
theorem mem_ghSubspaceY_of_apply_mem_right {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X} {w : X}
    (hw : T w ∈ N) : w ∈ ghSubspaceY T M N :=
  Submodule.mem_sup_right hw

/-- When `T⁻¹(N) ⊆ N`, we have `T⁻¹(N) ≤ N`. -/
theorem comap_le_of_symm_invariant {T : X ≃L[𝕜] X} {N : Submodule 𝕜 X}
    (hN : ∀ z ∈ N, T.symm z ∈ N) :
    N.comap (T : X →ₗ[𝕜] X) ≤ N := fun w hw ↦ by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hN (T w) hw

/-- Projection characterization of `Y = M + T⁻¹(N)` (`Manuscript.tex:451, 504`):
`x ∈ Y` if and only if `P_N(x) ∈ T⁻¹(N)`. -/
theorem mem_ghSubspaceY_iff_proj {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) (hN : ∀ z ∈ N, T.symm z ∈ N) (x : X) :
    x ∈ ghSubspaceY T M N ↔ (N.projectionL M hcompl.symm x) ∈ N.comap (T : X →ₗ[𝕜] X) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨m, hm, w, hw, rfl⟩ := mem_ghSubspaceY_iff.mp hx
    have hproj : N.projectionL M hcompl.symm (m + w) = w := by
      rw [map_add, Submodule.projectionL_apply_right hcompl.symm ⟨m, hm⟩,
        Submodule.projectionL_apply_left hcompl.symm ⟨w, comap_le_of_symm_invariant hN hw⟩,
        zero_add]
    rwa [hproj]
  · rw [(Submodule.projectionL_add_projectionL_eq_self hcompl x).symm]
    exact Submodule.add_mem_sup (Submodule.projectionL_apply_mem hcompl x) hx

/-- The subspace `Y = M + T⁻¹(N)` is closed in `X` (`Manuscript.tex:351`). -/
theorem isClosed_ghSubspaceY {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) (hN : ∀ z ∈ N, T.symm z ∈ N) :
    IsClosed (ghSubspaceY T M N : Set X) := by
  have heq : (ghSubspaceY T M N : Set X) =
      (N.projectionL M hcompl.symm) ⁻¹' ((T : X →L[𝕜] X) ⁻¹' (N : Set X)) :=
    Set.ext (mem_ghSubspaceY_iff_proj hcompl hN)
  rw [heq]
  exact (hcompl.symm.isClosed.preimage (T : X →L[𝕜] X).continuous).preimage
    (N.projectionL M hcompl.symm).continuous

/-- `M ∩ T⁻¹(N) = {0}` when `M ∩ N = {0}` and `T⁻¹(N) ⊆ N`. -/
theorem eq_zero_of_mem_inf_comap {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) (hN : ∀ z ∈ N, T.symm z ∈ N)
    {x : X} (hxM : x ∈ M) (hxTN : T x ∈ N) : x = 0 :=
  (Submodule.disjoint_def.mp hcompl.isCompl.disjoint) x hxM (comap_le_of_symm_invariant hN hxTN)

/-- For `m ∈ M` and `T w ∈ N`, `P_M(m + w) = m`. -/
theorem proj_left_eq_of_mem_ghSubspaceY {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) (hN : ∀ z ∈ N, T.symm z ∈ N)
    {m w : X} (hm : m ∈ M) (hw : T w ∈ N) :
    M.projectionL N hcompl (m + w) = m := by
  rw [map_add, Submodule.projectionL_apply_left hcompl ⟨m, hm⟩,
    Submodule.projectionL_apply_right hcompl ⟨w, comap_le_of_symm_invariant hN hw⟩, add_zero]

/-- For `m ∈ M` and `T w ∈ N`, `P_N(m + w) = w`. -/
theorem proj_right_eq_of_mem_ghSubspaceY {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) (hN : ∀ z ∈ N, T.symm z ∈ N)
    {m w : X} (hm : m ∈ M) (hw : T w ∈ N) :
    N.projectionL M hcompl.symm (m + w) = w := by
  rw [map_add, Submodule.projectionL_apply_right hcompl.symm ⟨m, hm⟩,
    Submodule.projectionL_apply_left hcompl.symm ⟨w, comap_le_of_symm_invariant hN hw⟩, zero_add]

end SubspaceY

/-! ### Hyperbolicity implies generalized hyperbolicity and `Y = X` -/

section HyperbolicToGH

private lemma resolventSet_subset_of_conj_cle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (A₁ : E →L[ℂ] E) (A₂ : F →L[ℂ] F)
    (hconj : ∀ x, e (A₁ x) = A₂ (e x)) :
    _root_.resolventSet ℂ A₁ ⊆ _root_.resolventSet ℂ A₂ := by
  rintro μ ⟨u, hu⟩
  refine ⟨⟨e.toContinuousLinearMap ∘L u.val ∘L e.symm.toContinuousLinearMap,
    e.toContinuousLinearMap ∘L u.inv ∘L e.symm.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    have hval : (u : E →L[ℂ] E) (u.inv (e.symm z)) = e.symm z :=
      DFunLike.congr_fun u.val_inv (e.symm z)
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, one_apply_eq_self]
    rw [e.symm_apply_apply, hval, e.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    have hval : u.inv ((u : E →L[ℂ] E) (e.symm z)) = e.symm z :=
      DFunLike.congr_fun u.inv_val (e.symm z)
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, one_apply_eq_self]
    rw [e.symm_apply_apply, hval, e.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 : e ((u : E →L[ℂ] E) (e.symm z)) = e ((μ • 1 - A₁) (e.symm z)) :=
      congrArg (fun f : E →L[ℂ] E ↦ e (f (e.symm z))) hu
    simpa [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      hconj, e.apply_symm_apply] using h1

private lemma spectrum_eq_of_conj_cle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (A₁ : E →L[ℂ] E) (A₂ : F →L[ℂ] F)
    (hconj : ∀ x, e (A₁ x) = A₂ (e x)) :
    _root_.spectrum ℂ A₁ = _root_.spectrum ℂ A₂ := by
  have hconj' : ∀ y, e.symm (A₂ y) = A₁ (e.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])
  ext μ
  simp only [_root_.spectrum.mem_iff]
  exact not_congr
    ⟨fun h ↦ resolventSet_subset_of_conj_cle e A₁ A₂ hconj h,
     fun h ↦ resolventSet_subset_of_conj_cle e.symm A₂ A₁ hconj' h⟩

private lemma inv_spectrum_subset_ball_of_compl_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : (E →L[ℂ] E)ˣ)
    (hsub : ∀ z ∈ _root_.spectrum ℂ (u : E →L[ℂ] E), z ∉ Metric.closedBall (0 : ℂ) 1) :
    _root_.spectrum ℂ (↑u⁻¹ : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1 := by
  intro w hw
  have hw_ne : w ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) 0 - (↑u⁻¹ : E →L[ℂ] E)) := by
      simp
    exact hw hu
  have hwinv_mem : w⁻¹ ∈ _root_.spectrum ℂ (u : E →L[ℂ] E) := by
    have hiff := _root_.spectrum.inv₀_mem_inv_iff (R := ℂ) (a := u) (r := w⁻¹)
    rw [inv_inv] at hiff
    exact hiff.mp hw
  have hgt : 1 < ‖w⁻¹‖ := by
    by_contra hle
    exact hsub w⁻¹ hwinv_mem (Metric.mem_closedBall.mpr (by simpa using not_lt.mp hle))
  rw [norm_inv] at hgt
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  rw [one_lt_inv₀ hwpos] at hgt
  simpa [Metric.mem_ball] using hgt

private lemma isSpectralCycle_circleCycle_zero_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} (hres : Metric.sphere (0 : ℂ) 1 ⊆ _root_.resolventSet ℂ B) :
    (B.toLinearMap.toPMap ⊤).IsSpectralCycle
      (_root_.spectrum ℂ B ∩ Metric.ball (0 : ℂ) 1) (TauCeti.Contour.circleCycle 0 1) := by
  have hcl : Metric.closedBall (0 : ℂ) 1 ∩ _root_.spectrum ℂ B =
      _root_.spectrum ℂ B ∩ Metric.ball (0 : ℂ) 1 := by
    ext z
    refine ⟨fun ⟨hcb, hsp⟩ ↦ ⟨hsp, Metric.mem_ball.mpr
      (lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) fun heq ↦
        (_root_.spectrum.mem_iff.mp hsp) (hres (Metric.mem_sphere.mpr heq)))⟩,
      fun ⟨hsp, hb⟩ ↦ ⟨Metric.ball_subset_closedBall hb, hsp⟩⟩
  have hspec_closed : IsClosed (_root_.spectrum ℂ B) := _root_.spectrum.isClosed B
  have hsdiff : _root_.spectrum ℂ B \ (_root_.spectrum ℂ B ∩ Metric.ball (0 : ℂ) 1) =
      _root_.spectrum ℂ B ∩ (Metric.ball (0 : ℂ) 1)ᶜ := by
    ext z; simp [and_comm]
  refine ⟨?_, ?_, hcl ▸ (isCompact_closedBall 0 1).inter_right hspec_closed, ?_,
    fun w hw ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp hw.2), ?_⟩
  · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
      abs_of_pos zero_lt_one]
    exact fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ _).mpr (hres hz)
  · rw [ContinuousLinearMap.spectrum_toPMap_top]
    exact inter_subset_left
  · rw [ContinuousLinearMap.spectrum_toPMap_top, hsdiff]
    exact hspec_closed.inter Metric.isOpen_ball.isClosed_compl
  · intro w hw
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hw
    have hnot : w ∉ Metric.closedBall (0 : ℂ) 1 := fun hcb ↦ hw.2 (hcl ▸ ⟨hcb, hw.1⟩)
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
      (not_le.mp (by simpa [Metric.mem_closedBall] using hnot))

private lemma circleRieszProjection_invariance_of_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : E ≃L[ℂ] E)
    (hB : Disjoint (_root_.spectrum ℂ (B : E →L[ℂ] E)) (Metric.sphere (0 : ℂ) 1)) :
    let P := ContinuousLinearMap.circleRieszProjection (B : E →L[ℂ] E) 0 1
    (∀ x ∈ LinearMap.range P.toLinearMap, B x ∈ LinearMap.range P.toLinearMap) ∧
      (∀ x ∈ LinearMap.ker P.toLinearMap, B.symm x ∈ LinearMap.ker P.toLinearMap) := by
  intro P
  have hres : Metric.sphere (0 : ℂ) 1 ⊆ _root_.resolventSet ℂ (B : E →L[ℂ] E) := fun z hz ↦
    not_not.mp ((_root_.spectrum.mem_iff.not).mp (Set.disjoint_right.mp hB hz))
  have hcomm : P * (B : E →L[ℂ] E) = (B : E →L[ℂ] E) * P :=
    ContinuousLinearMap.circleRieszProjection_mul_comm zero_lt_one hres
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨B u, DFunLike.congr_fun hcomm u⟩
  · intro x hx
    change P (B.symm x) = 0
    apply B.injective
    have h1 : B (P (B.symm x)) = ((B : E →L[ℂ] E) * P) (B.symm x) := rfl
    rw [h1, ← hcomm]
    change P (B (B.symm x)) = B 0
    rw [B.apply_symm_apply, B.map_zero]
    exact hx

private theorem exists_riesz_splitting_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : E ≃L[ℂ] E)
    (hB : Disjoint (_root_.spectrum ℂ (B : E →L[ℂ] E)) (Metric.sphere (0 : ℂ) 1)) :
    let P := ContinuousLinearMap.circleRieszProjection (B : E →L[ℂ] E) 0 1
    let M := LinearMap.range P.toLinearMap
    let N := LinearMap.ker P.toLinearMap
    Submodule.IsTopCompl M N ∧
      (∀ x ∈ M, B x ∈ M) ∧ (∀ x ∈ N, B.symm x ∈ N) ∧
      _root_.spectrum ℂ (restrictInvariant (B : E →L[ℂ] E) M
        (circleRieszProjection_invariance_of_disjoint B hB).1) ⊆ Metric.ball (0 : ℂ) 1 ∧
      _root_.spectrum ℂ (restrictInvariant (B.symm : E →L[ℂ] E) N
        (circleRieszProjection_invariance_of_disjoint B hB).2) ⊆ Metric.ball (0 : ℂ) 1 := by
  intro P M N
  have hres : Metric.sphere (0 : ℂ) 1 ⊆ _root_.resolventSet ℂ (B : E →L[ℂ] E) := fun z hz ↦
    not_not.mp ((_root_.spectrum.mem_iff.not).mp (Set.disjoint_right.mp hB hz))
  have hP_idem : IsIdempotentElem P :=
    ContinuousLinearMap.circleRieszProjection_mul_self zero_lt_one hres
  have hcomm : P * (B : E →L[ℂ] E) = (B : E →L[ℂ] E) * P :=
    ContinuousLinearMap.circleRieszProjection_mul_comm zero_lt_one hres
  obtain ⟨hM, hN⟩ := circleRieszProjection_invariance_of_disjoint B hB
  have hNB : ∀ x ∈ N, B x ∈ N := by
    intro x hx
    change P (B x) = 0
    have h1 : P (B x) = (P * (B : E →L[ℂ] E)) x := rfl
    rw [h1, hcomm]
    change B (P x) = 0
    rw [show P x = 0 from hx, B.map_zero]
  have hC := isSpectralCycle_circleCycle_zero_one hres
  have hP_eq : P = ((B : E →L[ℂ] E).toLinearMap.toPMap ⊤).rieszProjection
      (TauCeti.Contour.circleCycle 0 1) :=
    ContinuousLinearMap.circleRieszProjection_eq_rieszProjection zero_le_one hres
  let M' := LinearMap.range (((B : E →L[ℂ] E).toLinearMap.toPMap ⊤).rieszProjection
    (TauCeti.Contour.circleCycle 0 1)).toLinearMap
  let N' := LinearMap.ker (((B : E →L[ℂ] E).toLinearMap.toPMap ⊤).rieszProjection
    (TauCeti.Contour.circleCycle 0 1)).toLinearMap
  have hM_eq : M = M' := by dsimp only [M, M']; rw [hP_eq]
  have hN_eq : N = N' := by dsimp only [N, N']; rw [hP_eq]
  refine ⟨ContinuousLinearMap.IsIdempotentElem.isTopCompl hP_idem, hM, hN, ?_, ?_⟩
  · have hM' : ∀ x ∈ M', B x ∈ M' := hM_eq ▸ hM
    let eM : M ≃L[ℂ] M' :=
      { toFun := fun y ↦ ⟨(y : E), hM_eq ▸ y.2⟩, invFun := fun y ↦ ⟨(y : E), hM_eq.symm ▸ y.2⟩,
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
        map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl,
        continuous_toFun := continuous_subtype_val.subtype_mk _,
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have hop_eq : restrictInvariant (B : E →L[ℂ] E) M' hM' = LinearPMap.spectralPartOnRange hC := by
      ext y
      rw [coe_restrictInvariant_apply (B : E →L[ℂ] E) M' hM',
        LinearPMap.coe_spectralPartOnRange_apply]
      rfl
    have hconj : ∀ y : M, eM (restrictInvariant (B : E →L[ℂ] E) M hM y) =
        LinearPMap.spectralPartOnRange hC (eM y) := fun y ↦ by
      rw [← hop_eq]; exact Subtype.ext rfl
    rw [spectrum_eq_of_conj_cle eM _ _ hconj, LinearPMap.spectrum_spectralPartOnRange hC]
    exact inter_subset_right
  · have hNB' : ∀ x ∈ N', B x ∈ N' := hN_eq ▸ hNB
    let B_N := restrictInvariant (B : E →L[ℂ] E) N' hNB'
    let B_N_inv := restrictInvariant (B.symm : E →L[ℂ] E) N' (hN_eq ▸ hN)
    have hpmap_eq : (B_N.toLinearMap.toPMap ⊤) =
        LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
      ext x
      · rw [LinearPMap.mem_spectralPartOnKer_domain]; rfl
      · rw [LinearPMap.coe_spectralPartOnKer_apply]; rfl
    have hspec_BN : _root_.spectrum ℂ B_N =
        _root_.spectrum ℂ (B : E →L[ℂ] E) \ Metric.ball (0 : ℂ) 1 := by
      rw [← ContinuousLinearMap.spectrum_toPMap_top B_N, hpmap_eq,
        LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top]
      ext z; simp [and_comm]
    let eN : N ≃L[ℂ] N' :=
      { toFun := fun y ↦ ⟨(y : E), hN_eq ▸ y.2⟩, invFun := fun y ↦ ⟨(y : E), hN_eq.symm ▸ y.2⟩,
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
        map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl,
        continuous_toFun := continuous_subtype_val.subtype_mk _,
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    rw [spectrum_eq_of_conj_cle eN _ B_N_inv fun _ ↦ Subtype.ext rfl]
    let u : (N' →L[ℂ] N')ˣ :=
      { val := B_N, inv := B_N_inv,
        val_inv := ContinuousLinearMap.ext fun x ↦ Subtype.ext (B.apply_symm_apply (x : E)),
        inv_val := ContinuousLinearMap.ext fun x ↦ Subtype.ext (B.symm_apply_apply (x : E)) }
    refine inv_spectrum_subset_ball_of_compl_closedBall u fun z hz hcb ↦ ?_
    rw [hspec_BN] at hz
    have heq1 : ‖z‖ = 1 := le_antisymm (by simpa [Metric.mem_closedBall] using hcb)
      (not_lt.mp (by simpa [Metric.mem_ball] using hz.2))
    exact Set.disjoint_right.mp hB (Metric.mem_sphere.mpr (by simpa using heq1)) hz.1

private lemma conj_resolvent_complexify
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) {s : ℂ} (hs : s ∈ _root_.resolventSet ℂ T.complexify)
    (w : TauCeti.Complexification X) :
    TauCeti.Complexification.conj X
        (_root_.resolvent T.complexify (starRingEnd ℂ s) (TauCeti.Complexification.conj X w)) =
      _root_.resolvent T.complexify s w := by
  have hconj_s : starRingEnd ℂ s ∈ _root_.resolventSet ℂ T.complexify :=
    (ContinuousLinearMap.conj_mem_resolventSet_complexify_iff T s).mpr hs
  let u := _root_.resolvent T.complexify (starRingEnd ℂ s) (TauCeti.Complexification.conj X w)
  have hu_sub : (starRingEnd ℂ s) • u - T.complexify u = TauCeti.Complexification.conj X w := by
    have hmul : (algebraMap ℂ _ (starRingEnd ℂ s) - T.complexify) *
        _root_.resolvent T.complexify (starRingEnd ℂ s) = 1 := by
      rw [_root_.spectrum.resolvent_eq hconj_s]
      exact hconj_s.unit.mul_inv
    simpa [Algebra.algebraMap_eq_smul_one] using
      DFunLike.congr_fun hmul (TauCeti.Complexification.conj X w)
  have hconj_eq : (algebraMap ℂ (TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) s -
      T.complexify) (TauCeti.Complexification.conj X u) = w := by
    have h1 := congrArg (TauCeti.Complexification.conj X) hu_sub
    rw [(TauCeti.Complexification.conj X).map_sub, (TauCeti.Complexification.conj X).map_smulₛₗ,
      starRingEnd_self_apply, TauCeti.Complexification.conj_complexify T u,
      TauCeti.Complexification.conj_conj] at h1
    simpa [Algebra.algebraMap_eq_smul_one] using h1
  have hmul_s : _root_.resolvent T.complexify s *
      (algebraMap ℂ _ s - T.complexify) = 1 := by
    rw [_root_.spectrum.resolvent_eq hs]
    exact hs.unit.inv_mul
  have h2 := DFunLike.congr_fun hmul_s (TauCeti.Complexification.conj X u)
  change _root_.resolvent T.complexify s
      ((algebraMap ℂ _ s - T.complexify) (TauCeti.Complexification.conj X u)) =
    TauCeti.Complexification.conj X u at h2
  rw [hconj_eq] at h2
  exact h2.symm

private lemma conj_circleRieszProjection_complexify
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X)
    (hres : Metric.sphere (0 : ℂ) 1 ⊆ _root_.resolventSet ℂ T.complexify)
    (z : TauCeti.Complexification X) :
    TauCeti.Complexification.conj X
        (ContinuousLinearMap.circleRieszProjection T.complexify 0 1
          (TauCeti.Complexification.conj X z)) =
      ContinuousLinearMap.circleRieszProjection T.complexify 0 1 z := by
  let conjR : TauCeti.Complexification X →L[ℝ] TauCeti.Complexification X :=
    { toLinearMap :=
        { toFun := TauCeti.Complexification.conj X
          map_add' := (TauCeti.Complexification.conj X).map_add
          map_smul' := fun r w ↦ by
            simpa using (TauCeti.Complexification.conj X).map_smulₛₗ (r : ℂ) w }
      cont := by
        rw [← TauCeti.Complexification.coe_conjCLE]
        exact (TauCeti.Complexification.conjCLE X).continuous }
  have hconjR : ∀ w, conjR w = TauCeti.Complexification.conj X w := fun _ ↦ rfl
  have hres_cont : ContinuousOn (fun s : ℂ ↦ _root_.resolvent T.complexify s)
      (Metric.sphere 0 1) := fun s hs ↦ by
    have hu : IsUnit (algebraMap ℂ _ s - T.complexify) := hres hs
    have hca : ContinuousAt Ring.inverse (algebraMap ℂ _ s - T.complexify) := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hu.unit
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hca
      (((algebraMapCLM ℂ _).continuous.sub continuous_const).continuousWithinAt)
  have hcont_op : ∀ (φ : ℝ → ℝ) (hφ : Continuous φ),
      Continuous (fun θ : ℝ ↦
        deriv (circleMap 0 1) (φ θ) • _root_.resolvent T.complexify (circleMap 0 1 (φ θ))) := by
    intro φ hφ
    have hderiv : ∀ θ : ℝ, deriv (circleMap 0 1) θ = circleMap 0 1 θ * Complex.I := fun θ ↦ by
      simp [deriv_circleMap]
    simp_rw [hderiv]
    exact (((continuous_circleMap 0 1).comp hφ).mul continuous_const).smul
      (hres_cont.comp_continuous ((continuous_circleMap 0 1).comp hφ)
        fun θ ↦ circleMap_mem_sphere 0 zero_le_one _)
  simp only [ContinuousLinearMap.circleRieszProjection_def, smul_apply, circleIntegral]
  have happ_eval : ∀ w : TauCeti.Complexification X,
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 1) θ • _root_.resolvent T.complexify (circleMap 0 1 θ)) w =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 1) θ • _root_.resolvent T.complexify (circleMap 0 1 θ) w := fun w ↦
    ((ContinuousLinearMap.apply ℂ (TauCeti.Complexification X) w).intervalIntegral_comp_comm
      ((hcont_op id continuous_id).intervalIntegrable 0 (2 * Real.pi))).symm
  rw [happ_eval (TauCeti.Complexification.conj X z), happ_eval z]
  have hint_eq : (∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 1) θ •
        _root_.resolvent T.complexify (circleMap 0 1 θ) (TauCeti.Complexification.conj X z)) =
      conjR (∫ θ in (0 : ℝ)..2 * Real.pi,
        -(deriv (circleMap 0 1) (2 * Real.pi - θ) •
          _root_.resolvent T.complexify (circleMap 0 1 (2 * Real.pi - θ)) z)) := by
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦
        -(deriv (circleMap 0 1) (2 * Real.pi - θ) •
          _root_.resolvent T.complexify (circleMap 0 1 (2 * Real.pi - θ)) z))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (((hcont_op (fun θ ↦ 2 * Real.pi - θ)
        (continuous_const.sub continuous_id)).eval_const z).neg).intervalIntegrable 0 (2 * Real.pi)
    rw [← conjR.intervalIntegral_comp_comm hint2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hconjR, map_neg, (TauCeti.Complexification.conj X).map_smulₛₗ]
    have hmap_conj : starRingEnd ℂ (circleMap 0 1 (2 * Real.pi - θ)) = circleMap 0 1 θ := by
      simp only [circleMap, zero_add, ofReal_one, one_mul, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-1, by push_cast; ring⟩
    have hderiv_conj : starRingEnd ℂ (deriv (circleMap 0 1) (2 * Real.pi - θ)) =
        -(deriv (circleMap 0 1) θ) := by
      simp only [deriv_circleMap, map_mul, Complex.conj_I, hmap_conj]
      ring
    have hres_step : TauCeti.Complexification.conj X
        (_root_.resolvent T.complexify (circleMap 0 1 (2 * Real.pi - θ)) z) =
        _root_.resolvent T.complexify (circleMap 0 1 θ) (TauCeti.Complexification.conj X z) := by
      have h1 := conj_resolvent_complexify T
        (hres (circleMap_mem_sphere 0 zero_le_one θ)) (TauCeti.Complexification.conj X z)
      conv_lhs at h1 => rw [← hmap_conj]
      rw [starRingEnd_self_apply, TauCeti.Complexification.conj_conj] at h1
      exact h1
    rw [hderiv_conj, hres_step, neg_smul, neg_neg]
  have hsub : (∫ θ in (0 : ℝ)..2 * Real.pi,
      -(deriv (circleMap 0 1) (2 * Real.pi - θ) •
        _root_.resolvent T.complexify (circleMap 0 1 (2 * Real.pi - θ)) z)) =
      -(∫ u in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 1) u • _root_.resolvent T.complexify (circleMap 0 1 u) z) := by
    rw [intervalIntegral.integral_neg]
    congr 1
    simpa [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ deriv (circleMap 0 1) u •
        _root_.resolvent T.complexify (circleMap 0 1 u) z)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi)
  rw [hint_eq, hsub, map_neg, hconjR, (TauCeti.Complexification.conj X).map_smulₛₗ, map_neg,
    TauCeti.Complexification.conj_conj]
  have h2pi_conj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
    rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h2pi_conj, smul_neg, neg_smul, neg_neg]

private def complexificationSubmoduleEquiv
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Submodule ℝ W) (S_ℂ : Submodule ℂ (TauCeti.Complexification W))
    (hmem : ∀ z : TauCeti.Complexification W, z ∈ S_ℂ ↔ z.re ∈ S ∧ z.im ∈ S) :
    TauCeti.Complexification S ≃L[ℂ] S_ℂ where
  toLinearEquiv :=
    { toFun := fun w ↦ ⟨⟨(w.re : W), (w.im : W)⟩, (hmem _).mpr ⟨w.re.2, w.im.2⟩⟩
      invFun := fun z ↦ ⟨⟨z.1.re, ((hmem z.1).mp z.2).1⟩, ⟨z.1.im, ((hmem z.1).mp z.2).2⟩⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl }
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hreS : Continuous (TauCeti.Complexification.re : TauCeti.Complexification S → S) := by
      simpa only [← funext (TauCeti.Complexification.reCLM_apply (X := S))] using
        (TauCeti.Complexification.reCLM S).continuous
    have himS : Continuous (TauCeti.Complexification.im : TauCeti.Complexification S → S) := by
      simpa only [← funext (TauCeti.Complexification.imCLM_apply (X := S))] using
        (TauCeti.Complexification.imCLM S).continuous
    refine ((TauCeti.Complexification.equivProd W).symm.continuous.comp
      ((continuous_subtype_val.comp hreS).prodMk
        (continuous_subtype_val.comp himS))).congr fun _ ↦ ?_
    exact TauCeti.Complexification.equivProd_symm_apply _
  continuous_invFun := by
    have hreW : Continuous (TauCeti.Complexification.re : TauCeti.Complexification W → W) := by
      simpa only [← funext (TauCeti.Complexification.reCLM_apply (X := W))] using
        (TauCeti.Complexification.reCLM W).continuous
    have himW : Continuous (TauCeti.Complexification.im : TauCeti.Complexification W → W) := by
      simpa only [← funext (TauCeti.Complexification.imCLM_apply (X := W))] using
        (TauCeti.Complexification.imCLM W).continuous
    have hre : Continuous (fun z : S_ℂ ↦ (⟨z.1.re, ((hmem z.1).mp z.2).1⟩ : S)) :=
      Continuous.subtype_mk (hreW.comp continuous_subtype_val) _
    have him : Continuous (fun z : S_ℂ ↦ (⟨z.1.im, ((hmem z.1).mp z.2).2⟩ : S)) :=
      Continuous.subtype_mk (himW.comp continuous_subtype_val) _
    refine ((TauCeti.Complexification.equivProd S).symm.continuous.comp
      (hre.prodMk him)).congr fun _ ↦ ?_
    ext <;> simp [TauCeti.Complexification.equivProd_symm_apply]

private lemma spectrum_restrictInvariant_complexify_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hI : (RCLike.I : 𝕜) = 0)
    (f : X →L[𝕜] X) (W : Submodule 𝕜 X) (hW : ∀ x ∈ W, f x ∈ W)
    (W_ℂ : let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      Submodule ℂ (TauCeti.Complexification X))
    (hW_ℂ : let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      ∀ z ∈ W_ℂ, (f.restrictScalars ℝ).complexify z ∈ W_ℂ)
    (hmem : let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      ∀ z : TauCeti.Complexification X, z ∈ W_ℂ ↔ z.re ∈ W ∧ z.im ∈ W) :
    let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    complexSpectrum (restrictInvariant f W hW) =
      _root_.spectrum ℂ (restrictInvariant (f.restrictScalars ℝ).complexify W_ℂ hW_ℂ) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  rw [complexSpectrum_eq_of_I_eq_zero hI]
  let eW := complexificationSubmoduleEquiv (W.restrictScalars ℝ) W_ℂ hmem
  let A₁ := ((restrictInvariant f W hW).restrictScalars ℝ).complexify
  let A₂ := restrictInvariant (f.restrictScalars ℝ).complexify W_ℂ hW_ℂ
  have hconj_A : ∀ w, eW (A₁ w) = A₂ (eW w) := fun w ↦ by
    refine Subtype.ext ?_
    ext
    · change (((restrictInvariant f W hW).restrictScalars ℝ).complexify w).re.1 =
        ((f.restrictScalars ℝ).complexify ⟨(w.re : X), (w.im : X)⟩).re
      rw [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_re]
      rfl
    · change (((restrictInvariant f W hW).restrictScalars ℝ).complexify w).im.1 =
        ((f.restrictScalars ℝ).complexify ⟨(w.re : X), (w.im : X)⟩).im
      rw [ContinuousLinearMap.complexify_apply_im, ContinuousLinearMap.complexify_apply_im]
      rfl
  exact spectrum_eq_of_conj_cle eW A₁ A₂ hconj_A

/-- Every invertible hyperbolic operator on a Banach space is generalized hyperbolic
(`Manuscript.tex:244-265`). -/
theorem IsHyperbolic.isGeneralizedHyperbolic
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {T : X ≃L[𝕜] X} (hT : IsHyperbolic T) :
    IsGeneralizedHyperbolic T := by
  rw [isHyperbolic_iff] at hT
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hIm
  · let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    rw [complexSpectrum_eq_of_I_eq_zero hI (T : X →L[𝕜] X)] at hT
    let T_ℝ : X ≃L[ℝ] X :=
      { toLinearEquiv :=
          { toFun := T
            invFun := T.symm
            left_inv := T.left_inv
            right_inv := T.right_inv
            map_add' := T.map_add
            map_smul' := fun r x ↦ T.map_smul (algebraMap ℝ 𝕜 r) x }
        continuous_toFun := T.continuous
        continuous_invFun := T.symm.continuous }
    let B : TauCeti.Complexification X ≃L[ℂ] TauCeti.Complexification X := T_ℝ.complexify
    have hB_coe : (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) =
        ((T : X →L[𝕜] X).restrictScalars ℝ).complexify :=
      ContinuousLinearEquiv.toContinuousLinearMap_complexify T_ℝ
    have hTB : Disjoint (_root_.spectrum ℂ
        (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X))
        (Metric.sphere (0 : ℂ) 1) := by
      rwa [hB_coe]
    obtain ⟨_, hM_ℂ, hN_ℂ, hMspec_ℂ, hNspec_ℂ⟩ := exists_riesz_splitting_complex B hTB
    let P := ContinuousLinearMap.circleRieszProjection
      (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) 0 1
    have hres : Metric.sphere (0 : ℂ) 1 ⊆
        _root_.resolventSet ℂ (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) :=
      fun z hz ↦ by
        have hnot : z ∉ _root_.spectrum ℂ
            (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) :=
          Set.disjoint_right.mp hTB hz
        exact not_not.mp ((_root_.spectrum.mem_iff.not).mp hnot)
    have hconj_P : ∀ z, TauCeti.Complexification.conj X (P (TauCeti.Complexification.conj X z)) =
        P z := by
      dsimp only [P]
      rw [hB_coe]
      exact conj_circleRieszProjection_complexify (T_ℝ : X →L[ℝ] X) (hB_coe ▸ hres)
    have hP_im_zero : ∀ x : X, (P (TauCeti.Complexification.ofReal x)).im = 0 := by
      intro x
      have h1 := hconj_P (TauCeti.Complexification.ofReal x)
      rw [TauCeti.Complexification.conj_ofReal] at h1
      have h2 := congrArg TauCeti.Complexification.im h1
      rw [TauCeti.Complexification.conj_im] at h2
      have h3 : (2 : ℝ) • (P (TauCeti.Complexification.ofReal x)).im = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp h2
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    let P_ℝ : X →L[ℝ] X :=
      (TauCeti.Complexification.reCLM X).comp
        (P.restrictScalars ℝ |>.comp (TauCeti.Complexification.ofRealLI X).toContinuousLinearMap)
    have hP_eq_complexify : P = P_ℝ.complexify := by
      rw [ContinuousLinearMap.eq_complexify_iff P_ℝ P]
      intro x
      ext
      · rw [TauCeti.Complexification.ofReal_re, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, TauCeti.Complexification.reCLM_apply,
          LinearIsometry.coe_toContinuousLinearMap, TauCeti.Complexification.ofRealLI_apply]
        rfl
      · rw [TauCeti.Complexification.ofReal_im]
        exact hP_im_zero x
    have hsmul_real : ∀ (c : 𝕜) (x : X), c • x = (RCLike.re c) • x := fun c x ↦ by
      have hc : c = algebraMap ℝ 𝕜 (RCLike.re c) := by
        have hdecomp := (RCLike.re_add_im c).symm
        rw [hI, mul_zero, add_zero] at hdecomp
        exact hdecomp
      conv_lhs => rw [hc]
      rfl
    let P_𝕜 : X →L[𝕜] X :=
      { toFun := P_ℝ, map_add' := P_ℝ.map_add, cont := P_ℝ.continuous,
        map_smul' := fun c x ↦ by
          rw [hsmul_real c x, P_ℝ.map_smul, RingHom.id_apply, ← hsmul_real c (P_ℝ x)] }
    have hP_ℝ_idem : IsIdempotentElem P_ℝ := ContinuousLinearMap.ext fun x ↦ by
      have h1 := congrArg (fun f : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X ↦
        (f (TauCeti.Complexification.ofReal x)).re)
        (ContinuousLinearMap.circleRieszProjection_mul_self
          (T := (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X)) zero_lt_one hres)
      change (P (P (TauCeti.Complexification.ofReal x))).re =
        (P (TauCeti.Complexification.ofReal x)).re at h1
      rw [hP_eq_complexify] at h1
      simpa using h1
    have hP_𝕜_idem : IsIdempotentElem P_𝕜 := ContinuousLinearMap.ext fun x ↦
      DFunLike.congr_fun hP_ℝ_idem x
    let M : Submodule 𝕜 X := LinearMap.range P_𝕜.toLinearMap
    let N : Submodule 𝕜 X := LinearMap.ker P_𝕜.toLinearMap
    have hP_ℝ_comm : P_ℝ * (T_ℝ : X →L[ℝ] X) = (T_ℝ : X →L[ℝ] X) * P_ℝ :=
      ContinuousLinearMap.ext fun x ↦ by
        have h1 := congrArg (fun f : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X ↦
          (f (TauCeti.Complexification.ofReal x)).re)
          (ContinuousLinearMap.circleRieszProjection_mul_comm
            (T := (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X))
            zero_lt_one hres)
        change (P (T_ℝ.complexify (TauCeti.Complexification.ofReal x))).re =
          (T_ℝ.complexify (P (TauCeti.Complexification.ofReal x))).re at h1
        rw [hP_eq_complexify] at h1
        simpa using h1
    have hM : ∀ x ∈ M, T x ∈ M := by
      rintro _ ⟨u, rfl⟩
      exact ⟨T u, DFunLike.congr_fun hP_ℝ_comm u⟩
    have hN : ∀ x ∈ N, T.symm x ∈ N := fun x hx ↦ by
      change P_ℝ (T_ℝ.symm x) = 0
      apply T_ℝ.injective
      have h1 : T_ℝ (P_ℝ (T_ℝ.symm x)) = ((T_ℝ : X →L[ℝ] X) * P_ℝ) (T_ℝ.symm x) := rfl
      rw [h1, ← hP_ℝ_comm]
      change P_ℝ (T_ℝ (T_ℝ.symm x)) = T_ℝ 0
      rw [T_ℝ.apply_symm_apply, T_ℝ.map_zero]
      exact hx
    let M_ℂ := LinearMap.range P.toLinearMap
    have hmem_Mℂ : ∀ z : TauCeti.Complexification X, z ∈ M_ℂ ↔ z.re ∈ M ∧ z.im ∈ M := fun z ↦ by
      change z ∈ LinearMap.range P.toLinearMap ↔ z.re ∈ LinearMap.range P_ℝ.toLinearMap ∧
        z.im ∈ LinearMap.range P_ℝ.toLinearMap
      rw [hP_eq_complexify]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, rfl⟩
        exact ⟨⟨w.re, (P_ℝ.complexify_apply_re w).symm⟩,
          ⟨w.im, (P_ℝ.complexify_apply_im w).symm⟩⟩
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        exact ⟨⟨u, v⟩, by
          ext
          · exact (P_ℝ.complexify_apply_re ⟨u, v⟩).trans hu
          · exact (P_ℝ.complexify_apply_im ⟨u, v⟩).trans hv⟩
    let N_ℂ := LinearMap.ker P.toLinearMap
    have hmem_Nℂ : ∀ z : TauCeti.Complexification X, z ∈ N_ℂ ↔ z.re ∈ N ∧ z.im ∈ N := fun z ↦ by
      change P z = 0 ↔ P_ℝ z.re = 0 ∧ P_ℝ z.im = 0
      rw [hP_eq_complexify]
      refine ⟨fun hz ↦ ⟨by rw [← P_ℝ.complexify_apply_re z, hz]; rfl,
        by rw [← P_ℝ.complexify_apply_im z, hz]; rfl⟩,
        fun ⟨hre, him⟩ ↦ by
          ext
          · exact (P_ℝ.complexify_apply_re z).trans hre
          · exact (P_ℝ.complexify_apply_im z).trans him⟩
    have hBsymm_coe : (B.symm : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) =
        ((T.symm : X →L[𝕜] X).restrictScalars ℝ).complexify := by
      refine ContinuousLinearMap.ext fun z ↦ B.injective ?_
      have hmul : ((B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) *
          ((T.symm : X →L[𝕜] X).restrictScalars ℝ).complexify) z = z := by
        rw [hB_coe, mul_apply_eq_comp, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.complexify_comp]
        have hid : (T : X →L[𝕜] X).restrictScalars ℝ ∘L (T.symm : X →L[𝕜] X).restrictScalars ℝ =
            ContinuousLinearMap.id ℝ X := ContinuousLinearMap.ext fun x ↦ T.apply_symm_apply x
        rw [hid, ContinuousLinearMap.complexify_id]
        rfl
      exact (B.apply_symm_apply z).trans hmul.symm
    have hM_ℂ' : ∀ z ∈ M_ℂ, ((T : X →L[𝕜] X).restrictScalars ℝ).complexify z ∈ M_ℂ := fun z hz ↦ by
      have h1 : (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) z ∈ M_ℂ :=
        hM_ℂ z hz
      rwa [hB_coe] at h1
    have hN_ℂ' : ∀ z ∈ N_ℂ, ((T.symm : X →L[𝕜] X).restrictScalars ℝ).complexify z ∈ N_ℂ :=
      fun z hz ↦ by
        have h1 : (B.symm : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) z ∈ N_ℂ :=
          hN_ℂ z hz
        rwa [hBsymm_coe] at h1
    refine ⟨M, N, ContinuousLinearMap.IsIdempotentElem.isTopCompl hP_𝕜_idem, hM, hN, ?_, ?_⟩
    · rw [spectrum_restrictInvariant_complexify_eq hI (T : X →L[𝕜] X) M hM M_ℂ hM_ℂ' hmem_Mℂ]
      have hop : restrictInvariant ((T : X →L[𝕜] X).restrictScalars ℝ).complexify M_ℂ hM_ℂ' =
          restrictInvariant
            (B : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) M_ℂ hM_ℂ :=
        ContinuousLinearMap.ext fun y ↦ Subtype.ext
          (DFunLike.congr_fun hB_coe.symm (y : TauCeti.Complexification X))
      rwa [hop]
    · rw [spectrum_restrictInvariant_complexify_eq hI (T.symm : X →L[𝕜] X) N hN N_ℂ hN_ℂ'
        hmem_Nℂ]
      have hop : restrictInvariant ((T.symm : X →L[𝕜] X).restrictScalars ℝ).complexify N_ℂ hN_ℂ' =
          restrictInvariant
            (B.symm : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) N_ℂ hN_ℂ :=
        ContinuousLinearMap.ext fun y ↦ Subtype.ext
          (DFunLike.congr_fun hBsymm_coe.symm (y : TauCeti.Complexification X))
      rwa [hop]
  · let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    rw [complexSpectrum_eq_of_im_I_eq_one hIm (T : X →L[𝕜] X)] at hT
    let B : X ≃L[ℂ] X :=
      { toFun := T, invFun := T.symm, left_inv := T.left_inv, right_inv := T.right_inv,
        map_add' := T.map_add,
        map_smul' := fun c x ↦ T.map_smul ((RCLike.complexRingEquiv hIm).symm c) x,
        continuous_toFun := T.continuous, continuous_invFun := T.symm.continuous }
    obtain ⟨hcompl_ℂ, hM, hN, hMspec_ℂ, hNspec_ℂ⟩ := exists_riesz_splitting_complex B hT
    let P := ContinuousLinearMap.circleRieszProjection (B : X →L[ℂ] X) 0 1
    let M_ℂ := LinearMap.range P.toLinearMap
    let N_ℂ := LinearMap.ker P.toLinearMap
    let M : Submodule 𝕜 X :=
      { carrier := M_ℂ, add_mem' := M_ℂ.add_mem', zero_mem' := M_ℂ.zero_mem',
        smul_mem' := fun r x hx ↦ by
          have h1 : (RCLike.complexRingEquiv hIm r) • x ∈ M_ℂ :=
            M_ℂ.smul_mem (RCLike.complexRingEquiv hIm r) hx
          have hsmul : (RCLike.complexRingEquiv hIm r) • x = r • x := by
            change (RCLike.complexRingEquiv hIm).symm (RCLike.complexRingEquiv hIm r) • x = r • x
            rw [RingEquiv.symm_apply_apply]
          rwa [hsmul] at h1 }
    let N : Submodule 𝕜 X :=
      { carrier := N_ℂ, add_mem' := N_ℂ.add_mem', zero_mem' := N_ℂ.zero_mem',
        smul_mem' := fun r x hx ↦ by
          have h1 : (RCLike.complexRingEquiv hIm r) • x ∈ N_ℂ :=
            N_ℂ.smul_mem (RCLike.complexRingEquiv hIm r) hx
          have hsmul : (RCLike.complexRingEquiv hIm r) • x = r • x := by
            change (RCLike.complexRingEquiv hIm).symm (RCLike.complexRingEquiv hIm r) • x = r • x
            rw [RingEquiv.symm_apply_apply]
          rwa [hsmul] at h1 }
    have hisCompl_MN : IsCompl M N :=
      ⟨Submodule.disjoint_def.mpr fun x hxM hxN ↦
          (Submodule.disjoint_def.mp hcompl_ℂ.isCompl.disjoint) x hxM hxN,
       codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ by
         have hmem : x ∈ M_ℂ ⊔ N_ℂ := hcompl_ℂ.isCompl.codisjoint.eq_top ▸ Submodule.mem_top
         obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hmem
         exact Submodule.add_mem_sup hm hn)⟩
    have hcompl : Submodule.IsTopCompl M N :=
      { isCompl := hisCompl_MN
        continuous_projection := by
          have hproj_eq : (Submodule.projection M N hisCompl_MN : X → X) =
              Submodule.projection M_ℂ N_ℂ hcompl_ℂ.isCompl := by
            ext x
            let u : M := ⟨Submodule.projection M_ℂ N_ℂ hcompl_ℂ.isCompl x,
              Submodule.projection_apply_mem hcompl_ℂ.isCompl x⟩
            let v : N := ⟨Submodule.projection N_ℂ M_ℂ hcompl_ℂ.isCompl.symm x,
              Submodule.projection_apply_mem hcompl_ℂ.isCompl.symm x⟩
            have h1 : x = (u : X) + (v : X) :=
              (Submodule.projection_add_projection_eq_self hcompl_ℂ.isCompl x).symm
            calc (Submodule.projection M N hisCompl_MN x : X)
                = (Submodule.projection M N hisCompl_MN ((u : X) + (v : X)) : X) := by rw [← h1]
              _ = (u : X) := by
                rw [map_add, Submodule.projection_apply_left hisCompl_MN u,
                  Submodule.projection_apply_right hisCompl_MN v, add_zero]
          rw [hproj_eq]
          exact hcompl_ℂ.continuous_projection }
    refine ⟨M, N, hcompl, hM, hN, ?_, ?_⟩
    · rw [complexSpectrum_eq_of_im_I_eq_one hIm]
      exact hMspec_ℂ
    · rw [complexSpectrum_eq_of_im_I_eq_one hIm]
      exact hNspec_ℂ

end HyperbolicToGH

/-! ### Non-hyperbolic generalized hyperbolic operators and nonzero fixed points -/

section NonHyperbolicFixedPoint

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma one_mem_complexSpectrum_of_fixedPoint
    {T : X ≃L[𝕜] X} {z : X} (hz : z ≠ 0) (hTz : T z = z) :
    (1 : ℂ) ∈ complexSpectrum (T : X →L[𝕜] X) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hIm
  · let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    rw [complexSpectrum_eq_of_I_eq_zero hI (T : X →L[𝕜] X)]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have h1 := DFunLike.congr_fun hu_eq (TauCeti.Complexification.ofReal z)
    have h2 : (algebraMap ℂ (TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) 1 -
        ((T : X →L[𝕜] X).restrictScalars ℝ).complexify)
        (TauCeti.Complexification.ofReal z) = 0 := by
      simp only [Algebra.algebraMap_eq_smul_one, one_smul, sub_apply,
        one_apply_eq_self, ContinuousLinearMap.complexify_ofReal]
      change TauCeti.Complexification.ofReal z - TauCeti.Complexification.ofReal (T z) = 0
      rw [hTz, sub_self]
    rw [h2] at h1
    have h3 : (u.inv * (u : TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X))
        (TauCeti.Complexification.ofReal z) = u.inv 0 := congrArg u.inv h1
    rw [u.inv_val, one_apply_eq_self, map_zero] at h3
    exact hz ((TauCeti.Complexification.ofReal_re z).symm.trans
      (congrArg TauCeti.Complexification.re h3))
  · let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    rw [complexSpectrum_eq_of_im_I_eq_one hIm (T : X →L[𝕜] X)]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have h1 := DFunLike.congr_fun hu_eq z
    have h2 : (algebraMap ℂ (X →L[ℂ] X) 1 - toComplexCLM hIm (T : X →L[𝕜] X)) z = 0 := by
      simp only [Algebra.algebraMap_eq_smul_one, one_smul, sub_apply, one_apply_eq_self]
      change z - T z = 0
      rw [hTz, sub_self]
    rw [h2] at h1
    have h3 : (u.inv * (u : X →L[ℂ] X)) z = u.inv 0 := congrArg u.inv h1
    rw [u.inv_val, one_apply_eq_self, map_zero] at h3
    exact hz h3

omit [CompleteSpace X] in
private lemma mapsTo_of_inf_map_eq_bot
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hdisj : M ⊓ N.map (T : X →ₗ[𝕜] X) = ⊥) :
    ∀ n ∈ N, T n ∈ N := by
  intro n hn
  let m := M.projectionL N hcompl (T n)
  let n' := N.projectionL M hcompl.symm (T n)
  have hsplit : T n = m + n' := (Submodule.projectionL_add_projectionL_eq_self hcompl (T n)).symm
  have hn'N : n' ∈ N := Submodule.projectionL_apply_mem hcompl.symm (T n)
  have hTsn'N : T.symm n' ∈ N := hN n' hn'N
  have hm_eq : m = T (n - T.symm n') := by
    rw [map_sub, T.apply_symm_apply, hsplit, add_sub_cancel_right]
  have hm_map : m ∈ N.map (T : X →ₗ[𝕜] X) :=
    ⟨n - T.symm n', N.sub_mem hn hTsn'N, hm_eq.symm⟩
  have hm_zero : m = 0 :=
    (Submodule.disjoint_def.mp (disjoint_iff.mpr hdisj)) m
      (Submodule.projectionL_apply_mem hcompl (T n)) hm_map
  rw [hsplit, hm_zero, zero_add]
  exact hn'N

private lemma mem_resolventSet_of_direct_sum_decomp
    {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    (iM : M →L[ℂ] E) (iN : N →L[ℂ] E)
    (pM : E →L[ℂ] M) (pN : E →L[ℂ] N)
    (hsplit : iM ∘L pM + iN ∘L pN = 1)
    (B : E →L[ℂ] E) (B_M : M →L[ℂ] M) (B_N : N →L[ℂ] N)
    (hBiM : B ∘L iM = iM ∘L B_M) (hBiN : B ∘L iN = iN ∘L B_N)
    (hBpM : pM ∘L B = B_M ∘L pM) (hBpN : pN ∘L B = B_N ∘L pN)
    {μ : ℂ} (hM : μ ∈ _root_.resolventSet ℂ B_M) (hN : μ ∈ _root_.resolventSet ℂ B_N) :
    μ ∈ _root_.resolventSet ℂ B := by
  obtain ⟨uM, huM⟩ := hM
  obtain ⟨uN, huN⟩ := hN
  let R : E →L[ℂ] E := iM ∘L uM.inv ∘L pM + iN ∘L uN.inv ∘L pN
  have hM_right : ∀ v : M, μ • uM.inv v - B_M (uM.inv v) = v := by
    intro v
    have h : ((uM : M →L[ℂ] M) * uM.inv) v = (1 : M →L[ℂ] M) v := DFunLike.congr_fun uM.val_inv v
    rw [huM] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hN_right : ∀ v : N, μ • uN.inv v - B_N (uN.inv v) = v := by
    intro v
    have h : ((uN : N →L[ℂ] N) * uN.inv) v = (1 : N →L[ℂ] N) v := DFunLike.congr_fun uN.val_inv v
    rw [huN] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hM_left : ∀ v : M, uM.inv (μ • v - B_M v) = v := by
    intro v
    have h : (uM.inv * (uM : M →L[ℂ] M)) v = (1 : M →L[ℂ] M) v := DFunLike.congr_fun uM.inv_val v
    rw [huM] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hN_left : ∀ v : N, uN.inv (μ • v - B_N v) = v := by
    intro v
    have h : (uN.inv * (uN : N →L[ℂ] N)) v = (1 : N →L[ℂ] N) v := DFunLike.congr_fun uN.inv_val v
    rw [huN] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hright : (algebraMap ℂ _ μ - B) * R = 1 := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 : B (iM (uM.inv (pM z))) = iM (B_M (uM.inv (pM z))) :=
      DFunLike.congr_fun hBiM (uM.inv (pM z))
    have h2 : B (iN (uN.inv (pN z))) = iN (B_N (uN.inv (pN z))) :=
      DFunLike.congr_fun hBiN (uN.inv (pN z))
    have h3 : iM (pM z) + iN (pN z) = z := DFunLike.congr_fun hsplit z
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, R, add_apply,
      map_add, h1, h2]
    calc (μ • iM (uM.inv (pM z)) - iM (B_M (uM.inv (pM z)))) +
          (μ • iN (uN.inv (pN z)) - iN (B_N (uN.inv (pN z))))
        = iM (μ • uM.inv (pM z) - B_M (uM.inv (pM z))) +
            iN (μ • uN.inv (pN z) - B_N (uN.inv (pN z))) := by
          rw [map_sub, map_sub, map_smul, map_smul]
      _ = iM (pM z) + iN (pN z) := by rw [hM_right, hN_right]
      _ = z := h3
  have hleft : R * (algebraMap ℂ _ μ - B) = 1 := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 : pM (B z) = B_M (pM z) := DFunLike.congr_fun hBpM z
    have h2 : pN (B z) = B_N (pN z) := DFunLike.congr_fun hBpN z
    have h3 : iM (pM z) + iN (pN z) = z := DFunLike.congr_fun hsplit z
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, R, add_apply,
      map_sub, map_smul, h1, h2]
    calc μ • (iM (uM.inv (pM z)) + iN (uN.inv (pN z))) -
          (iM (uM.inv (B_M (pM z))) + iN (uN.inv (B_N (pN z))))
        = iM (uM.inv (μ • pM z - B_M (pM z))) + iN (uN.inv (μ • pN z - B_N (pN z))) := by
          simp only [smul_add, map_sub, map_smul]
          abel
      _ = iM (pM z) + iN (pN z) := by rw [hM_left, hN_left]
      _ = z := h3
  exact _root_.spectrum.mem_resolventSet_of_left_right_inverse hright hleft

omit [CompleteSpace X] in
private lemma projectionOntoL_left_comp_eq
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hNT : ∀ n ∈ N, T n ∈ N) :
    M.projectionOntoL N hcompl ∘L (T : X →L[𝕜] X) =
      restrictInvariant (T : X →L[𝕜] X) M hM ∘L M.projectionOntoL N hcompl := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  have hT := congrArg T (Submodule.projectionL_add_projectionL_eq_self hcompl x).symm
  rw [map_add] at hT
  have hm1 : T (M.projectionL N hcompl x) ∈ M := hM _ (Submodule.projectionL_apply_mem hcompl x)
  have hn1 : T (N.projectionL M hcompl.symm x) ∈ N :=
    hNT _ (Submodule.projectionL_apply_mem hcompl.symm x)
  change M.projectionL N hcompl (T x) = T (M.projectionL N hcompl x)
  rw [hT, map_add, Submodule.projectionL_apply_left hcompl ⟨_, hm1⟩,
    Submodule.projectionL_apply_right hcompl ⟨_, hn1⟩, add_zero]

omit [CompleteSpace X] in
private lemma projectionOntoL_right_comp_eq
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hNT : ∀ n ∈ N, T n ∈ N) :
    N.projectionOntoL M hcompl.symm ∘L (T : X →L[𝕜] X) =
      restrictInvariant (T : X →L[𝕜] X) N hNT ∘L N.projectionOntoL M hcompl.symm := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  have hT := congrArg T (Submodule.projectionL_add_projectionL_eq_self hcompl x).symm
  rw [map_add] at hT
  have hm1 : T (M.projectionL N hcompl x) ∈ M := hM _ (Submodule.projectionL_apply_mem hcompl x)
  have hn1 : T (N.projectionL M hcompl.symm x) ∈ N :=
    hNT _ (Submodule.projectionL_apply_mem hcompl.symm x)
  change N.projectionL M hcompl.symm (T x) = T (N.projectionL M hcompl.symm x)
  rw [hT, map_add, Submodule.projectionL_apply_right hcompl.symm ⟨_, hm1⟩,
    Submodule.projectionL_apply_left hcompl.symm ⟨_, hn1⟩, zero_add]

private lemma mem_resolventSet_of_spectrum_subset_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : E →L[ℂ] E} (hspec : _root_.spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    {μ : ℂ} (hμ_norm : ‖μ‖ = 1) :
    μ ∈ _root_.resolventSet ℂ B := by
  have hnot : μ ∉ _root_.spectrum ℂ B := fun hm ↦ by
    have hb : ‖μ‖ < 1 := by simpa [Metric.mem_ball] using hspec hm
    linarith
  exact not_not.mp ((_root_.spectrum.mem_iff.not).mp hnot)

private lemma mem_resolventSet_of_inv_spectrum_subset_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : (E →L[ℂ] E)ˣ)
    (hspec : _root_.spectrum ℂ (u.inv : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1)
    {μ : ℂ} (hμ_norm : ‖μ‖ = 1) :
    μ ∈ _root_.resolventSet ℂ (u : E →L[ℂ] E) := by
  have hnot : μ ∉ _root_.spectrum ℂ (u : E →L[ℂ] E) := fun hm ↦ by
    have hinv_mem : μ⁻¹ ∈ _root_.spectrum ℂ (u.inv : E →L[ℂ] E) :=
      (_root_.spectrum.inv₀_mem_inv_iff (R := ℂ) (a := u) (r := μ)).mpr hm
    have hb : ‖μ⁻¹‖ < 1 := by simpa [Metric.mem_ball] using hspec hinv_mem
    rw [norm_inv, hμ_norm, inv_one] at hb
    linarith
  exact not_not.mp ((_root_.spectrum.mem_iff.not).mp hnot)

omit [CompleteSpace X] in
private lemma isHyperbolic_of_inf_map_eq_bot
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆
      Metric.ball (0 : ℂ) 1)
    (hdisj : M ⊓ N.map (T : X →ₗ[𝕜] X) = ⊥) :
    IsHyperbolic T := by
  have hNT : ∀ n ∈ N, T n ∈ N := mapsTo_of_inf_map_eq_bot hcompl hN hdisj
  rw [isHyperbolic_iff, Set.disjoint_left]
  intro μ hμ hμS
  have hμ_norm : ‖μ‖ = 1 := by simpa [Metric.mem_sphere] using hμS
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hIm
  · let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    rw [complexSpectrum_eq_of_I_eq_zero hI] at hμ hMspec hNspec
    let B := ((T : X →L[𝕜] X).restrictScalars ℝ).complexify
    let B_M := ((restrictInvariant (T : X →L[𝕜] X) M hM).restrictScalars ℝ).complexify
    let B_N := ((restrictInvariant (T : X →L[𝕜] X) N hNT).restrictScalars ℝ).complexify
    let B_N_inv := ((restrictInvariant (T.symm : X →L[𝕜] X) N hN).restrictScalars ℝ).complexify
    let uN : (TauCeti.Complexification N →L[ℂ] TauCeti.Complexification N)ˣ :=
      { val := B_N
        inv := B_N_inv
        val_inv := by
          have hid : (restrictInvariant (T : X →L[𝕜] X) N hNT).restrictScalars ℝ ∘L
              (restrictInvariant (T.symm : X →L[𝕜] X) N hN).restrictScalars ℝ =
              ContinuousLinearMap.id ℝ N :=
            ContinuousLinearMap.ext fun x ↦ Subtype.ext (T.apply_symm_apply (x : X))
          rw [show B_N * B_N_inv = _ from (ContinuousLinearMap.complexify_comp _ _).symm,
            hid, ContinuousLinearMap.complexify_id]
          rfl
        inv_val := by
          have hid : (restrictInvariant (T.symm : X →L[𝕜] X) N hN).restrictScalars ℝ ∘L
              (restrictInvariant (T : X →L[𝕜] X) N hNT).restrictScalars ℝ =
              ContinuousLinearMap.id ℝ N :=
            ContinuousLinearMap.ext fun x ↦ Subtype.ext (T.symm_apply_apply (x : X))
          rw [show B_N_inv * B_N = _ from (ContinuousLinearMap.complexify_comp _ _).symm,
            hid, ContinuousLinearMap.complexify_id]
          rfl }
    let pM_ℂ := ((M.projectionOntoL N hcompl).restrictScalars ℝ).complexify
    let pN_ℂ := ((N.projectionOntoL M hcompl.symm).restrictScalars ℝ).complexify
    let iM_ℂ := (M.subtypeL.restrictScalars ℝ).complexify
    let iN_ℂ := (N.subtypeL.restrictScalars ℝ).complexify
    have hsplit_ℂ : iM_ℂ ∘L pM_ℂ + iN_ℂ ∘L pN_ℂ = 1 := by
      have h1 : M.subtypeL.restrictScalars ℝ ∘L (M.projectionOntoL N hcompl).restrictScalars ℝ +
          N.subtypeL.restrictScalars ℝ ∘L (N.projectionOntoL M hcompl.symm).restrictScalars ℝ =
          ContinuousLinearMap.id ℝ X :=
        ContinuousLinearMap.ext (Submodule.projectionL_add_projectionL_eq_self hcompl)
      rw [← ContinuousLinearMap.complexify_comp, ← ContinuousLinearMap.complexify_comp,
        ← ContinuousLinearMap.complexify_add, h1, ContinuousLinearMap.complexify_id]
      rfl
    have hB_iM : B ∘L iM_ℂ = iM_ℂ ∘L B_M := by
      rw [← ContinuousLinearMap.complexify_comp, ← ContinuousLinearMap.complexify_comp]
      rfl
    have hB_iN : B ∘L iN_ℂ = iN_ℂ ∘L B_N := by
      rw [← ContinuousLinearMap.complexify_comp, ← ContinuousLinearMap.complexify_comp]
      rfl
    have hB_pM : pM_ℂ ∘L B = B_M ∘L pM_ℂ := by
      rw [← ContinuousLinearMap.complexify_comp, ← ContinuousLinearMap.complexify_comp]
      exact congrArg ContinuousLinearMap.complexify
        (congrArg (ContinuousLinearMap.restrictScalars ℝ)
          (projectionOntoL_left_comp_eq hcompl hM hNT))
    have hB_pN : pN_ℂ ∘L B = B_N ∘L pN_ℂ := by
      rw [← ContinuousLinearMap.complexify_comp, ← ContinuousLinearMap.complexify_comp]
      exact congrArg ContinuousLinearMap.complexify
        (congrArg (ContinuousLinearMap.restrictScalars ℝ)
          (projectionOntoL_right_comp_eq hcompl hM hNT))
    exact hμ (mem_resolventSet_of_direct_sum_decomp iM_ℂ iN_ℂ pM_ℂ pN_ℂ hsplit_ℂ
      B B_M B_N hB_iM hB_iN hB_pM hB_pN
      (mem_resolventSet_of_spectrum_subset_ball hMspec hμ_norm)
      (mem_resolventSet_of_inv_spectrum_subset_ball uN hNspec hμ_norm))
  · let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    let : Module ℂ M := Module.compHom M (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ M :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    let : Module ℂ N := Module.compHom N (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ N :=
      { norm_smul_le := fun c x ↦ by
          rw [show ‖c • x‖ = ‖(RCLike.complexRingEquiv hIm).symm c • x‖ from rfl, norm_smul,
            norm_complexRingEquiv_symm hIm c] }
    rw [complexSpectrum_eq_of_im_I_eq_one hIm] at hμ hMspec hNspec
    let B := toComplexCLM hIm (T : X →L[𝕜] X)
    let B_M := toComplexCLM hIm (restrictInvariant (T : X →L[𝕜] X) M hM)
    let B_N := toComplexCLM hIm (restrictInvariant (T : X →L[𝕜] X) N hNT)
    let B_N_inv := toComplexCLM hIm (restrictInvariant (T.symm : X →L[𝕜] X) N hN)
    let uN : (N →L[ℂ] N)ˣ :=
      { val := B_N, inv := B_N_inv,
        val_inv := ContinuousLinearMap.ext fun x ↦ Subtype.ext (T.apply_symm_apply (x : X)),
        inv_val := ContinuousLinearMap.ext fun x ↦ Subtype.ext (T.symm_apply_apply (x : X)) }
    let pM_ℂ : X →L[ℂ] M :=
      { toFun := M.projectionOntoL N hcompl, map_add' := (M.projectionOntoL N hcompl).map_add,
        map_smul' := fun c x ↦
          (M.projectionOntoL N hcompl).map_smul ((RCLike.complexRingEquiv hIm).symm c) x,
        cont := (M.projectionOntoL N hcompl).continuous }
    let pN_ℂ : X →L[ℂ] N :=
      { toFun := N.projectionOntoL M hcompl.symm,
        map_add' := (N.projectionOntoL M hcompl.symm).map_add,
        map_smul' := fun c x ↦
          (N.projectionOntoL M hcompl.symm).map_smul ((RCLike.complexRingEquiv hIm).symm c) x,
        cont := (N.projectionOntoL M hcompl.symm).continuous }
    let iM_ℂ : M →L[ℂ] X :=
      { toFun := M.subtypeL, map_add' := M.subtypeL.map_add, map_smul' := fun _ _ ↦ rfl,
        cont := M.subtypeL.continuous }
    let iN_ℂ : N →L[ℂ] X :=
      { toFun := N.subtypeL, map_add' := N.subtypeL.map_add, map_smul' := fun _ _ ↦ rfl,
        cont := N.subtypeL.continuous }
    have hsplit_ℂ : iM_ℂ ∘L pM_ℂ + iN_ℂ ∘L pN_ℂ = 1 :=
      ContinuousLinearMap.ext (Submodule.projectionL_add_projectionL_eq_self hcompl)
    have hB_pM : pM_ℂ ∘L B = B_M ∘L pM_ℂ := ContinuousLinearMap.ext fun x ↦
      DFunLike.congr_fun (projectionOntoL_left_comp_eq hcompl hM hNT) x
    have hB_pN : pN_ℂ ∘L B = B_N ∘L pN_ℂ := ContinuousLinearMap.ext fun x ↦
      DFunLike.congr_fun (projectionOntoL_right_comp_eq hcompl hM hNT) x
    exact hμ (mem_resolventSet_of_direct_sum_decomp iM_ℂ iN_ℂ pM_ℂ pN_ℂ hsplit_ℂ
      B B_M B_N (ContinuousLinearMap.ext fun _ ↦ rfl) (ContinuousLinearMap.ext fun _ ↦ rfl)
      hB_pM hB_pN
      (mem_resolventSet_of_spectrum_subset_ball hMspec hμ_norm)
      (mem_resolventSet_of_inv_spectrum_subset_ball uN hNspec hμ_norm))

private theorem exists_ne_zero_fixedPoint_of_inf_map_ne_bot
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆
      Metric.ball (0 : ℂ) 1)
    (hne : M ⊓ N.map (T : X →ₗ[𝕜] X) ≠ ⊥) :
    ∃ z : X, z ≠ 0 ∧ T z = z := by
  obtain ⟨y, hy_mem, hy_ne⟩ := (Submodule.ne_bot_iff _).mp hne
  rw [Submodule.mem_inf, Submodule.mem_map] at hy_mem
  obtain ⟨hyM, w, hwN, rfl⟩ := hy_mem
  have hTwM : T w ∈ M := hyM
  have hTsw : T.symm (T w) = w := T.symm_apply_apply w
  have hbwd_step : ∀ k : ℕ,
      ((T.symm ^ (k + 1) : X ≃L[𝕜] X) (T w)) = ((T.symm ^ k : X ≃L[𝕜] X) w) := by
    intro k
    rw [pow_succ]
    exact congrArg (T.symm ^ k : X ≃L[𝕜] X) hTsw
  obtain ⟨a, t, ha, ht0, ht1, hdecM, hdecN⟩ :=
    exists_gh_decay_constants hcompl.isClosed hcompl.symm.isClosed hM hN hMspec hNspec
  have hsum_fwd : Summable (fun n : ℕ ↦ (T ^ n : X ≃L[𝕜] X) (T w)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one ht0.le ht1).mul_left (a * ‖T w‖)) fun n ↦ ?_
    simpa [mul_assoc, mul_comm, mul_left_comm] using hdecM n (T w) hTwM
  have hsum_bwd : Summable (fun k : ℕ ↦ (T.symm ^ (k + 1) : X ≃L[𝕜] X) (T w)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one ht0.le ht1).mul_left (a * ‖w‖)) fun k ↦ ?_
    rw [hbwd_step k]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hdecN k w hwN
  let z_fwd : X := ∑' n : ℕ, (T ^ n : X ≃L[𝕜] X) (T w)
  let z_bwd : X := ∑' k : ℕ, (T.symm ^ (k + 1) : X ≃L[𝕜] X) (T w)
  have hTz_fwd : T z_fwd = z_fwd - T w := by
    have h1 : HasSum (fun n : ℕ ↦ T ((T ^ n : X ≃L[𝕜] X) (T w))) (T z_fwd) :=
      hsum_fwd.hasSum.map (T : X →L[𝕜] X) T.continuous
    have h2 : T z_fwd = ∑' n : ℕ, (T ^ (n + 1) : X ≃L[𝕜] X) (T w) := by
      rw [← h1.tsum_eq]
      exact tsum_congr fun n ↦ by rw [pow_succ']; rfl
    have h3 : z_fwd = T w + ∑' n : ℕ, (T ^ (n + 1) : X ≃L[𝕜] X) (T w) :=
      hsum_fwd.tsum_eq_zero_add
    rw [h2]
    exact eq_sub_of_add_eq' h3.symm
  have hTz_bwd : T z_bwd = T w + z_bwd := by
    have h1 : HasSum (fun k : ℕ ↦ T ((T.symm ^ (k + 1) : X ≃L[𝕜] X) (T w))) (T z_bwd) :=
      hsum_bwd.hasSum.map (T : X →L[𝕜] X) T.continuous
    have hsum0 : Summable (fun k : ℕ ↦ (T.symm ^ k : X ≃L[𝕜] X) (T w)) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_bwd
    have h2 : T z_bwd = ∑' k : ℕ, (T.symm ^ k : X ≃L[𝕜] X) (T w) := by
      rw [← h1.tsum_eq]
      exact tsum_congr fun k ↦ by rw [pow_succ']; exact T.apply_symm_apply _
    rw [h2, hsum0.tsum_eq_zero_add]
    rfl
  have hpowM : ∀ n : ℕ, ((T ^ n : X ≃L[𝕜] X) (T w)) ∈ M := by
    intro n
    induction n with
    | zero => exact hTwM
    | succ n ih => rw [pow_succ']; exact hM _ ih
  have hpowN : ∀ k : ℕ, ((T.symm ^ (k + 1) : X ≃L[𝕜] X) (T w)) ∈ N := by
    intro k
    rw [hbwd_step k]
    induction k with
    | zero => exact hwN
    | succ k ih => rw [pow_succ']; exact hN _ ih
  refine ⟨z_fwd + z_bwd, ?_, ?_⟩
  · intro hz0
    have hfwd_mem : z_fwd ∈ M := hcompl.isClosed.mem_of_tendsto hsum_fwd.hasSum
      (Filter.Eventually.of_forall fun s ↦ M.sum_mem fun n _ ↦ hpowM n)
    have hbwd_mem : z_bwd ∈ N := hcompl.symm.isClosed.mem_of_tendsto hsum_bwd.hasSum
      (Filter.Eventually.of_forall fun s ↦ N.sum_mem fun k _ ↦ hpowN k)
    have hfwd_eq : z_fwd = -z_bwd := eq_neg_of_add_eq_zero_left hz0
    have hfwd_zero : z_fwd = 0 :=
      (Submodule.disjoint_def.mp hcompl.isCompl.disjoint) z_fwd hfwd_mem
        (hfwd_eq ▸ N.neg_mem hbwd_mem)
    have hbwd_zero : z_bwd = 0 := by
      rw [hfwd_zero, zero_add] at hz0
      exact hz0
    have hTw0 : T w = 0 := by
      have h1 := hTz_bwd
      rw [hbwd_zero, map_zero, add_zero] at h1
      exact h1.symm
    exact hy_ne hTw0
  · rw [map_add, hTz_fwd, hTz_bwd]
    abel

/-- For an invertible hyperbolic operator `T`, any generalized hyperbolic splitting `X = M ⊕ N`
satisfies `M ⊓ T(N) = ⊥` (`Manuscript.tex:781`). -/
theorem IsHyperbolic.inf_map_eq_bot
    {T : X ≃L[𝕜] X} (hT : IsHyperbolic T) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆
      Metric.ball (0 : ℂ) 1) :
    M ⊓ N.map (T : X →ₗ[𝕜] X) = ⊥ := by
  by_contra hne
  obtain ⟨z, hz, hTz⟩ :=
    exists_ne_zero_fixedPoint_of_inf_map_ne_bot hcompl hM hN hMspec hNspec hne
  have h1_spec : (1 : ℂ) ∈ complexSpectrum (T : X →L[𝕜] X) :=
    one_mem_complexSpectrum_of_fixedPoint hz hTz
  have h1_sph : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  exact Set.disjoint_left.mp (isHyperbolic_iff.mp hT) h1_spec h1_sph

/-- For an invertible hyperbolic operator `T`, the subspace `Y = M + T⁻¹(N)` equals `⊤`
(`Manuscript.tex:781`). -/
theorem IsHyperbolic.ghSubspaceY_eq_top
    {T : X ≃L[𝕜] X} (hT : IsHyperbolic T) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N)
    (hMspec : complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hNspec : complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆
      Metric.ball (0 : ℂ) 1) :
    ghSubspaceY T M N = ⊤ := by
  have hdisj : M ⊓ N.map (T : X →ₗ[𝕜] X) = ⊥ :=
    hT.inf_map_eq_bot hcompl hM hN hMspec hNspec
  have hNT : ∀ n ∈ N, T n ∈ N := mapsTo_of_inf_map_eq_bot hcompl hN hdisj
  have hN_le : N ≤ N.comap (T : X →ₗ[𝕜] X) := fun n hn ↦ hNT n hn
  rw [ghSubspaceY_def, eq_top_iff, ← hcompl.isCompl.codisjoint.eq_top]
  exact sup_le_sup_left hN_le M

/-- Every non-hyperbolic generalized hyperbolic operator `T` admits a nonzero fixed point
`z = ∑_{n = -∞}^∞ T^n y` (`Manuscript.tex:832-837`). -/
theorem exists_ne_zero_fixedPoint_of_not_isHyperbolic
    {T : X ≃L[𝕜] X} (hgh : IsGeneralizedHyperbolic T) (hnot : ¬ IsHyperbolic T) :
    ∃ z : X, z ≠ 0 ∧ T z = z := by
  obtain ⟨M, N, hcompl, hM, hN, hMspec, hNspec⟩ := isGeneralizedHyperbolic_iff.mp hgh
  have hne : M ⊓ N.map (T : X →ₗ[𝕜] X) ≠ ⊥ := fun hdisj ↦
    hnot (isHyperbolic_of_inf_map_eq_bot hcompl hM hN hMspec hNspec hdisj)
  exact exists_ne_zero_fixedPoint_of_inf_map_ne_bot hcompl hM hN hMspec hNspec hne

end NonHyperbolicFixedPoint

end Papers.arxiv_2404_10410
