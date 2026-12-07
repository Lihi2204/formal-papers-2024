module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Papers.arxiv_2401_16316.FourierProjection
public import Papers.arxiv_2401_16316.FourierQuadrature
public import Papers.arxiv_2401_16316.GridSpaces
public import Papers.arxiv_2401_16316.InverseInequality
public import Papers.arxiv_2401_16316.TorusSpaces
public import Papers.arxiv_2401_16316.TorusSobolev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete $H_h^{-1}$--Laplacian Duality and Spectral Multiplier Consistency

Establishes the discrete $H_h^{-1}$--Laplacian duality identities and the $O(h^2)$ spectral
consistency bounds between the continuous torus Laplacian eigenvalues $\Lambda_k$
(`UnitAddTorus.periodicFreqSq 1 k`) and the finite-difference Laplacian eigenvalues
$\lambda_{\mathrm{mod}}$ (`laplacianEigenval (2 * K + 1) mod`).

## Main declarations

- `Papers.arxiv_2401_16316.hMinusOneInner_discreteLaplacian`,
  `Papers.arxiv_2401_16316.hMinusOneNorm_discreteLaplacian`,
  `Papers.arxiv_2401_16316.abs_cellInner_meanZero_le`, and
  `Papers.arxiv_2401_16316.two_mul_hMinusOneInner_sub_eq`: discrete $H_h^{-1}$--Laplacian
  duality and bilinear identities.
- `Papers.arxiv_2401_16316.periodicFreqSq_sub_laplacianEigenval_le`,
  `Papers.arxiv_2401_16316.hMinusOneNorm_laplacian_proj_sub_le`, and
  `Papers.arxiv_2401_16316.hMinusOneNorm_biharmonic_proj_sub_le`: $O(h^2)$ spectral
  consistency bounds in $H_h^{-1}$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Section 2.3:
  spectral consistency ingredients for `\label{thm:preliminary-convergence}` (Equation (2.15)).

## Formalization notes

None in the definitions and results established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Complex
open scoped BigOperators InnerProductSpace

/-! ### 1. Discrete $H_h^{-1}$--Laplacian Duality and Bilinear Identities -/

lemma gridSample_fourierProj_congr_deg (K m₁ m₂ : ℕ) {k : ℕ} (u : TorusCk k) :
    gridSample (N := 2 * K + 1) (fourierProj K m₁ u) =
      gridSample (N := 2 * K + 1) (fourierProj K m₂ u) := by
  ext p
  rw [gridSample_apply, gridSample_apply, fourierProj_apply, fourierProj_apply,
    fourierProjOfL2_apply, fourierProjOfL2_apply]

lemma weightedInvElliptic_discreteLaplacian {N : ℕ} [NeZero N] (g : GridFun N) :
    (weightedInvElliptic (unitEdgeCoeff N)
      ⟨discreteLaplacian g, (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian g)⟩).1 =
      -(g - fun _ ↦ gridMean g) := by
  let lhs : MeanZeroGrid N := weightedInvElliptic (unitEdgeCoeff N)
    ⟨discreteLaplacian g, (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian g)⟩
  let rhs : MeanZeroGrid N := ⟨-(g - fun _ ↦ gridMean g), by
    rw [mem_meanZeroGrid_iff, show -(g - fun _ : GridIdx N ↦ gridMean g) =
      (fun _ : GridIdx N ↦ gridMean g) - g from by ext p; simp,
      gridMean_sub, gridMean_const, sub_self]⟩
  have heq : lhs = rhs := by
    apply weightedEllipticOp_injective (unitEdgeCoeff N)
    dsimp only [lhs]
    rw [weightedElliptic_weightedInvElliptic]
    apply Subtype.ext
    ext p
    have hw : (weightedEllipticOp (unitEdgeCoeff N) rhs).1 = -discreteLaplacian rhs.1 := by
      have hsub : rhs = weightedInvElliptic (unitEdgeCoeff N)
          (weightedEllipticOp (unitEdgeCoeff N) rhs) :=
        (weightedInvElliptic_weightedElliptic (unitEdgeCoeff N) rhs).symm
      have hdl := discreteLaplacian_weightedInvElliptic (weightedEllipticOp (unitEdgeCoeff N) rhs)
      rw [← hsub] at hdl
      ext q
      have hq := congrFun hdl q
      simp only [Pi.neg_apply] at hq ⊢
      linarith
    have hconst : discreteLaplacian (fun _ : GridIdx N ↦ gridMean g) = 0 :=
      discreteLaplacian_eq_zero_of_const fun _ _ ↦ rfl
    have hneg : rhs.1 = (fun _ : GridIdx N ↦ gridMean g) - g := by
      ext q; simp [rhs]
    change discreteLaplacian g p = (weightedEllipticOp (unitEdgeCoeff N) rhs).1 p
    rw [hw, hneg, discreteLaplacian_sub, hconst, zero_sub]
    simp only [Pi.neg_apply, neg_neg]
  exact congrArg Subtype.val heq

lemma hMinusOneInner_discreteLaplacian {N : ℕ} [NeZero N] (u : MeanZeroGrid N)
    (g : GridFun N) :
    hMinusOneInner u
        ⟨discreteLaplacian g, (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian g)⟩ =
      -cellInner u.1 g := by
  rw [hMinusOneInner_eq_cellInner, weightedInvElliptic_discreteLaplacian]
  have heq : -(g - fun _ : GridIdx N ↦ gridMean g) = (fun _ : GridIdx N ↦ gridMean g) - g := by
    ext p; simp
  rw [heq, cellInner_sub_right, cellInner_comm u.1 (fun _ ↦ gridMean g),
    cellInner_const_meanZero (fun _ _ ↦ rfl) u, zero_sub]

lemma hMinusOneNorm_discreteLaplacian {N : ℕ} [NeZero N] (g : GridFun N) :
    hMinusOneNorm
        ⟨discreteLaplacian g, (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian g)⟩ =
      gradNorm g := by
  have hsq : (hMinusOneNorm ⟨discreteLaplacian g,
      (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian g)⟩) ^ 2 = (gradNorm g) ^ 2 := by
    rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm,
      weightedInvElliptic_discreteLaplacian, sq_gradNorm, sq_gradNorm, edgeInner_grad_def,
      edgeInner_grad_def]
    congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;>
      simp only [Pi.neg_apply, Pi.sub_apply] <;> ring
  nlinarith [hMinusOneNorm_nonneg ⟨discreteLaplacian g,
    (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian g)⟩, gradNorm_nonneg g]

lemma abs_cellInner_meanZero_le {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    |cellInner u.1 v.1| ≤ gradNorm u.1 * hMinusOneNorm v := by
  let ψ := weightedInvElliptic (unitEdgeCoeff N) v
  have hv : v.1 = -discreteLaplacian ψ.1 := by
    ext p
    have h := congrFun (discreteLaplacian_weightedInvElliptic v) p
    simp only [Pi.neg_apply] at h ⊢
    linarith
  have hcell : cellInner u.1 v.1 = edgeInner (discreteGrad u.1) (discreteGrad ψ.1) := by
    rw [hv]
    have hneg : (-discreteLaplacian ψ.1 : GridFun N) = (-1 : ℝ) • discreteLaplacian ψ.1 := by
      ext p; simp
    rw [hneg, cellInner_smul_right, inner_discreteLaplacian_eq_neg]
    ring
  have hψ_norm : gradNorm ψ.1 = hMinusOneNorm v := by
    have hsq : (gradNorm ψ.1) ^ 2 = (hMinusOneNorm v) ^ 2 := by
      rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm]
    nlinarith [gradNorm_nonneg ψ.1, hMinusOneNorm_nonneg v]
  rw [hcell, ← hψ_norm]
  exact abs_edgeInner_grad_le u.1 ψ.1

lemma two_mul_hMinusOneInner_sub_eq {N : ℕ} [NeZero N] (a b : MeanZeroGrid N) :
    2 * hMinusOneInner a (a - b) =
      (hMinusOneNorm a) ^ 2 - (hMinusOneNorm b) ^ 2 + (hMinusOneNorm (a - b)) ^ 2 := by
  rw [sq_hMinusOneNorm a, sq_hMinusOneNorm b, sq_hMinusOneNorm (a - b)]
  rw [hMinusOneInner_sub_right, hMinusOneInner_sub_left, hMinusOneInner_sub_right,
    hMinusOneInner_sub_right, hMinusOneInner_comm b a]
  ring

/-! ### 2. Spectral Multiplier Consistency Estimates ($\Lambda_k - \lambda_{\mathrm{mod}}$) -/

lemma abs_sub_sin_le_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 6 := by
  refine ⟨sub_nonneg.mpr (Real.sin_le hx), ?_⟩
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (1 - Real.cos t)
  let g : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - (t - Real.sin t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1
      ring
    exact h1.sub h2
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hf_deriv t).deriv]
    rw [interior_Ici] at ht
    exact sub_nonneg.mpr (Real.sin_le ht.le)
  have hf_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t := fun t ht ↦ by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hf_mono (by simp) ht ht
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hg_deriv t).deriv]
    rw [interior_Ici] at ht
    exact hf_nn t ht.le
  have hg0 : g 0 = 0 := by simp [g]
  have hgx := hg_mono (by simp) hx hx
  rw [hg0] at hgx
  dsimp [g] at hgx
  linarith

lemma sq_sub_sin_sq_le (x : ℝ) :
    0 ≤ x ^ 2 - (Real.sin x) ^ 2 ∧ x ^ 2 - (Real.sin x) ^ 2 ≤ x ^ 4 / 3 := by
  suffices h : ∀ t : ℝ, 0 ≤ t →
      0 ≤ t ^ 2 - (Real.sin t) ^ 2 ∧ t ^ 2 - (Real.sin t) ^ 2 ≤ t ^ 4 / 3 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have h1 := h (-x) (neg_nonneg.mpr hx)
      simpa only [neg_sq, Real.sin_neg, show (-x) ^ 4 = x ^ 4 by ring] using h1
  intro t ht
  obtain ⟨hlo, hhi⟩ := abs_sub_sin_le_cube_div_six ht
  have hplus_nn : 0 ≤ t + Real.sin t := by
    have ha : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
    rw [abs_of_nonneg ht, abs_le] at ha
    linarith
  have hplus_le : t + Real.sin t ≤ 2 * t := by
    linarith [Real.sin_le ht]
  have hfac : t ^ 2 - (Real.sin t) ^ 2 = (t - Real.sin t) * (t + Real.sin t) := by ring
  rw [hfac]
  refine ⟨mul_nonneg hlo hplus_nn, ?_⟩
  calc (t - Real.sin t) * (t + Real.sin t)
      ≤ (t ^ 3 / 6) * (2 * t) := mul_le_mul hhi hplus_le hplus_nn (by positivity)
    _ = t ^ 4 / 3 := by ring

theorem periodicFreqSq_sub_laplacianEigenval_le (K : ℕ) (mod : Fin 2 → ZMod (2 * K + 1)) :
    0 ≤ UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) - laplacianEigenval (2 * K + 1) mod ∧
      UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) - laplacianEigenval (2 * K + 1) mod ≤
        (1 / 12 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
          (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 2 := by
  let N := 2 * K + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1d : ∀ z : ZMod N,
      0 ≤ (2 * Real.pi * (symRep N z : ℝ) / 1) ^ 2 -
          4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 ∧
        (2 * Real.pi * (symRep N z : ℝ) / 1) ^ 2 -
          4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * (symRep N z : ℝ) / N)) ^ 2 ≤
          (1 / 12 : ℝ) * (meshSize N) ^ 2 * (2 * Real.pi * (symRep N z : ℝ) / 1) ^ 4 := fun z ↦ by
    let x : ℝ := Real.pi * (symRep N z : ℝ) / N
    obtain ⟨h0, h1⟩ := sq_sub_sin_sq_le x
    have heq1 : (2 * Real.pi * (symRep N z : ℝ) / 1) ^ 2 -
        4 * (N : ℝ) ^ 2 * (Real.sin x) ^ 2 =
        4 * (N : ℝ) ^ 2 * (x ^ 2 - (Real.sin x) ^ 2) := by
      dsimp [x]
      field_simp [hN_pos.ne']
      ring
    have heq2 : 4 * (N : ℝ) ^ 2 * (x ^ 4 / 3) =
        (1 / 12 : ℝ) * (meshSize N) ^ 2 * (2 * Real.pi * (symRep N z : ℝ) / 1) ^ 4 := by
      rw [meshSize_eq]
      dsimp [x]
      field_simp [hN_pos.ne']
      ring
    rw [heq1]
    refine ⟨mul_nonneg (by positivity) h0, ?_⟩
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq heq2
  obtain ⟨h00, h01⟩ := h1d (mod 0)
  obtain ⟨h10, h11⟩ := h1d (mod 1)
  rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two, laplacianEigenval_apply,
    symModeLift_apply, symModeLift_apply]
  refine ⟨by linarith, ?_⟩
  have hadd : ((2 * Real.pi * (symRep N (mod 0) : ℝ) / 1) ^ 2 +
      (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1) ^ 2) -
      4 * (N : ℝ) ^ 2 *
        ((Real.sin (Real.pi * (symRep N (mod 0) : ℝ) / N)) ^ 2 +
          (Real.sin (Real.pi * (symRep N (mod 1) : ℝ) / N)) ^ 2) ≤
      (1 / 12 : ℝ) * (meshSize N) ^ 2 *
        ((2 * Real.pi * (symRep N (mod 0) : ℝ) / 1) ^ 4 +
          (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1) ^ 4) := by
    linarith
  have hsq4 : (2 * Real.pi * (symRep N (mod 0) : ℝ) / 1) ^ 4 +
      (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1) ^ 4 ≤
      ((2 * Real.pi * (symRep N (mod 0) : ℝ) / 1) ^ 2 +
        (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (2 * Real.pi * (symRep N (mod 0) : ℝ) / 1),
      sq_nonneg (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1)]
  calc _ ≤ (1 / 12 : ℝ) * (meshSize N) ^ 2 *
        ((2 * Real.pi * (symRep N (mod 0) : ℝ) / 1) ^ 4 +
          (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1) ^ 4) := hadd
    _ ≤ (1 / 12 : ℝ) * (meshSize N) ^ 2 *
        ((2 * Real.pi * (symRep N (mod 0) : ℝ) / 1) ^ 2 +
          (2 * Real.pi * (symRep N (mod 1) : ℝ) / 1) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq4 (by positivity)

private lemma gridDFT_gridSample_fourierProj_laplacianL (K d : ℕ) {k : ℕ} (u : TorusCk (k + 2))
    (mod : Fin 2 → ZMod (2 * K + 1)) :
    gridDFT (gridSample (N := 2 * K + 1) (fourierProj K d (TorusCk.laplacianL u))) mod =
      -((UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) : ℝ) : ℂ) *
        gridDFT (gridSample (N := 2 * K + 1) (fourierProj K 4 u)) mod := by
  let kvec := symModeLift K mod
  have hlap : TorusCk.toPeriodicL2 (TorusCk.laplacianL u) =
      (UnitAddTorus.periodicLaplacianL 2 1 k (TorusCk.toPeriodicSobolev u)).val := by
    rw [TorusCk.toPeriodicSobolev_laplacianL, TorusCk.toPeriodicSobolev_val]
  have hc := UnitAddTorus.torusCosCoeff_periodicLaplacianL (TorusCk.toPeriodicSobolev u) kvec
  have hs := UnitAddTorus.torusSinCoeff_periodicLaplacianL (TorusCk.toPeriodicSobolev u) kvec
  rw [TorusCk.toPeriodicSobolev_laplacianL, TorusCk.toPeriodicSobolev_val,
    TorusCk.toPeriodicSobolev_val] at hc hs
  rw [fourierProj_eq, fourierProj_eq, gridDFT_gridSample_fourierProjOfL2,
    gridDFT_gridSample_fourierProjOfL2, hc, hs]
  push_cast
  ring

theorem hMinusOneNorm_laplacian_proj_sub_le (K : ℕ) (u : TorusCk 2)
    (u3 : UnitAddTorus.PeriodicSobolev 2 1 3) (hu3 : u3.val = TorusCk.toPeriodicL2 u) :
    let r : GridFun (2 * K + 1) :=
      gridSample (N := 2 * K + 1) (fourierProj K 0 (TorusCk.laplacianL u)) -
        discreteLaplacian (gridSample (N := 2 * K + 1) (fourierProj K 4 u))
    ∃ hmean : gridMean r = 0,
      hMinusOneNorm ⟨r, (mem_meanZeroGrid_iff _).mpr hmean⟩ ≤
        (Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2 * ‖u3‖ := by
  let r : GridFun (2 * K + 1) :=
    gridSample (N := 2 * K + 1) (fourierProj K 0 (TorusCk.laplacianL u)) -
      discreteLaplacian (gridSample (N := 2 * K + 1) (fourierProj K 4 u))
  have hmean1 : gridMean (gridSample (N := 2 * K + 1) (fourierProj K 0 (TorusCk.laplacianL u))) =
      0 := by
    rw [gridMean_gridSample_fourierProj]
    rw [show (fun z ↦ TorusCk.laplacianL u z) =
      fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 u) z +
        TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 u) z from by
      ext z; exact TorusCk.laplacianL_apply u z]
    have hi0 : Integrable (fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 u) z)
        volume :=
      (TorusCk.partialDerivL 0
        (TorusCk.partialDerivL 0 u)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hi1 : Integrable (fun z ↦ TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 u) z)
        volume :=
      (TorusCk.partialDerivL 1
        (TorusCk.partialDerivL 1 u)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_add hi0 hi1, TorusCk.integral_partialDerivL_eq_zero,
      TorusCk.integral_partialDerivL_eq_zero, add_zero]
  have hmean : gridMean r = 0 := by
    dsimp [r]
    rw [gridMean_sub, hmean1, gridMean_discreteLaplacian, sub_zero]
  refine ⟨hmean, ?_⟩
  let rMZ : MeanZeroGrid (2 * K + 1) := ⟨r, (mem_meanZeroGrid_iff _).mpr hmean⟩
  have hrhs_nn : 0 ≤ (Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2 * ‖u3‖ := by
    have := Real.pi_pos
    positivity
  have hsq : (hMinusOneNorm rMZ) ^ 2 ≤
      ((Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2 * ‖u3‖) ^ 2 := by
    rw [hMinusOneNorm_sq_eq_sum_norm_gridDFT]
    have hdft : ∀ mod : Fin 2 → ZMod (2 * K + 1),
        ‖gridDFT rMZ.1 mod‖ ^ 2 =
          (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
            laplacianEigenval (2 * K + 1) mod) ^ 2 *
          ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (UnitAddTorus.torusCosCoeff u3.val (symModeLift K mod) ^ 2 +
            UnitAddTorus.torusSinCoeff u3.val (symModeLift K mod) ^ 2) := fun mod ↦ by
      have hsub : gridDFT rMZ.1 mod =
          (-((UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) : ℝ) -
            (laplacianEigenval (2 * K + 1) mod : ℝ)) : ℂ) *
            gridDFT (gridSample (N := 2 * K + 1) (fourierProj K 4 u)) mod := by
        change gridDFT (gridSample (N := 2 * K + 1) (fourierProj K 0 (TorusCk.laplacianL u)) -
          discreteLaplacian (gridSample (N := 2 * K + 1) (fourierProj K 4 u))) mod = _
        rw [gridDFT_sub, Pi.sub_apply, gridDFT_gridSample_fourierProj_laplacianL K 0 u mod,
          gridDFT_discreteLaplacian]
        push_cast
        ring
      rw [hsub, norm_mul, mul_pow, fourierProj_eq, norm_sq_gridDFT_gridSample_fourierProjOfL2, hu3]
      have hnorm : ‖(-((UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) : ℝ) -
          (laplacianEigenval (2 * K + 1) mod : ℝ)) : ℂ)‖ ^ 2 =
          (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
            laplacianEigenval (2 * K + 1) mod) ^ 2 := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, neg_sq]
      rw [hnorm]
      ring
    have hN_ne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum_eq : (((2 * K + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          (if mod = 0 then (0 : ℝ) else (laplacianEigenval (2 * K + 1) mod)⁻¹) *
            ‖gridDFT rMZ.1 mod‖ ^ 2 =
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          (if mod = 0 then (0 : ℝ) else
            (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
              laplacianEigenval (2 * K + 1) mod) ^ 2 *
              (laplacianEigenval (2 * K + 1) mod)⁻¹) *
            (UnitAddTorus.torusCosCoeff u3.val (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff u3.val (symModeLift K mod) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mod _ ↦ ?_
      rw [hdft mod]
      split_ifs
      · simp
      · field_simp [hN_ne]
    rw [hsum_eq]
    have hle1 : ∑ mod : Fin 2 → ZMod (2 * K + 1),
          (if mod = 0 then (0 : ℝ) else
            (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
              laplacianEigenval (2 * K + 1) mod) ^ 2 *
              (laplacianEigenval (2 * K + 1) mod)⁻¹) *
            (UnitAddTorus.torusCosCoeff u3.val (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff u3.val (symModeLift K mod) ^ 2) ≤
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          ((Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2) ^ 2 *
            ((1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 *
              (UnitAddTorus.torusCosCoeff u3.val (symModeLift K mod) ^ 2 +
                UnitAddTorus.torusSinCoeff u3.val (symModeLift K mod) ^ 2)) := by
      refine Finset.sum_le_sum fun mod _ ↦ ?_
      by_cases hm0 : mod = 0
      · subst hm0
        simp only [↓reduceIte, zero_mul]
        exact mul_nonneg (sq_nonneg _)
          (mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 3 _).le (by positivity))
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm0]
        obtain ⟨hsub0, hsub1⟩ := periodicFreqSq_sub_laplacianEigenval_le K mod
        have hk_ne : symModeLift K mod ≠ 0 := by
          rwa [ne_eq, symModeLift_eq_zero_iff]
        have hlam_pos : 0 < UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) :=
          UnitAddTorus.periodicFreqSq_pos_of_ne_zero one_ne_zero hk_ne
        have heig_pos : 0 < laplacianEigenval (2 * K + 1) mod :=
          laplacianEigenval_pos_of_ne_zero hm0
        have heig_lo := four_div_pi_sq_mul_periodicFreqSq_le_laplacianEigenval K mod
        have hdiff_sq : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
            laplacianEigenval (2 * K + 1) mod) ^ 2 ≤
            ((1 / 12 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
              (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hsub0 hsub1 2
        have hinv_le : (laplacianEigenval (2 * K + 1) mod)⁻¹ ≤
            ((4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod))⁻¹ :=
          inv_anti₀ (by positivity) heig_lo
        have hmult : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
            laplacianEigenval (2 * K + 1) mod) ^ 2 * (laplacianEigenval (2 * K + 1) mod)⁻¹ ≤
            ((Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2) ^ 2 *
              (1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 := by
          have h1 : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
              laplacianEigenval (2 * K + 1) mod) ^ 2 * (laplacianEigenval (2 * K + 1) mod)⁻¹ ≤
              ((1 / 12 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
                (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 2) ^ 2 *
              ((4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod))⁻¹ :=
            mul_le_mul hdiff_sq hinv_le (inv_nonneg.mpr heig_pos.le) (by positivity)
          have h2 : ((1 / 12 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
              (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 2) ^ 2 *
              ((4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod))⁻¹ =
              ((Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2) ^ 2 *
                (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 := by
            field_simp [Real.pi_ne_zero, hlam_pos.ne']
            ring
          have h3 : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 ≤
              (1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 :=
            pow_le_pow_left₀ hlam_pos.le (by linarith) 3
          exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmult (by positivity)
    have hhs := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq u3
    have hbox := (sum_fourierModeBox_eq_sum_zmod K
      (fun k ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 3 *
        (UnitAddTorus.torusCosCoeff u3.val k ^ 2 +
          UnitAddTorus.torusSinCoeff u3.val k ^ 2))).symm
    have hsub := hhs.summable.sum_le_tsum (fourierModeBox K) fun k _ ↦ by
      rw [one_pow, one_mul]
      exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 3 k).le (by positivity)
    rw [hhs.tsum_eq] at hsub
    have hsub' : ∑ k ∈ fourierModeBox K, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 3 *
        (UnitAddTorus.torusCosCoeff u3.val k ^ 2 + UnitAddTorus.torusSinCoeff u3.val k ^ 2) ≤
        ‖u3‖ ^ 2 := by
      simpa only [one_pow, one_mul] using hsub
    rw [← Finset.mul_sum, hbox] at hle1
    calc _ ≤ _ := hle1
      _ ≤ ((Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2) ^ 2 * ‖u3‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub' (sq_nonneg _)
      _ = ((Real.pi / 24) * (meshSize (2 * K + 1)) ^ 2 * ‖u3‖) ^ 2 := by ring
  nlinarith [hMinusOneNorm_nonneg rMZ]

theorem hMinusOneNorm_biharmonic_proj_sub_le (K : ℕ) (w : TorusCk 4)
    (w5 : UnitAddTorus.PeriodicSobolev 2 1 5) (hw5 : w5.val = TorusCk.toPeriodicL2 w) :
    let r : GridFun (2 * K + 1) :=
      gridSample (N := 2 * K + 1) (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w))) -
        discreteLaplacian
          (discreteLaplacian (gridSample (N := 2 * K + 1) (fourierProj K 4 w)))
    ∃ hmean : gridMean r = 0,
      hMinusOneNorm ⟨r, (mem_meanZeroGrid_iff _).mpr hmean⟩ ≤
        (Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2 * ‖w5‖ := by
  let r : GridFun (2 * K + 1) :=
    gridSample (N := 2 * K + 1) (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w))) -
      discreteLaplacian
        (discreteLaplacian (gridSample (N := 2 * K + 1) (fourierProj K 4 w)))
  have hmean1 : gridMean (gridSample (N := 2 * K + 1)
      (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w)))) = 0 := by
    rw [gridMean_gridSample_fourierProj]
    have heq : (fun z ↦ TorusCk.laplacianL (TorusCk.laplacianL w) z) =
        fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 (TorusCk.laplacianL w)) z +
          TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 (TorusCk.laplacianL w)) z := by
      ext z; exact TorusCk.laplacianL_apply (TorusCk.laplacianL w) z
    have hi0 : Integrable
        (fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 (TorusCk.laplacianL w)) z)
        volume :=
      Continuous.integrable_of_hasCompactSupport
        (TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 (TorusCk.laplacianL w))).continuous
        (.of_compactSpace _)
    have hi1 : Integrable
        (fun z ↦ TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 (TorusCk.laplacianL w)) z)
        volume :=
      Continuous.integrable_of_hasCompactSupport
        (TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 (TorusCk.laplacianL w))).continuous
        (.of_compactSpace _)
    rw [heq, integral_add hi0 hi1, TorusCk.integral_partialDerivL_eq_zero,
      TorusCk.integral_partialDerivL_eq_zero, add_zero]
  have hmean : gridMean r = 0 := by
    dsimp [r]
    rw [gridMean_sub, hmean1, gridMean_discreteLaplacian, sub_zero]
  refine ⟨hmean, ?_⟩
  let rMZ : MeanZeroGrid (2 * K + 1) := ⟨r, (mem_meanZeroGrid_iff _).mpr hmean⟩
  have hrhs_nn : 0 ≤ (Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2 * ‖w5‖ := by
    have := Real.pi_pos
    positivity
  have hsq : (hMinusOneNorm rMZ) ^ 2 ≤
      ((Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2 * ‖w5‖) ^ 2 := by
    rw [hMinusOneNorm_sq_eq_sum_norm_gridDFT]
    have hdft : ∀ mod : Fin 2 → ZMod (2 * K + 1),
        ‖gridDFT rMZ.1 mod‖ ^ 2 =
          (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
            (laplacianEigenval (2 * K + 1) mod) ^ 2) ^ 2 *
          ((2 * K + 1 : ℕ) : ℝ) ^ 4 *
          (UnitAddTorus.torusCosCoeff w5.val (symModeLift K mod) ^ 2 +
            UnitAddTorus.torusSinCoeff w5.val (symModeLift K mod) ^ 2) := fun mod ↦ by
      have h1 := gridDFT_gridSample_fourierProj_laplacianL K 0 (TorusCk.laplacianL w) mod
      have h2 := gridDFT_gridSample_fourierProj_laplacianL K 4 w mod
      have hbi : gridDFT (gridSample (N := 2 * K + 1)
            (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w)))) mod =
          ((UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 : ℝ) : ℂ) *
            gridDFT (gridSample (N := 2 * K + 1) (fourierProj K 4 w)) mod := by
        rw [h1, h2]
        push_cast
        ring
      have hsub : gridDFT rMZ.1 mod =
          (((UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 : ℝ) -
            (laplacianEigenval (2 * K + 1) mod) ^ 2 : ℝ) : ℂ) *
            gridDFT (gridSample (N := 2 * K + 1) (fourierProj K 4 w)) mod := by
        change gridDFT (gridSample (N := 2 * K + 1)
            (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w))) -
          discreteLaplacian
            (discreteLaplacian (gridSample (N := 2 * K + 1) (fourierProj K 4 w)))) mod = _
        rw [gridDFT_sub, Pi.sub_apply, hbi, gridDFT_discreteLaplacian, gridDFT_discreteLaplacian]
        push_cast
        ring
      rw [hsub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        fourierProj_eq, norm_sq_gridDFT_gridSample_fourierProjOfL2, hw5]
      ring
    have hN_ne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum_eq : (((2 * K + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          (if mod = 0 then (0 : ℝ) else (laplacianEigenval (2 * K + 1) mod)⁻¹) *
            ‖gridDFT rMZ.1 mod‖ ^ 2 =
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          (if mod = 0 then (0 : ℝ) else
            (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
              (laplacianEigenval (2 * K + 1) mod) ^ 2) ^ 2 *
              (laplacianEigenval (2 * K + 1) mod)⁻¹) *
            (UnitAddTorus.torusCosCoeff w5.val (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff w5.val (symModeLift K mod) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mod _ ↦ ?_
      rw [hdft mod]
      split_ifs
      · simp
      · field_simp [hN_ne]
    rw [hsum_eq]
    have hle1 : ∑ mod : Fin 2 → ZMod (2 * K + 1),
          (if mod = 0 then (0 : ℝ) else
            (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
              (laplacianEigenval (2 * K + 1) mod) ^ 2) ^ 2 *
              (laplacianEigenval (2 * K + 1) mod)⁻¹) *
            (UnitAddTorus.torusCosCoeff w5.val (symModeLift K mod) ^ 2 +
              UnitAddTorus.torusSinCoeff w5.val (symModeLift K mod) ^ 2) ≤
        ∑ mod : Fin 2 → ZMod (2 * K + 1),
          ((Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2) ^ 2 *
            ((1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 5 *
              (UnitAddTorus.torusCosCoeff w5.val (symModeLift K mod) ^ 2 +
                UnitAddTorus.torusSinCoeff w5.val (symModeLift K mod) ^ 2)) := by
      refine Finset.sum_le_sum fun mod _ ↦ ?_
      by_cases hm0 : mod = 0
      · subst hm0
        simp only [↓reduceIte, zero_mul]
        exact mul_nonneg (sq_nonneg _)
          (mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 5 _).le (by positivity))
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm0]
        obtain ⟨hsub0, hsub1⟩ := periodicFreqSq_sub_laplacianEigenval_le K mod
        have hk_ne : symModeLift K mod ≠ 0 := by rwa [ne_eq, symModeLift_eq_zero_iff]
        have hlam_pos : 0 < UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) :=
          UnitAddTorus.periodicFreqSq_pos_of_ne_zero one_ne_zero hk_ne
        have heig_pos : 0 < laplacianEigenval (2 * K + 1) mod :=
          laplacianEigenval_pos_of_ne_zero hm0
        have heig_le := laplacianEigenval_le_periodicFreqSq K mod
        have heig_lo := four_div_pi_sq_mul_periodicFreqSq_le_laplacianEigenval K mod
        have hdiff_fac : UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
            (laplacianEigenval (2 * K + 1) mod) ^ 2 =
            (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) -
              laplacianEigenval (2 * K + 1) mod) *
            (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) +
              laplacianEigenval (2 * K + 1) mod) := by ring
        have hplus_le : UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) +
            laplacianEigenval (2 * K + 1) mod ≤
            2 * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) := by linarith
        have hdiff_nn : 0 ≤ UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
            (laplacianEigenval (2 * K + 1) mod) ^ 2 := by
          rw [hdiff_fac]
          exact mul_nonneg hsub0 (by linarith [laplacianEigenval_nonneg (2 * K + 1) mod])
        have hdiff_bd : UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
            (laplacianEigenval (2 * K + 1) mod) ^ 2 ≤
            (1 / 6 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
              (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 := by
          rw [hdiff_fac]
          calc _ ≤ ((1 / 12 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
                (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 2) *
                (2 * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) :=
                mul_le_mul hsub1 hplus_le (by linarith [laplacianEigenval_nonneg (2 * K + 1) mod])
                  (by positivity)
            _ = (1 / 6 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
                (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3 := by ring
        have hdiff_sq : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
            (laplacianEigenval (2 * K + 1) mod) ^ 2) ^ 2 ≤
            ((1 / 6 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
              (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3) ^ 2 :=
          pow_le_pow_left₀ hdiff_nn hdiff_bd 2
        have hinv_le : (laplacianEigenval (2 * K + 1) mod)⁻¹ ≤
            ((4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod))⁻¹ :=
          inv_anti₀ (by positivity) heig_lo
        have hmult : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
            (laplacianEigenval (2 * K + 1) mod) ^ 2) ^ 2 *
              (laplacianEigenval (2 * K + 1) mod)⁻¹ ≤
            ((Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2) ^ 2 *
              (1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 5 := by
          have h1 : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod) ^ 2 -
              (laplacianEigenval (2 * K + 1) mod) ^ 2) ^ 2 *
                (laplacianEigenval (2 * K + 1) mod)⁻¹ ≤
              ((1 / 6 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
                (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3) ^ 2 *
              ((4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod))⁻¹ :=
            mul_le_mul hdiff_sq hinv_le (inv_nonneg.mpr heig_pos.le) (by positivity)
          have h2 : ((1 / 6 : ℝ) * (meshSize (2 * K + 1)) ^ 2 *
              (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 3) ^ 2 *
              ((4 / Real.pi ^ 2) * UnitAddTorus.periodicFreqSq 1 (symModeLift K mod))⁻¹ =
              ((Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2) ^ 2 *
                (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 5 := by
            field_simp [Real.pi_ne_zero, hlam_pos.ne']
            ring
          have h3 : (UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 5 ≤
              (1 + UnitAddTorus.periodicFreqSq 1 (symModeLift K mod)) ^ 5 :=
            pow_le_pow_left₀ hlam_pos.le (by linarith) 5
          exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmult (by positivity)
    have hhs := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq w5
    have hbox := (sum_fourierModeBox_eq_sum_zmod K
      (fun k ↦ (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 5 *
        (UnitAddTorus.torusCosCoeff w5.val k ^ 2 +
          UnitAddTorus.torusSinCoeff w5.val k ^ 2))).symm
    have hsub := hhs.summable.sum_le_tsum (fourierModeBox K) fun k _ ↦ by
      rw [one_pow, one_mul]
      exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 5 k).le (by positivity)
    rw [hhs.tsum_eq] at hsub
    have hsub' : ∑ k ∈ fourierModeBox K, (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 5 *
        (UnitAddTorus.torusCosCoeff w5.val k ^ 2 + UnitAddTorus.torusSinCoeff w5.val k ^ 2) ≤
        ‖w5‖ ^ 2 := by
      simpa only [one_pow, one_mul] using hsub
    rw [← Finset.mul_sum, hbox] at hle1
    calc _ ≤ _ := hle1
      _ ≤ ((Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2) ^ 2 * ‖w5‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub' (sq_nonneg _)
      _ = ((Real.pi / 12) * (meshSize (2 * K + 1)) ^ 2 * ‖w5‖) ^ 2 := by ring
  nlinarith [hMinusOneNorm_nonneg rMZ]

end Papers.arxiv_2401_16316
