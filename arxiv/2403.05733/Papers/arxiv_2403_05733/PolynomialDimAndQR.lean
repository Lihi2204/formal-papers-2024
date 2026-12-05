module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Dimension of $\mathbb{P}_n(S^2)$, Triangular Spherical Harmonics, and QR Orthonormalization

This module formalizes the polynomial space dimension, triangular spherical-harmonic basis,
QR orthonormalization over positive-weight cubature nodes, and matrix/kernel representations of
hyperinterpolation from `sphpoly.tex`.

## Main declarations

* **Dimension of $\mathbb{P}_n(S^2)$**:
  `Papers.arxiv_2403_05733.finrank_harmonicSubmodule_fin_three`,
  `Papers.arxiv_2403_05733.spherePolySubmodule_eq_biSup_sphericalHarmonicSubmodule`,
  `Papers.arxiv_2403_05733.iSupIndep_sphericalHarmonicSubmodule`,
  `Papers.arxiv_2403_05733.finiteDimensional_spherePolySubmodule`,
  `Papers.arxiv_2403_05733.finrank_spherePolySubmodule`,
  `Papers.arxiv_2403_05733.spherePolySubmodule_strictMono`.
* **Triangular spherical-harmonic basis**:
  `Papers.arxiv_2403_05733.triangularDeg`,
  `Papers.arxiv_2403_05733.triangularIndexEquiv`,
  `Papers.arxiv_2403_05733.sphericalHarmonicTriangularBasis`,
  `Papers.arxiv_2403_05733.sphericalHarmonicTriangularBasis_linearIndependent`,
  `Papers.arxiv_2403_05733.span_sphericalHarmonicTriangularBasis`,
  `Papers.arxiv_2403_05733.integral_sphericalHarmonicTriangularBasis_mul`,
  `Papers.arxiv_2403_05733.sphericalHarmonicTriangularBasis_degree`.
* **QR orthonormalization and matrix hyperinterpolation**:
  `Papers.arxiv_2403_05733.vandermondeMatrix`,
  `Papers.arxiv_2403_05733.sqrtWeightMatrix`,
  `Papers.arxiv_2403_05733.IsNodeDetermining`,
  `Papers.arxiv_2403_05733.isNodeDetermining_of_isExactOfDegree`,
  `Papers.arxiv_2403_05733.qrFactorQ`, `Papers.arxiv_2403_05733.qrFactorR`,
  `Papers.arxiv_2403_05733.exists_qr_of_isNodeDetermining`,
  `Papers.arxiv_2403_05733.qrTransformedBasis`,
  `Papers.arxiv_2403_05733.isQuadOrthonormal_qrTransformedBasis`,
  `Papers.arxiv_2403_05733.integral_qrTransformedBasis_mul_of_isQuadratureExactOn`,
  `Papers.arxiv_2403_05733.qrTransformedBasis_mem_span_le`,
  `Papers.arxiv_2403_05733.qrTransformedBasis_notMem_filtration_of_iSupIndep`,
  `Papers.arxiv_2403_05733.sphericalQRBasis_orthonormal_and_degree`,
  `Papers.arxiv_2403_05733.hyperinterpCoeff_matrix_identities`,
  `Papers.arxiv_2403_05733.reproducingKernel`,
  `Papers.arxiv_2403_05733.hyperinterp_eq_sum_kernel`.

## Source correspondence

* `sphpoly.tex`:
  * Dimension $\dim \mathbb{P}_n(S^2) = (n+1)^2$: Introduction and Hyperinterpolation setup.
  * Vandermonde QR factorization $\sqrt{W} V_n = Q R$ and orthonormal basis transformation
    $p = \phi R^{-1}$ preserving discrete and $L^2(\mu)$ orthonormality.
  * Triangular degree preservation under upper-triangular $R^{-1}$ for spherical harmonics.
  * Matrix coefficient identity $c^* = U_n^T W f = (\sqrt{W} U_n)^T \sqrt{W} f = Q^T \sqrt{W} f$
    and reproducing-kernel expansion of the hyperinterpolant.

## Formalization Notes

* In the kernel expansion display of `sphpoly.tex`, the outer sum
  upper index is printed as `N_n` instead of the number of cubature nodes `M`. Because the
  discrete inner product runs over all `M` nodes, `hyperinterp_eq_sum_kernel` proves the corrected
  expansion over `Fin M`.
-/

public section

noncomputable section

open MeasureTheory Metric
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_05733

/-! ### Section 1: Dimension of $\mathbb{P}_n(S^2)$ -/

section Dimension

private lemma multichoose_three_add_two_sub (e : ℕ) :
    Nat.multichoose 3 (e + 2) - Nat.multichoose 3 e = 2 * (e + 2) + 1 := by
  have h1 : Nat.multichoose 3 (e + 2) = Nat.multichoose 2 (e + 2) + Nat.multichoose 3 (e + 1) :=
    Nat.multichoose_succ_succ 2 (e + 1)
  have h2 : Nat.multichoose 3 (e + 1) = Nat.multichoose 2 (e + 1) + Nat.multichoose 3 e :=
    Nat.multichoose_succ_succ 2 e
  rw [h1, h2, Nat.multichoose_two, Nat.multichoose_two]
  omega

/-- The space of homogeneous harmonic polynomials of degree `d` in `3` real variables has
dimension `2 * d + 1`. -/
theorem finrank_harmonicSubmodule_fin_three (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) = 2 * d + 1 := by
  match d with
  | 0 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Fintype.card_fin,
      Nat.multichoose_zero_right]
  | 1 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin,
      Nat.multichoose_one_right]
  | e + 2 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
      multichoose_three_add_two_sub]

/-- The space of degree-`d` spherical harmonics on $S^2$ has dimension `2 * d + 1`. -/
theorem finrank_sphericalHarmonicSubmodule_fin_three (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d) = 2 * d + 1 := by
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_fin_three]

private lemma sphereCoeLM_apply
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    (ContinuousMap.coeFnAlgHom ℝ).toLinearMap f = (f : _ → ℝ) := rfl

/-- The polynomial subspace `Quadrature.spherePolySubmodule n` on $S^2$ is the image of the
direct sum `⨆ d ≤ n, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d` under function
coercion. -/
theorem spherePolySubmodule_eq_biSup_sphericalHarmonicSubmodule (n : ℕ) :
    Quadrature.spherePolySubmodule n =
      (⨆ (d : ℕ) (_ : d ≤ n), MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d).map
        (ContinuousMap.coeFnAlgHom ℝ).toLinearMap := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rcases Quadrature.mem_spherePolySubmodule_iff.mp hf with ⟨p, hp, hfeq⟩
    refine Submodule.mem_map.mpr
      ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hp,
        ?_⟩
    ext u
    rw [sphereCoeLM_apply, MvPolynomial.sphereEval_apply, hfeq u]
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun d hd Y hY ↦ ?_
    change ((ContinuousMap.coeFnAlgHom ℝ).toLinearMap Y) ∈ Quadrature.spherePolySubmodule n
    rw [sphereCoeLM_apply]
    exact Quadrature.sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule hd hY

private lemma iSupIndep_of_iSupIndep_map {R M M' ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M')
    (hf : Function.Injective f) {m : ι → Submodule R M}
    (hm : iSupIndep fun i ↦ (m i).map f) : iSupIndep m := by
  rw [iSupIndep_def] at hm ⊢
  intro i
  rw [disjoint_iff_inf_le]
  intro x ⟨hxi, hxsup⟩
  have hxmap : f x ∈ (m i).map f ⊓ ⨆ (j : ι) (_ : j ≠ i), (m j).map f := by
    refine ⟨Submodule.mem_map_of_mem hxi, ?_⟩
    have hx' : f x ∈ (⨆ (j : ι) (_ : j ≠ i), m j).map f := Submodule.mem_map_of_mem hxsup
    simp only [Submodule.map_iSup] at hx'
    exact hx'
  have hbot : f x ∈ (⊥ : Submodule R M') := disjoint_iff_inf_le.mp (hm i) hxmap
  rw [Submodule.mem_bot] at hbot ⊢
  exact (map_eq_zero_iff f hf).mp hbot

/-- The spherical harmonic subspaces `MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d` form an
independent family of submodules of `C(sphere 0 1, ℝ)`. -/
theorem iSupIndep_sphericalHarmonicSubmodule :
    iSupIndep (MvPolynomial.sphericalHarmonicSubmodule (Fin 3)) := by
  have hpos : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.IsOpenPosMeasure :=
    MvPolynomial.instIsOpenPosMeasureToSphereVolume
  let toLpLM :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) →ₗ[ℝ]
        Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ).toLinearMap
  have hIndLp : iSupIndep fun d : ℕ ↦
      (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d).map toLpLM := by
    have hfam : iSupIndep (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3)) :=
      MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule.independent
    have hfun : (fun d : ℕ ↦ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d).map toLpLM) =
        MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) := by
      ext d f
      rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def]
    exact hfun ▸ hfam
  exact iSupIndep_of_iSupIndep_map toLpLM (ContinuousMap.toLp_injective _) hIndLp

private def harmonicFunSubmodule (d : ℕ) :
    Submodule ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
  (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d).map
    (ContinuousMap.coeFnAlgHom ℝ).toLinearMap

private lemma iSupIndep_harmonicFunSubmodule : iSupIndep harmonicFunSubmodule :=
  LinearMap.iSupIndep_map (ContinuousMap.coeFnAlgHom ℝ).toLinearMap ContinuousMap.coe_injective
    iSupIndep_sphericalHarmonicSubmodule

private lemma spherePolySubmodule_eq_iSup_fin (n : ℕ) :
    Quadrature.spherePolySubmodule n = ⨆ k : Fin (n + 1), harmonicFunSubmodule k.1 := by
  rw [spherePolySubmodule_eq_biSup_sphericalHarmonicSubmodule, Submodule.map_iSup]
  simp_rw [Submodule.map_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun d hd ↦ ?_
    exact le_iSup (fun k : Fin (n + 1) ↦ harmonicFunSubmodule k.1) ⟨d, Nat.lt_succ_of_le hd⟩
  · refine iSup_le fun k ↦ ?_
    exact le_iSup_of_le k.1 (le_iSup_of_le (Nat.le_of_lt_succ k.isLt) le_rfl)

private lemma harmonicFunSubmodule_le_spherePolySubmodule {n : ℕ} (k : Fin (n + 1)) :
    harmonicFunSubmodule k.1 ≤ Quadrature.spherePolySubmodule n := by
  rw [spherePolySubmodule_eq_iSup_fin]
  exact le_iSup (fun m : Fin (n + 1) ↦ harmonicFunSubmodule m.1) k

private def spherePolyComponent (n : ℕ) (k : Fin (n + 1)) :
    Submodule ℝ (Quadrature.spherePolySubmodule n) :=
  (harmonicFunSubmodule k.1).comap (Quadrature.spherePolySubmodule n).subtype

private lemma spherePolyComponent_isInternal (n : ℕ) :
    DirectSum.IsInternal (spherePolyComponent n) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have hIndFin : iSupIndep fun k : Fin (n + 1) ↦ harmonicFunSubmodule k.1 :=
      iSupIndep_harmonicFunSubmodule.comp Fin.val_injective
    refine iSupIndep_of_iSupIndep_map (Quadrature.spherePolySubmodule n).subtype
      (Quadrature.spherePolySubmodule n).injective_subtype ?_
    have hmap (k : Fin (n + 1)) :
        (spherePolyComponent n k).map (Quadrature.spherePolySubmodule n).subtype =
          harmonicFunSubmodule k.1 := by
      rw [spherePolyComponent, Submodule.map_comap_subtype,
        inf_of_le_right (harmonicFunSubmodule_le_spherePolySubmodule k)]
    simpa only [hmap] using hIndFin
  · refine Submodule.map_injective_of_injective
      (Quadrature.spherePolySubmodule n).injective_subtype ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    have hmap (k : Fin (n + 1)) :
        (spherePolyComponent n k).map (Quadrature.spherePolySubmodule n).subtype =
          harmonicFunSubmodule k.1 := by
      rw [spherePolyComponent, Submodule.map_comap_subtype,
        inf_of_le_right (harmonicFunSubmodule_le_spherePolySubmodule k)]
    simp_rw [hmap]
    exact (spherePolySubmodule_eq_iSup_fin n).symm

private def spherePolyComponentEquivHarmonic (n : ℕ) (k : Fin (n + 1)) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k.1 ≃ₗ[ℝ] spherePolyComponent n k :=
  (Submodule.equivMapOfInjective (ContinuousMap.coeFnAlgHom ℝ).toLinearMap
    ContinuousMap.coe_injective (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k.1)).trans
    (Submodule.comapSubtypeEquivOfLe (harmonicFunSubmodule_le_spherePolySubmodule k)).symm

private lemma finiteDimensional_spherePolyComponent (n : ℕ) (k : Fin (n + 1)) :
    FiniteDimensional ℝ (spherePolyComponent n k) :=
  Module.Finite.equiv (spherePolyComponentEquivHarmonic n k)

private lemma finrank_spherePolyComponent (n : ℕ) (k : Fin (n + 1)) :
    Module.finrank ℝ (spherePolyComponent n k) = 2 * k.1 + 1 := by
  rw [← (spherePolyComponentEquivHarmonic n k).finrank_eq,
    finrank_sphericalHarmonicSubmodule_fin_three]

private def spherePolyEquivPi (n : ℕ) :
    (∀ k : Fin (n + 1), spherePolyComponent n k) ≃ₗ[ℝ] Quadrature.spherePolySubmodule n :=
  (DirectSum.linearEquivFunOnFintype ℝ (Fin (n + 1)) (fun k ↦ spherePolyComponent n k)).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (spherePolyComponent n))
      (spherePolyComponent_isInternal n))

/-- `Quadrature.spherePolySubmodule n` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_spherePolySubmodule (n : ℕ) :
    FiniteDimensional ℝ (Quadrature.spherePolySubmodule n) := by
  have hcomp (k : Fin (n + 1)) : FiniteDimensional ℝ (spherePolyComponent n k) :=
    finiteDimensional_spherePolyComponent n k
  exact Module.Finite.equiv (spherePolyEquivPi n)

private lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), (2 * d + 1) = (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The dimension of `Quadrature.spherePolySubmodule n` over `ℝ` is `(n + 1) ^ 2`. -/
theorem finrank_spherePolySubmodule (n : ℕ) :
    Module.finrank ℝ (Quadrature.spherePolySubmodule n) = (n + 1) ^ 2 := by
  have hcomp (k : Fin (n + 1)) : FiniteDimensional ℝ (spherePolyComponent n k) :=
    finiteDimensional_spherePolyComponent n k
  rw [← (spherePolyEquivPi n).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [finrank_spherePolyComponent]
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ 2 * d + 1) (n + 1), sum_range_two_mul_add_one]

/-- `Quadrature.spherePolySubmodule` is strictly monotone in the polynomial degree `n`. -/
theorem spherePolySubmodule_strictMono : StrictMono Quadrature.spherePolySubmodule := by
  intro n m hnm
  refine lt_of_le_of_ne (Quadrature.spherePolySubmodule_mono hnm.le) fun heq ↦ ?_
  have hfin : Module.finrank ℝ (Quadrature.spherePolySubmodule n) =
      Module.finrank ℝ (Quadrature.spherePolySubmodule m) := by rw [heq]
  rw [finrank_spherePolySubmodule, finrank_spherePolySubmodule] at hfin
  nlinarith

end Dimension

/-! ### Section 2: Triangular spherical-harmonic basis and degree function -/

section TriangularBasis

/-- Triangular degree function `j ↦ Nat.sqrt j` mapping zero-based basis index `j` to degree
`k` whenever `k ^ 2 ≤ j < (k + 1) ^ 2`. -/
@[expose] def triangularDeg (j : ℕ) : ℕ := Nat.sqrt j

/-- Definitional unfolding of `triangularDeg`. -/
theorem triangularDeg_def (j : ℕ) : triangularDeg j = Nat.sqrt j := rfl

/-- Evaluation equation for `triangularDeg`. -/
@[simp, grind =]
theorem triangularDeg_apply (j : ℕ) : triangularDeg j = Nat.sqrt j := rfl

/-- Characterization `triangularDeg j = k ↔ k ^ 2 ≤ j ∧ j < (k + 1) ^ 2`. -/
theorem triangularDeg_eq_iff (j k : ℕ) :
    triangularDeg j = k ↔ k ^ 2 ≤ j ∧ j < (k + 1) ^ 2 := by
  rw [triangularDeg_apply, eq_comm, Nat.eq_sqrt']

/-- Monotonicity of `triangularDeg`. -/
theorem triangularDeg_mono : Monotone triangularDeg := fun _ _ h ↦ Nat.sqrt_le_sqrt h

/-- For `j : Fin ((n + 1) ^ 2)`, `triangularDeg j.1 < n + 1`. -/
theorem triangularDeg_lt_succ {n : ℕ} (j : Fin ((n + 1) ^ 2)) : triangularDeg j.1 < n + 1 :=
  Nat.sqrt_lt'.mpr j.isLt

/-- For `j : Fin ((n + 1) ^ 2)`, `triangularDeg j.1 ≤ n`. -/
theorem triangularDeg_le {n : ℕ} (j : Fin ((n + 1) ^ 2)) : triangularDeg j.1 ≤ n :=
  Nat.lt_succ_iff.mp (triangularDeg_lt_succ j)

/-- The within-degree offset `j - triangularDeg j ^ 2` is strictly less than
`2 * triangularDeg j + 1`. -/
theorem sub_sq_triangularDeg_lt (j : ℕ) : j - triangularDeg j ^ 2 < 2 * triangularDeg j + 1 := by
  have hle : triangularDeg j ^ 2 ≤ j := Nat.sqrt_le' j
  have hlt : j < (triangularDeg j + 1) ^ 2 := Nat.lt_succ_sqrt' j
  have hsq : (triangularDeg j + 1) ^ 2 = triangularDeg j ^ 2 + (2 * triangularDeg j + 1) := by ring
  omega

/-- Explicit bijection between `Fin ((n + 1) ^ 2)` and the sigma index
`Σ k : Fin (n + 1), Fin (2 * k.1 + 1)` grouping basis elements by harmonic degree `k`. -/
def triangularIndexEquiv (n : ℕ) :
    Fin ((n + 1) ^ 2) ≃ Σ k : Fin (n + 1), Fin (2 * k.1 + 1) where
  toFun j :=
    ⟨⟨triangularDeg j.1, triangularDeg_lt_succ j⟩,
      ⟨j.1 - triangularDeg j.1 ^ 2, sub_sq_triangularDeg_lt j.1⟩⟩
  invFun p := ⟨p.1.1 ^ 2 + p.2.1, by
    have hk : p.1.1 + 1 ≤ n + 1 := p.1.isLt
    have hsq : (p.1.1 + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hk 2
    have hlt : p.1.1 ^ 2 + p.2.1 < (p.1.1 + 1) ^ 2 := by
      have hr := p.2.isLt
      have hexp : (p.1.1 + 1) ^ 2 = p.1.1 ^ 2 + (2 * p.1.1 + 1) := by ring
      omega
    exact lt_of_lt_of_le hlt hsq⟩
  left_inv j := by
    ext
    exact Nat.add_sub_of_le (Nat.sqrt_le' j.1)
  right_inv p := by
    have hdeg : triangularDeg (p.1.1 ^ 2 + p.2.1) = p.1.1 := by
      rw [triangularDeg_eq_iff]
      have hr := p.2.isLt
      have hexp : (p.1.1 + 1) ^ 2 = p.1.1 ^ 2 + (2 * p.1.1 + 1) := by ring
      exact ⟨Nat.le_add_right _ _, by omega⟩
    rcases p with ⟨⟨k, hk⟩, ⟨r, hr⟩⟩
    have hdeg' : triangularDeg (k ^ 2 + r) = k := hdeg
    have hsub : k ^ 2 + r - triangularDeg (k ^ 2 + r) ^ 2 = r := by
      rw [hdeg']
      exact Nat.add_sub_cancel_left (k ^ 2) r
    have heq_sigma : ∀ {k₁ k₂ : Fin (n + 1)} (hk_eq : k₁ = k₂)
        {r₁ : Fin (2 * k₁.1 + 1)} {r₂ : Fin (2 * k₂.1 + 1)},
        r₁.1 = r₂.1 → (⟨k₁, r₁⟩ : Σ k : Fin (n + 1), Fin (2 * k + 1)) = ⟨k₂, r₂⟩ := by
      rintro ⟨k₁, _⟩ ⟨k₂, _⟩ hk_eq r₁ r₂ hr_eq
      obtain rfl : k₁ = k₂ := congrArg Fin.val hk_eq
      congr 1
      exact Fin.ext hr_eq
    exact heq_sigma (Fin.ext hdeg') hsub

private def sphericalHarmonicToSphereEquivLp (d : ℕ) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d ≃ₗ[ℝ]
      MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d := by
  have hpos : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.IsOpenPosMeasure :=
    MvPolynomial.instIsOpenPosMeasureToSphereVolume
  exact (Submodule.equivMapOfInjective
    (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ).toLinearMap
    (ContinuousMap.toLp_injective _)
    (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d)).trans
    (LinearEquiv.ofEq _ _ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def (Fin 3) d).symm)

private def harmonicDegreeOrthonormalBasis (k : ℕ) :
    OrthonormalBasis (Fin (2 * k + 1)) ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) k) :=
  (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) k)).reindex
    (finCongr (by
      rw [← (sphericalHarmonicToSphereEquivLp k).finrank_eq,
        finrank_sphericalHarmonicSubmodule_fin_three]))

private def harmonicDegreeBasis (k : ℕ) :
    Module.Basis (Fin (2 * k + 1)) ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k) :=
  (harmonicDegreeOrthonormalBasis k).toBasis.map (sphericalHarmonicToSphereEquivLp k).symm

/-- Continuous spherical-harmonic function at global triangular index `j : ℕ`, of degree
`triangularDeg j`. -/
def sphericalHarmonicTriangularCMap (j : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
  (harmonicDegreeBasis (triangularDeg j)
    ⟨j - triangularDeg j ^ 2, sub_sq_triangularDeg_lt j⟩ :
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (triangularDeg j))

private lemma sphericalHarmonicTriangularCMap_def (j : ℕ) :
    sphericalHarmonicTriangularCMap j =
      ((harmonicDegreeBasis (triangularDeg j)
        ⟨j - triangularDeg j ^ 2, sub_sq_triangularDeg_lt j⟩ :
          MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (triangularDeg j)) :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) := rfl

/-- Each `sphericalHarmonicTriangularCMap j` belongs to
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (triangularDeg j)`. -/
theorem sphericalHarmonicTriangularCMap_mem (j : ℕ) :
    sphericalHarmonicTriangularCMap j ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (triangularDeg j) :=
  (harmonicDegreeBasis (triangularDeg j)
    ⟨j - triangularDeg j ^ 2, sub_sq_triangularDeg_lt j⟩).2

/-- Explicit triangular spherical-harmonic basis of `Quadrature.spherePolySubmodule n` ordered by
nondecreasing degree `k = 0, ..., n`. -/
@[expose] def sphericalHarmonicTriangularBasis (n : ℕ) (j : Fin ((n + 1) ^ 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
  fun u ↦ sphericalHarmonicTriangularCMap j.1 u

/-- Definitional unfolding of `sphericalHarmonicTriangularBasis`. -/
theorem sphericalHarmonicTriangularBasis_def (n : ℕ) (j : Fin ((n + 1) ^ 2)) :
    sphericalHarmonicTriangularBasis n j = fun u ↦ sphericalHarmonicTriangularCMap j.1 u := rfl

/-- Evaluation equation for `sphericalHarmonicTriangularBasis`. -/
@[simp, grind =]
theorem sphericalHarmonicTriangularBasis_apply (n : ℕ) (j : Fin ((n + 1) ^ 2))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicTriangularBasis n j u = sphericalHarmonicTriangularCMap j.1 u := rfl

/-- Every element of `sphericalHarmonicTriangularBasis n` arises from a spherical harmonic in
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (triangularDeg j.1)`. -/
theorem sphericalHarmonicTriangularBasis_mem_sphericalHarmonicSubmodule (n : ℕ)
    (j : Fin ((n + 1) ^ 2)) :
    sphericalHarmonicTriangularCMap j.1 ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (triangularDeg j.1) :=
  sphericalHarmonicTriangularCMap_mem j.1

private def spherePolyCollectedBasis (n : ℕ) :
    Module.Basis (Fin ((n + 1) ^ 2)) ℝ (Quadrature.spherePolySubmodule n) :=
  ((spherePolyComponent_isInternal n).collectedBasis fun k ↦
    (harmonicDegreeBasis k.1).map (spherePolyComponentEquivHarmonic n k)).reindex
    (triangularIndexEquiv n).symm

private lemma coe_spherePolyCollectedBasis (n : ℕ) (j : Fin ((n + 1) ^ 2)) :
    ((spherePolyCollectedBasis n j : Quadrature.spherePolySubmodule n) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) =
      sphericalHarmonicTriangularBasis n j := by
  simp only [spherePolyCollectedBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    DirectSum.IsInternal.collectedBasis_coe]
  ext u
  rfl

/-- `sphericalHarmonicTriangularBasis n` is `ℝ`-linearly independent. -/
theorem sphericalHarmonicTriangularBasis_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (sphericalHarmonicTriangularBasis n) := by
  have hli := (spherePolyCollectedBasis n).linearIndependent.map'
    (Quadrature.spherePolySubmodule n).subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  convert hli using 1
  ext j u
  exact (congrFun (coe_spherePolyCollectedBasis n j) u).symm

/-- `sphericalHarmonicTriangularBasis n` spans `Quadrature.spherePolySubmodule n`. -/
theorem span_sphericalHarmonicTriangularBasis (n : ℕ) :
    Submodule.span ℝ (Set.range (sphericalHarmonicTriangularBasis n)) =
      Quadrature.spherePolySubmodule n := by
  have hrange :
      Set.range (sphericalHarmonicTriangularBasis n) =
        (Quadrature.spherePolySubmodule n).subtype '' Set.range (spherePolyCollectedBasis n) := by
    ext f
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, coe_spherePolyCollectedBasis n j⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (coe_spherePolyCollectedBasis n j).symm⟩
  rw [hrange, ← Submodule.map_span, (spherePolyCollectedBasis n).span_eq, Submodule.map_top,
    Submodule.range_subtype]

private lemma inner_toLp_toSphere_eq_integral
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ f,
        ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ g⟫ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f u * g u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards
    [f.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere,
      g.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere] with u h1 h2
  simp [h1, h2, mul_comm]

/-- `sphericalHarmonicTriangularBasis n` is $L^2(S^2)$-orthonormal with respect to
`volume.toSphere`. -/
theorem integral_sphericalHarmonicTriangularBasis_mul (n : ℕ) (i j : Fin ((n + 1) ^ 2)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        sphericalHarmonicTriangularBasis n i u * sphericalHarmonicTriangularBasis n j u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      if i = j then 1 else 0 := by
  let di := triangularDeg i.1
  let dj := triangularDeg j.1
  let ri : Fin (2 * di + 1) := ⟨i.1 - di ^ 2, sub_sq_triangularDeg_lt i.1⟩
  let rj : Fin (2 * dj + 1) := ⟨j.1 - dj ^ 2, sub_sq_triangularDeg_lt j.1⟩
  have hL2 (k : ℕ) (r : Fin (2 * k + 1)) :
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ
          ((harmonicDegreeBasis k r :
              MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k) :
            C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) =
        (harmonicDegreeOrthonormalBasis k r :
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
    set z := harmonicDegreeOrthonormalBasis k r
    have hbasis : harmonicDegreeBasis k r = (sphericalHarmonicToSphereEquivLp k).symm z := by
      simp [harmonicDegreeBasis, z]
    rw [hbasis]
    exact congrArg Subtype.val (LinearEquiv.apply_symm_apply (sphericalHarmonicToSphereEquivLp k) z)
  have hint :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          sphericalHarmonicTriangularBasis n i u * sphericalHarmonicTriangularBasis n j u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        ⟪(harmonicDegreeOrthonormalBasis di ri :
            Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere),
          (harmonicDegreeOrthonormalBasis dj rj :
            Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)⟫ := by
    rw [← hL2 di ri, ← hL2 dj rj, inner_toLp_toSphere_eq_integral]
    simp only [sphericalHarmonicTriangularBasis_apply, sphericalHarmonicTriangularCMap_def]
    rfl
  rw [hint]
  by_cases hij : i = j
  · subst hij
    dsimp only [di, dj, ri, rj]
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq]
    change ‖harmonicDegreeOrthonormalBasis (triangularDeg i.1)
      ⟨i.1 - triangularDeg i.1 ^ 2, sub_sq_triangularDeg_lt i.1⟩‖ ^ 2 = 1
    rw [(harmonicDegreeOrthonormalBasis (triangularDeg i.1)).orthonormal.1
        ⟨i.1 - triangularDeg i.1 ^ 2, sub_sq_triangularDeg_lt i.1⟩,
      one_pow]
  · simp only [hij, ↓reduceIte]
    by_cases hdeg : di = dj
    · have hne : ri.1 ≠ rj.1 := by
        intro hval
        apply hij
        have hi_eq : di ^ 2 + ri.1 = i.1 := Nat.add_sub_of_le (Nat.sqrt_le' i.1)
        have hj_eq : dj ^ 2 + rj.1 = j.1 := Nat.add_sub_of_le (Nat.sqrt_le' j.1)
        have hsq : di ^ 2 = dj ^ 2 := congrArg (· ^ 2) hdeg
        exact Fin.ext (by omega)
      have hcast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (r₁ : Fin (2 * d₁ + 1)) (r₂ : Fin (2 * d₂ + 1)),
          r₁.1 ≠ r₂.1 →
          ⟪((harmonicDegreeOrthonormalBasis d₁ r₁ :
              MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d₁) :
              Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere),
            ((harmonicDegreeOrthonormalBasis d₂ r₂ :
              MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d₂) :
              Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)⟫ = 0 := by
        rintro d₁ _ rfl r₁ r₂ hne'
        change ⟪harmonicDegreeOrthonormalBasis d₁ r₁, harmonicDegreeOrthonormalBasis d₁ r₂⟫ = 0
        exact (harmonicDegreeOrthonormalBasis d₁).orthonormal.2 (fun h ↦
          hne' (congrArg Fin.val h))
      exact hcast hdeg ri rj hne
    · exact MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule hdeg _ _

/-- `sphericalHarmonicTriangularBasis n j` lies in `Quadrature.spherePolySubmodule` at degree
`triangularDeg j.1`. -/
theorem sphericalHarmonicTriangularBasis_mem_spherePolySubmodule (n : ℕ) (j : Fin ((n + 1) ^ 2)) :
    sphericalHarmonicTriangularBasis n j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1) :=
  Quadrature.sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule le_rfl
    (sphericalHarmonicTriangularCMap_mem j.1)

/-- If `0 < triangularDeg j.1`, then `sphericalHarmonicTriangularBasis n j` does not belong to
`Quadrature.spherePolySubmodule (triangularDeg j.1 - 1)`. -/
theorem sphericalHarmonicTriangularBasis_notMem_spherePolySubmodule_pred (n : ℕ)
    (j : Fin ((n + 1) ^ 2)) (hj : 0 < triangularDeg j.1) :
    sphericalHarmonicTriangularBasis n j ∉
      Quadrature.spherePolySubmodule (triangularDeg j.1 - 1) := by
  intro hmem
  have hWk : sphericalHarmonicTriangularBasis n j ∈ harmonicFunSubmodule (triangularDeg j.1) :=
    Submodule.mem_map.mpr
      ⟨sphericalHarmonicTriangularCMap j.1, sphericalHarmonicTriangularCMap_mem j.1, rfl⟩
  have hWne : sphericalHarmonicTriangularBasis n j ∈
      ⨆ (d : ℕ) (_ : d ≠ triangularDeg j.1), harmonicFunSubmodule d := by
    rw [spherePolySubmodule_eq_biSup_sphericalHarmonicSubmodule, Submodule.map_iSup] at hmem
    simp_rw [Submodule.map_iSup] at hmem
    have hle : (⨆ (d : ℕ) (_ : d ≤ triangularDeg j.1 - 1), harmonicFunSubmodule d) ≤
        ⨆ (d : ℕ) (_ : d ≠ triangularDeg j.1), harmonicFunSubmodule d := by
      refine iSup₂_le fun d hd ↦ ?_
      have hdne : d ≠ triangularDeg j.1 := by omega
      exact le_iSup_of_le d (le_iSup_of_le hdne le_rfl)
    exact hle hmem
  have hbot : sphericalHarmonicTriangularBasis n j ∈ (⊥ : Submodule ℝ _) :=
    disjoint_iff_inf_le.mp (iSupIndep_harmonicFunSubmodule (triangularDeg j.1)) ⟨hWk, hWne⟩
  rw [Submodule.mem_bot] at hbot
  exact (sphericalHarmonicTriangularBasis_linearIndependent n).ne_zero j hbot

/-- Exact degree characterization of the triangular spherical-harmonic basis. -/
theorem sphericalHarmonicTriangularBasis_degree (n : ℕ) (j : Fin ((n + 1) ^ 2)) :
    sphericalHarmonicTriangularBasis n j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1) ∧
      (0 < triangularDeg j.1 →
        sphericalHarmonicTriangularBasis n j ∉
          Quadrature.spherePolySubmodule (triangularDeg j.1 - 1)) :=
  ⟨sphericalHarmonicTriangularBasis_mem_spherePolySubmodule n j,
    sphericalHarmonicTriangularBasis_notMem_spherePolySubmodule_pred n j⟩

end TriangularBasis

/-! ### Section 3: QR orthonormalization and matrix hyperinterpolation -/

section QRAndHyperinterpolation

section MatricesAndDetermining

variable {α : Type*} {M N : ℕ}

/-- Vandermonde matrix `V i j = phi j (x i)` evaluating a basis family `phi : Fin N → (α → ℝ)` at
nodes `x : Fin M → α`. -/
@[expose] def vandermondeMatrix (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ phi j (x i)

/-- Definitional unfolding of `vandermondeMatrix`. -/
theorem vandermondeMatrix_def (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    vandermondeMatrix x phi = Matrix.of fun i j ↦ phi j (x i) := rfl

/-- Entrywise evaluation of `vandermondeMatrix`. -/
@[simp, grind =]
theorem vandermondeMatrix_apply (x : Fin M → α) (phi : Fin N → (α → ℝ))
    (i : Fin M) (j : Fin N) : vandermondeMatrix x phi i j = phi j (x i) := rfl

/-- Diagonal matrix `sqrtW = diag(√(w i))` of square roots of quadrature weights. -/
@[expose] def sqrtWeightMatrix (w : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (w i)

/-- Definitional unfolding of `sqrtWeightMatrix`. -/
theorem sqrtWeightMatrix_def (w : Fin M → ℝ) :
    sqrtWeightMatrix w = Matrix.diagonal fun i ↦ Real.sqrt (w i) := rfl

/-- Entrywise evaluation of `sqrtWeightMatrix`. -/
@[simp, grind =]
theorem sqrtWeightMatrix_apply (w : Fin M → ℝ) (i j : Fin M) :
    sqrtWeightMatrix w i j = if i = j then Real.sqrt (w i) else 0 := by
  simp [sqrtWeightMatrix_def, Matrix.diagonal_apply]

/-- A finite family `phi : Fin N → (α → ℝ)` is `P`-determining on nodes `x : Fin M → α` if
linear combinations of `phi` are uniquely determined by their values at `x`. -/
@[expose] def IsNodeDetermining (x : Fin M → α) (phi : Fin N → (α → ℝ)) : Prop :=
  Function.Injective (fun c : Fin N → ℝ ↦ fun i : Fin M ↦ ∑ j : Fin N, c j * phi j (x i))

/-- Definitional unfolding of `IsNodeDetermining`. -/
theorem isNodeDetermining_def (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    IsNodeDetermining x phi =
      Function.Injective (fun c : Fin N → ℝ ↦ fun i : Fin M ↦ ∑ j : Fin N, c j * phi j (x i)) :=
  rfl

/-- Logical equivalence unfolding `IsNodeDetermining`. -/
@[simp, grind =]
theorem isNodeDetermining_iff {x : Fin M → α} {phi : Fin N → (α → ℝ)} :
    IsNodeDetermining x phi ↔
      Function.Injective (fun c : Fin N → ℝ ↦ fun i : Fin M ↦ ∑ j : Fin N, c j * phi j (x i)) :=
  Iff.rfl

private lemma vandermondeMatrix_mulVec_eq (x : Fin M → α) (phi : Fin N → (α → ℝ))
    (c : Fin N → ℝ) :
    (vandermondeMatrix x phi) *ᵥ c = fun i : Fin M ↦ ∑ j : Fin N, c j * phi j (x i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vandermondeMatrix_apply, mul_comm]

/-- `IsNodeDetermining x phi` holds if and only if the Vandermonde matrix `vandermondeMatrix x phi`
has trivial kernel. -/
theorem isNodeDetermining_iff_ker_mulVecLin (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    IsNodeDetermining x phi ↔ LinearMap.ker (vandermondeMatrix x phi).mulVecLin = ⊥ := by
  rw [isNodeDetermining_iff, Matrix.ker_mulVecLin_eq_bot_iff]
  have heval : (fun c : Fin N → ℝ ↦ fun i : Fin M ↦ ∑ j : Fin N, c j * phi j (x i)) =
      (vandermondeMatrix x phi).mulVecLin := by
    ext c i
    exact (congrFun (vandermondeMatrix_mulVec_eq x phi c) i).symm
  rw [heval, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]

/-- Under strictly positive weights `∀ i, 0 < w i`, `IsNodeDetermining x phi` holds if and only
if `sqrtWeightMatrix w * vandermondeMatrix x phi` has trivial kernel. -/
theorem isNodeDetermining_iff_ker_sqrtWeight_mul_vandermonde {w : Fin M → ℝ}
    (hw : ∀ i, 0 < w i) (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    IsNodeDetermining x phi ↔
      LinearMap.ker (sqrtWeightMatrix w * vandermondeMatrix x phi).mulVecLin = ⊥ := by
  rw [isNodeDetermining_iff_ker_mulVecLin, Matrix.ker_mulVecLin_eq_bot_iff,
    Matrix.ker_mulVecLin_eq_bot_iff]
  constructor
  · intro h c hc
    apply h
    rw [← Matrix.mulVec_mulVec] at hc
    ext i
    have hci := congrFun hc i
    rw [sqrtWeightMatrix_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hci
    exact (mul_eq_zero.mp hci).resolve_left (Real.sqrt_pos.mpr (hw i)).ne'
  · intro h c hc
    apply h
    rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]

/-- Under strictly positive weights `∀ i, 0 < w i`, `IsNodeDetermining x phi` holds if and only
if the columns of `sqrtWeightMatrix w * vandermondeMatrix x phi` are linearly independent in
`EuclideanSpace ℝ (Fin M)`. -/
theorem isNodeDetermining_iff_linearIndependent_cols {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    IsNodeDetermining x phi ↔
      LinearIndependent ℝ
        (fun j : Fin N ↦ WithLp.toLp 2 ((sqrtWeightMatrix w * vandermondeMatrix x phi).col j)) := by
  rw [isNodeDetermining_iff_ker_sqrtWeight_mul_vandermonde hw, Matrix.ker_mulVecLin_eq_bot_iff,
    Fintype.linearIndependent_iff]
  have hsum (c : Fin N → ℝ) :
      (∑ j : Fin N, c j • WithLp.toLp 2 ((sqrtWeightMatrix w * vandermondeMatrix x phi).col j)) =
        WithLp.toLp 2 ((sqrtWeightMatrix w * vandermondeMatrix x phi) *ᵥ c) := by
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.col_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro hker c hc
    have hc0 : (sqrtWeightMatrix w * vandermondeMatrix x phi) *ᵥ c = 0 := by
      rw [hsum] at hc
      ext i
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) hc
    exact congrFun (hker c hc0)
  · intro hli c hc
    ext j
    exact hli c (by rw [hsum, hc]; rfl) j

end MatricesAndDetermining

section SphereExactDetermining

/-- A spherical quadrature rule exact of degree `2 * n` is `P_n(S^2)`-determining on
`sphericalHarmonicTriangularBasis n`. -/
theorem isNodeDetermining_of_isExactOfDegree {M n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)} (hexact : Q.IsExactOfDegree (2 * n)) :
    IsNodeDetermining Q.nodes (sphericalHarmonicTriangularBasis n) := by
  rw [isNodeDetermining_iff]
  intro c₁ c₂ hce
  have hdiff : ∀ i : Fin M,
      ∑ j : Fin ((n + 1) ^ 2), (c₁ j - c₂ j) * sphericalHarmonicTriangularBasis n j (Q.nodes i) =
        0 := by
    intro i
    have hi := congrFun hce i
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hi
  let q : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
    ∑ j : Fin ((n + 1) ^ 2), (c₁ j - c₂ j) • sphericalHarmonicTriangularCMap j.1
  have hq_mem : (q : _ → ℝ) ∈ Quadrature.spherePolySubmodule n := by
    have hq_sum : (q : _ → ℝ) =
        ∑ j : Fin ((n + 1) ^ 2),
          (c₁ j - c₂ j) • (sphericalHarmonicTriangularCMap j.1 : _ → ℝ) := by
      ext u
      simp [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    rw [hq_sum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Quadrature.sphericalHarmonicSubmodule_coe_mem_spherePolySubmodule
      (triangularDeg_le j) (sphericalHarmonicTriangularCMap_mem j.1)
  have hq_nodes (i : Fin M) : q (Q.nodes i) = 0 := by
    simpa [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      sphericalHarmonicTriangularBasis_apply] using hdiff i
  have hquad0 : Quadrature.quadInner Q.weights Q.nodes q q = 0 := by
    rw [Quadrature.quadInner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hq_nodes i]
  have hexact_n : Quadrature.IsQuadratureExactOn Q.weights Q.nodes
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (Quadrature.spherePolySubmodule n) :=
    hexact.isQuadratureExactOn_of_two_mul_le le_rfl
  have hint0 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, q u * q u
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
    rw [← hexact_n.quadInner_eq_integral hq_mem hq_mem, hquad0]
  have hpos_meas : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.IsOpenPosMeasure :=
    MvPolynomial.instIsOpenPosMeasureToSphereVolume
  have hq_ae : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere, q u * q u = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u ↦ mul_self_nonneg (q u))
      (hexact_n.integrable_mul hq_mem hq_mem)).mp hint0
  have hq_zero : q = 0 := by
    have hcont : Continuous fun u ↦ q u * q u := q.continuous.mul q.continuous
    have hae_eq : (fun u ↦ q u * q u) =
        (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
      (hcont.ae_eq_iff_eq (volume : Measure _).toSphere continuous_zero).mp hq_ae
    ext u
    exact mul_self_eq_zero.mp (congrFun hae_eq u)
  have hsum0 :
      ∑ j : Fin ((n + 1) ^ 2), (c₁ j - c₂ j) • sphericalHarmonicTriangularBasis n j = 0 := by
    ext u
    have hu := congrArg (fun f : C(_, ℝ) ↦ f u) hq_zero
    simpa [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.smul_apply] using hu
  have hcoeff := (Fintype.linearIndependent_iff.mp
    (sphericalHarmonicTriangularBasis_linearIndependent n)) (fun j ↦ c₁ j - c₂ j) hsum0
  ext j
  exact sub_eq_zero.mp (hcoeff j)

end SphereExactDetermining

section QRExistence

variable {α : Type*} {M N : ℕ}

/-- Weighted Vandermonde columns `(√W * V).col j` in `EuclideanSpace ℝ (Fin M)`. -/
@[expose] def weightedVandermondeCols (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ))
    (j : Fin N) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 ((sqrtWeightMatrix w * vandermondeMatrix x phi).col j)

/-- Orthogonal `M × N` factor `Q` obtained by applying Gram–Schmidt orthonormalization to the
columns of `sqrtWeightMatrix w * vandermondeMatrix x phi`. -/
@[expose] def qrFactorQ (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) j i

/-- Definitional unfolding of `qrFactorQ`. -/
theorem qrFactorQ_def (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    qrFactorQ w x phi = Matrix.of fun i j ↦
      InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) j i := rfl

/-- Entrywise evaluation of `qrFactorQ`. -/
@[simp, grind =]
theorem qrFactorQ_apply (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ))
    (i : Fin M) (j : Fin N) :
    qrFactorQ w x phi i j =
      InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) j i := rfl

/-- Upper-triangular `N × N` factor `R` defined by `R i j = ⟪q i, v j⟫` where `q` are the
Gram–Schmidt orthonormalized columns of `sqrtWeightMatrix w * vandermondeMatrix x phi`. -/
@[expose] def qrFactorR (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ⟪InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) i,
      weightedVandermondeCols w x phi j⟫

/-- Definitional unfolding of `qrFactorR`. -/
theorem qrFactorR_def (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    qrFactorR w x phi = Matrix.of fun i j ↦
      ⟪InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) i,
        weightedVandermondeCols w x phi j⟫ := rfl

/-- Entrywise evaluation of `qrFactorR`. -/
@[simp, grind =]
theorem qrFactorR_apply (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ))
    (i j : Fin N) :
    qrFactorR w x phi i j =
      ⟪InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) i,
        weightedVandermondeCols w x phi j⟫ := rfl

private lemma orthonormal_expansion_of_mem_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {q : ι → E} (hq : Orthonormal ℝ q)
    {u : E} (hu : u ∈ Submodule.span ℝ (Set.range q)) :
    u = ∑ k : ι, ⟪q k, u⟫ • q k := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [real_inner_self_eq_norm_sq, hq.1 i, one_pow, one_smul]
    · intro k _ hki
      rw [hq.2 hki, zero_smul]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← ihx, ← ihy]
  | smul c x _ ihx =>
    conv_lhs => rw [ihx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, smul_smul]

/-- **QR column orthogonality**: under `∀ i, 0 < w i` and `IsNodeDetermining x phi`, the factor
`Q = qrFactorQ w x phi` satisfies `Qᵀ * Q = 1`. -/
theorem qrFactorQ_transpose_mul_self {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)} (hdet : IsNodeDetermining x phi) :
    (qrFactorQ w x phi)ᵀ * qrFactorQ w x phi = 1 := by
  have hli : LinearIndependent ℝ (weightedVandermondeCols w x phi) :=
    (isNodeDetermining_iff_linearIndependent_cols hw x phi).mp hdet
  have horth : Orthonormal ℝ
      (InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi)) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hli
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      (∑ k : Fin M, (qrFactorQ w x phi)ᵀ i k * qrFactorQ w x phi k j) =
        ⟪InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) i,
          InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) j⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change qrFactorQ w x phi k i * qrFactorQ w x phi k j =
      (InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) j) k *
        (InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi) i) k
    rw [qrFactorQ_apply, qrFactorQ_apply, mul_comm]
  rw [hinner]
  by_cases hij : i = j
  · subst hij; simp [horth.1 i]
  · simp [hij, horth.2 hij]

/-- **QR factorization identity**: under `∀ i, 0 < w i` and `IsNodeDetermining x phi`,
`sqrtWeightMatrix w * vandermondeMatrix x phi = qrFactorQ w x phi * qrFactorR w x phi`. -/
theorem qrFactor_mul {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)} (hdet : IsNodeDetermining x phi) :
    sqrtWeightMatrix w * vandermondeMatrix x phi = qrFactorQ w x phi * qrFactorR w x phi := by
  have hli : LinearIndependent ℝ (weightedVandermondeCols w x phi) :=
    (isNodeDetermining_iff_linearIndependent_cols hw x phi).mp hdet
  have horth : Orthonormal ℝ
      (InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi)) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hli
  ext i j
  have hv_mem :
      weightedVandermondeCols w x phi j ∈
        Submodule.span ℝ (Set.range
          (InnerProductSpace.gramSchmidtNormed ℝ (weightedVandermondeCols w x phi))) := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hexp := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i)
    (orthonormal_expansion_of_mem_span horth hv_mem)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    at hexp
  change (sqrtWeightMatrix w * vandermondeMatrix x phi) i j =
    (qrFactorQ w x phi * qrFactorR w x phi) i j
  have hleft : (sqrtWeightMatrix w * vandermondeMatrix x phi) i j =
      weightedVandermondeCols w x phi j i := by
    simp [weightedVandermondeCols, Matrix.col_apply]
  rw [hleft, hexp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [qrFactorQ_apply, qrFactorR_apply, mul_comm]

/-- `qrFactorR w x phi` is upper triangular (`∀ i j, j < i → qrFactorR w x phi i j = 0`). -/
theorem qrFactorR_isUpperTriangular (w : Fin M → ℝ) (x : Fin M → α) (phi : Fin N → (α → ℝ)) :
    (qrFactorR w x phi).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [qrFactorR_apply, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
    InnerProductSpace.gramSchmidt_inv_triangular ℝ (weightedVandermondeCols w x phi) hij,
    mul_zero]

/-- Under `∀ i, 0 < w i` and `IsNodeDetermining x phi`, the diagonal entries of
`qrFactorR w x phi` are strictly positive. -/
theorem qrFactorR_diag_pos {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)} (hdet : IsNodeDetermining x phi) (i : Fin N) :
    0 < qrFactorR w x phi i i := by
  have hli : LinearIndependent ℝ (weightedVandermondeCols w x phi) :=
    (isNodeDetermining_iff_linearIndependent_cols hw x phi).mp hdet
  have hne : InnerProductSpace.gramSchmidt ℝ (weightedVandermondeCols w x phi) i ≠ 0 :=
    InnerProductSpace.gramSchmidt_ne_zero i hli
  have hgs := InnerProductSpace.gramSchmidt_def'' ℝ (weightedVandermondeCols w x phi) i
  have hinner :
      ⟪InnerProductSpace.gramSchmidt ℝ (weightedVandermondeCols w x phi) i,
          weightedVandermondeCols w x phi i⟫ =
        ‖InnerProductSpace.gramSchmidt ℝ (weightedVandermondeCols w x phi) i‖ ^ 2 := by
    conv_lhs => rw [hgs]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ
      (weightedVandermondeCols w x phi) (Finset.mem_Iio.mp hk).ne', mul_zero]
  have hdiag :
      qrFactorR w x phi i i =
        ‖InnerProductSpace.gramSchmidt ℝ (weightedVandermondeCols w x phi) i‖ := by
    rw [qrFactorR_apply, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      starRingEnd_apply, star_trivial, hinner, sq, ← mul_assoc,
      RCLike.ofReal_real_eq_id, id_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
  rw [hdiag]
  exact norm_pos_iff.mpr hne

/-- The determinant of `qrFactorR w x phi` is strictly positive. -/
theorem qrFactorR_det_pos {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)} (hdet : IsNodeDetermining x phi) :
    0 < (qrFactorR w x phi).det := by
  rw [Matrix.det_of_isUpperTriangular (qrFactorR_isUpperTriangular w x phi)]
  exact Finset.prod_pos fun i _ ↦ qrFactorR_diag_pos hw hdet i

/-- `qrFactorR w x phi` is a unit in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem qrFactorR_isUnit {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)} (hdet : IsNodeDetermining x phi) :
    IsUnit (qrFactorR w x phi) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((qrFactorR_det_pos hw hdet).ne').isUnit

/-- **QR existence theorem**: whenever `w` is strictly positive and `phi` is `P`-determining on
`x`, there exist `Q` with orthonormal columns (`Qᵀ * Q = 1`) and invertible upper-triangular `R`
with strictly positive diagonal entries such that `sqrtWeightMatrix w * vandermondeMatrix x phi =
Q * R`. -/
theorem exists_qr_of_isNodeDetermining {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)} (hdet : IsNodeDetermining x phi) :
    ∃ (Q : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin N) ℝ),
      sqrtWeightMatrix w * vandermondeMatrix x phi = Q * R ∧
        Qᵀ * Q = 1 ∧
        R.IsUpperTriangular ∧
        (∀ i : Fin N, 0 < R i i) ∧
        IsUnit R :=
  ⟨qrFactorQ w x phi, qrFactorR w x phi, qrFactor_mul hw hdet,
    qrFactorQ_transpose_mul_self hw hdet, qrFactorR_isUpperTriangular w x phi,
    qrFactorR_diag_pos hw hdet, qrFactorR_isUnit hw hdet⟩

end QRExistence

section BasisTransfer

variable {α : Type*} {M N : ℕ}

/-- Transformed basis `p j := ∑ k, R⁻¹ k j • phi k` corresponding to `(p_0, ..., p_{N-1}) =
(phi_0, ..., phi_{N-1}) R⁻¹`. -/
@[expose] def qrTransformedBasis (phi : Fin N → (α → ℝ)) (R : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin N) : α → ℝ :=
  ∑ k : Fin N, R⁻¹ k j • phi k

/-- Definitional unfolding of `qrTransformedBasis`. -/
theorem qrTransformedBasis_def (phi : Fin N → (α → ℝ)) (R : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin N) : qrTransformedBasis phi R j = ∑ k : Fin N, R⁻¹ k j • phi k := rfl

/-- Pointwise evaluation of `qrTransformedBasis`. -/
@[simp, grind =]
theorem qrTransformedBasis_apply (phi : Fin N → (α → ℝ)) (R : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin N) (a : α) :
    qrTransformedBasis phi R j a = ∑ k : Fin N, R⁻¹ k j * phi k a := by
  simp [qrTransformedBasis_def, Finset.sum_apply, smul_eq_mul]

/-- The Vandermonde matrix of `qrTransformedBasis phi R` satisfies `U = V * R⁻¹`. -/
theorem vandermondeMatrix_qrTransformedBasis (x : Fin M → α) (phi : Fin N → (α → ℝ))
    (R : Matrix (Fin N) (Fin N) ℝ) :
    vandermondeMatrix x (qrTransformedBasis phi R) = vandermondeMatrix x phi * R⁻¹ := by
  ext i j
  rw [vandermondeMatrix_apply, qrTransformedBasis_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vandermondeMatrix_apply, mul_comm]

/-- If `sqrtW * V = Q * R` with `IsUnit R`, then `sqrtW * U = Q` where `U = V * R⁻¹`. -/
theorem sqrtWeightMatrix_mul_vandermondeMatrix_qrTransformedBasis {w : Fin M → ℝ}
    {x : Fin M → α} {phi : Fin N → (α → ℝ)}
    {Q : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hQR : sqrtWeightMatrix w * vandermondeMatrix x phi = Q * R) (hR : IsUnit R) :
    sqrtWeightMatrix w * vandermondeMatrix x (qrTransformedBasis phi R) = Q := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [vandermondeMatrix_qrTransformedBasis, ← Matrix.mul_assoc, hQR, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]

/-- **Discrete quadrature orthonormality via QR**: if `∀ i, 0 ≤ w i`, `sqrtW * V = Q * R`,
`Qᵀ * Q = 1`, and `IsUnit R`, then `p = qrTransformedBasis phi R` is `⟨·, ·⟩_M`-orthonormal. -/
theorem isQuadOrthonormal_qrTransformedBasis {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)}
    {Q : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hQR : sqrtWeightMatrix w * vandermondeMatrix x phi = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R) :
    Quadrature.IsQuadOrthonormal w x (qrTransformedBasis phi R) := by
  rw [Quadrature.isQuadOrthonormal_iff_ite]
  have hQU : sqrtWeightMatrix w * vandermondeMatrix x (qrTransformedBasis phi R) = Q :=
    sqrtWeightMatrix_mul_vandermondeMatrix_qrTransformedBasis hQR hR
  intro i j
  have hQij := congrFun (congrFun hQ i) j
  rw [Matrix.one_apply] at hQij
  rw [Quadrature.quadInner_apply, ← hQij, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl (k : Fin N) : Q l k = Real.sqrt (w l) * qrTransformedBasis phi R k (x l) := by
    have := congrFun (congrFun hQU l) k
    rw [← this, Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · simp [sqrtWeightMatrix_apply]
    · intro r _ hrl
      simp [sqrtWeightMatrix_apply, hrl.symm]
  rw [Matrix.transpose_apply, hl i, hl j]
  calc w l * qrTransformedBasis phi R i (x l) * qrTransformedBasis phi R j (x l)
      = (Real.sqrt (w l) * Real.sqrt (w l)) * qrTransformedBasis phi R i (x l) *
          qrTransformedBasis phi R j (x l) := by rw [Real.mul_self_sqrt (hw l)]
    _ = (Real.sqrt (w l) * qrTransformedBasis phi R i (x l)) *
          (Real.sqrt (w l) * qrTransformedBasis phi R j (x l)) := by ring

/-- When `R` is invertible, `qrTransformedBasis phi R` spans the same subspace as `phi`. -/
theorem span_qrTransformedBasis_eq (phi : Fin N → (α → ℝ)) {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : IsUnit R) :
    Submodule.span ℝ (Set.range (qrTransformedBasis phi R)) = Submodule.span ℝ (Set.range phi) := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    rw [qrTransformedBasis_def]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hrepr : phi i = ∑ j : Fin N, R j i • qrTransformedBasis phi R j := by
      simp_rw [qrTransformedBasis_def, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoef (k : Fin N) : (∑ j : Fin N, R j i * R⁻¹ k j) • phi k =
          (if k = i then (1 : ℝ) else 0) • phi k := by
        have hEntry : (∑ j : Fin N, R j i * R⁻¹ k j) = (R⁻¹ * R) k i := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hEntry, hinv, Matrix.one_apply]
      simp_rw [← Finset.sum_smul, hcoef]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro k _ hki
        simp [hki]
    rw [hrepr]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Transfer to $L^2(\mu)$-orthonormality**: if `(w, x)` is quadrature-exact for `μ` on
`span (range phi)` with `∀ i, 0 ≤ w i`, then `qrTransformedBasis phi R` is `L^2`-orthonormal. -/
theorem integral_qrTransformedBasis_mul_of_isQuadratureExactOn [MeasurableSpace α] {μ : Measure α}
    {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin M → α} {phi : Fin N → (α → ℝ)}
    {Q : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hQR : sqrtWeightMatrix w * vandermondeMatrix x phi = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R)
    (hexact : Quadrature.IsQuadratureExactOn w x μ (Submodule.span ℝ (Set.range phi)))
    (i j : Fin N) :
    ∫ a, qrTransformedBasis phi R i a * qrTransformedBasis phi R j a ∂μ =
      if i = j then 1 else 0 := by
  have hi : qrTransformedBasis phi R i ∈ Submodule.span ℝ (Set.range phi) := by
    rw [← span_qrTransformedBasis_eq phi hR]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hj : qrTransformedBasis phi R j ∈ Submodule.span ℝ (Set.range phi) := by
    rw [← span_qrTransformedBasis_eq phi hR]
    exact Submodule.subset_span ⟨j, rfl⟩
  rw [← hexact.quadInner_eq_integral hi hj]
  exact (Quadrature.isQuadOrthonormal_iff_ite.mp
    (isQuadOrthonormal_qrTransformedBasis hw hQR hQ hR)) i j

/-- When `R` is invertible upper triangular, its inverse `R⁻¹` is upper triangular. -/
theorem isUpperTriangular_inv_of_isUnit {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : IsUnit R) (hRut : R.IsUpperTriangular) : R⁻¹.IsUpperTriangular := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have : Invertible R := Matrix.invertibleOfIsUnitDet R hRdet
  exact Matrix.blockTriangular_inv_of_blockTriangular hRut

/-- Every diagonal entry of the inverse of an invertible upper-triangular matrix satisfies
`R j j * R⁻¹ j j = 1` (and in particular `R⁻¹ j j ≠ 0`). -/
theorem diag_mul_inv_diag_eq_one_of_isUpperTriangular {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : IsUnit R) (hRut : R.IsUpperTriangular) (j : Fin N) : R j j * R⁻¹ j j = 1 := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hinv_ut : R⁻¹.IsUpperTriangular := isUpperTriangular_inv_of_isUnit hR hRut
  have hprod := congrFun (congrFun (Matrix.mul_nonsing_inv R hRdet) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hprod
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hprod
  · exact hprod
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [hRut hlt, zero_mul]
    · rw [hinv_ut hgt, mul_zero]

/-- Triangular span preservation: if `R` is invertible upper triangular, then
`qrTransformedBasis phi R j` lies in the span of `{phi k | k ≤ j}`. -/
theorem qrTransformedBasis_mem_span_le (phi : Fin N → (α → ℝ)) {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : IsUnit R) (hRut : R.IsUpperTriangular) (j : Fin N) :
    qrTransformedBasis phi R j ∈
      Submodule.span ℝ (Set.range fun k : {k : Fin N // k ≤ j} ↦ phi k.1) := by
  have hinv_ut : R⁻¹.IsUpperTriangular := isUpperTriangular_inv_of_isUnit hR hRut
  rw [qrTransformedBasis_def]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hkj : k ≤ j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hkj⟩, rfl⟩)
  · rw [hinv_ut (lt_of_not_ge hkj), zero_smul]
    exact Submodule.zero_mem _

/-- Filtration upper bound: if `V` is monotone, `deg` is monotone, `∀ k, phi k ∈ V (deg k)`,
and `R` is invertible upper triangular, then `qrTransformedBasis phi R j ∈ V (deg j)`. -/
theorem qrTransformedBasis_mem_filtration {V : ℕ → Submodule ℝ (α → ℝ)} (hV : Monotone V)
    {deg : Fin N → ℕ} (hdeg : Monotone deg) {phi : Fin N → (α → ℝ)}
    (hmem : ∀ k : Fin N, phi k ∈ V (deg k)) {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : IsUnit R) (hRut : R.IsUpperTriangular) (j : Fin N) :
    qrTransformedBasis phi R j ∈ V (deg j) := by
  have hspan_le :
      Submodule.span ℝ (Set.range fun k : {k : Fin N // k ≤ j} ↦ phi k.1) ≤ V (deg j) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hV (hdeg k.2) (hmem k.1)
  exact hspan_le (qrTransformedBasis_mem_span_le phi hR hRut j)

/-- Sharp lower bound for filtration degree preservation: if `phi j` does not lie in
`V (deg j - 1) ⊔ span {phi k | k < j}`, then `qrTransformedBasis phi R j ∉ V (deg j - 1)` for
every invertible upper-triangular `R`. -/
theorem qrTransformedBasis_notMem_filtration_pred {V : ℕ → Submodule ℝ (α → ℝ)}
    {deg : Fin N → ℕ} {phi : Fin N → (α → ℝ)}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : IsUnit R) (hRut : R.IsUpperTriangular) (j : Fin N)
    (hfresh : phi j ∉
      V (deg j - 1) ⊔ Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j} ↦ phi k.1)) :
    qrTransformedBasis phi R j ∉ V (deg j - 1) := by
  intro hp
  have hinv_ut : R⁻¹.IsUpperTriangular := isUpperTriangular_inv_of_isUnit hR hRut
  have hdiag : R⁻¹ j j ≠ 0 := by
    have hmul := diag_mul_inv_diag_eq_one_of_isUpperTriangular hR hRut j
    exact fun hz ↦ by simp [hz] at hmul
  have hsplit : qrTransformedBasis phi R j =
      R⁻¹ j j • phi j +
        ∑ k ∈ Finset.univ.erase j, if k < j then R⁻¹ k j • phi k else 0 := by
    rw [qrTransformedBasis_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    by_cases hlt : k < j
    · simp [hlt]
    · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
      simp [hlt, hinv_ut hgt]
  let rem : α → ℝ := ∑ k ∈ Finset.univ.erase j, if k < j then R⁻¹ k j • phi k else 0
  have hrem_mem : rem ∈ Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j} ↦ phi k.1) := by
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hlt
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hlt⟩, rfl⟩)
    · exact Submodule.zero_mem _
  have hsmul_mem : R⁻¹ j j • phi j ∈
      V (deg j - 1) ⊔ Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j} ↦ phi k.1) := by
    have heq : R⁻¹ j j • phi j = qrTransformedBasis phi R j - rem := by
      dsimp [rem]
      rw [hsplit, add_sub_cancel_right]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hrem_mem)
  have hphi_mem : phi j ∈
      V (deg j - 1) ⊔ Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j} ↦ phi k.1) := by
    simpa [inv_smul_smul₀ hdiag] using Submodule.smul_mem _ (R⁻¹ j j)⁻¹ hsmul_mem
  exact hfresh hphi_mem

/-- **QR degree preservation under independent graded summands**: when `W : ℕ → Submodule ℝ (α → ℝ)`
is `iSupIndep`, `V d = ⨆ m ≤ d, W m`, `phi` is linearly independent with `phi k ∈ W (deg k)`,
and `deg` is monotone, every invertible upper-triangular transformation `p = phi R⁻¹` preserves the
filtration degree (`p j ∈ V (deg j)` and `0 < deg j → p j ∉ V (deg j - 1)`). -/
theorem qrTransformedBasis_notMem_filtration_of_iSupIndep
    {W V : ℕ → Submodule ℝ (α → ℝ)} (hWind : iSupIndep W)
    (hVW : ∀ d : ℕ, V d = ⨆ (m : ℕ) (_ : m ≤ d), W m)
    {deg : Fin N → ℕ} (hdeg : Monotone deg)
    {phi : Fin N → (α → ℝ)} (hli : LinearIndependent ℝ phi)
    (hmemW : ∀ k : Fin N, phi k ∈ W (deg k))
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : IsUnit R) (hRut : R.IsUpperTriangular) (j : Fin N) :
    qrTransformedBasis phi R j ∈ V (deg j) ∧
      (0 < deg j → qrTransformedBasis phi R j ∉ V (deg j - 1)) := by
  have hVmono : Monotone V := fun a b hab ↦ by
    rw [hVW a, hVW b]
    exact iSup₂_le fun m hm ↦ le_iSup_of_le m (le_iSup_of_le (hm.trans hab) le_rfl)
  have hmemV (k : Fin N) : phi k ∈ V (deg k) := by
    rw [hVW (deg k)]
    exact Submodule.mem_iSup_of_mem (deg k) (Submodule.mem_iSup_of_mem le_rfl (hmemW k))
  refine ⟨qrTransformedBasis_mem_filtration hVmono hdeg hmemV hR hRut j, fun hj ↦ ?_⟩
  refine qrTransformedBasis_notMem_filtration_pred hR hRut j ?_
  intro hfresh
  rw [Submodule.mem_sup] at hfresh
  rcases hfresh with ⟨u, hu, v, hv, huv⟩
  have hsplit_span : Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j} ↦ phi k.1) ≤
      V (deg j - 1) ⊔ Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j ∧ deg k = deg j} ↦
        phi k.1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k, hkj⟩, rfl⟩
    have hdk : deg k ≤ deg j := hdeg hkj.le
    rcases lt_or_eq_of_le hdk with hlt | heq
    · exact Submodule.mem_sup_left (hVmono (Nat.le_pred_of_lt hlt) (hmemV k))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k, hkj, heq⟩, rfl⟩)
  rcases Submodule.mem_sup.mp (hsplit_span hv) with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  have hsub : phi j - v₂ ∈ W (deg j) ⊓ V (deg j - 1) := by
    refine ⟨Submodule.sub_mem _ (hmemW j) ?_, ?_⟩
    · refine (Submodule.span_le.mpr ?_) hv₂
      rintro _ ⟨⟨k, -, heq⟩, rfl⟩
      dsimp only
      rw [← heq]
      exact hmemW k
    · have heq' : phi j - v₂ = u + v₁ := by rw [← huv]; abel
      rw [heq']
      exact Submodule.add_mem _ hu hv₁
  have hle_ne : V (deg j - 1) ≤ ⨆ (m : ℕ) (_ : m ≠ deg j), W m := by
    rw [hVW (deg j - 1)]
    refine iSup₂_le fun m hm ↦ ?_
    have hmne : m ≠ deg j := by omega
    exact le_iSup_of_le m (le_iSup_of_le hmne le_rfl)
  have hdisj : Disjoint (W (deg j)) (V (deg j - 1)) := (hWind (deg j)).mono_right hle_ne
  have hbot : phi j - v₂ ∈ (⊥ : Submodule ℝ _) := disjoint_iff_inf_le.mp hdisj hsub
  rw [Submodule.mem_bot, sub_eq_zero] at hbot
  have hv₂_lt : v₂ ∈ Submodule.span ℝ (phi '' {k : Fin N | k < j}) := by
    refine (Submodule.span_le.mpr ?_) hv₂
    rintro _ ⟨⟨k, hkj, -⟩, rfl⟩
    exact Submodule.subset_span ⟨k, hkj, rfl⟩
  exact hli.notMem_span_image (by simp : j ∉ {k : Fin N | k < j}) (hbot ▸ hv₂_lt)

/-- **QR degree preservation under exact filtration spans**: if `V` is monotone, `deg` is
monotone, `phi` is linearly independent with `phi k ∈ V (deg k)`, and `V (deg j - 1)` is
spanned by `{phi k | deg k ≤ deg j - 1}`, then `qrTransformedBasis phi R` preserves the degree. -/
theorem qrTransformedBasis_notMem_filtration_of_span_le
    {V : ℕ → Submodule ℝ (α → ℝ)} (hV : Monotone V)
    {deg : Fin N → ℕ} (hdeg : Monotone deg)
    {phi : Fin N → (α → ℝ)} (hli : LinearIndependent ℝ phi)
    (hmem : ∀ k : Fin N, phi k ∈ V (deg k))
    (hspan : ∀ j : Fin N, 0 < deg j →
      V (deg j - 1) ≤ Submodule.span ℝ (Set.range fun k : {k : Fin N // deg k ≤ deg j - 1} ↦
        phi k.1))
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : IsUnit R) (hRut : R.IsUpperTriangular) (j : Fin N) :
    qrTransformedBasis phi R j ∈ V (deg j) ∧
      (0 < deg j → qrTransformedBasis phi R j ∉ V (deg j - 1)) := by
  refine ⟨qrTransformedBasis_mem_filtration hV hdeg hmem hR hRut j, fun hj ↦ ?_⟩
  refine qrTransformedBasis_notMem_filtration_pred hR hRut j ?_
  intro hfresh
  have hsub_le :
      V (deg j - 1) ⊔ Submodule.span ℝ (Set.range fun k : {k : Fin N // k < j} ↦ phi k.1) ≤
        Submodule.span ℝ (phi '' {k : Fin N | k ≠ j}) := by
    refine sup_le ((hspan j hj).trans (Submodule.span_mono ?_)) (Submodule.span_mono ?_)
    · rintro _ ⟨⟨k, hk⟩, rfl⟩
      have hne : k ≠ j := by
        intro hkj
        subst hkj
        omega
      exact ⟨k, hne, rfl⟩
    · rintro _ ⟨⟨k, hkj⟩, rfl⟩
      exact ⟨k, hkj.ne, rfl⟩
  exact hli.notMem_span_image (by simp : j ∉ {k : Fin N | k ≠ j}) (hsub_le hfresh)

/-- **Spherical polynomial QR orthonormal basis theorem**: for any `P_n(S^2)`-determining nodes
`x : Fin M → S^2` and positive weights `w : Fin M → ℝ`, the QR orthonormalization of
`sphericalHarmonicTriangularBasis n` produces a `Quadrature.IsQuadOrthonormal` basis spanning
`Quadrature.spherePolySubmodule n` and preserving `triangularDeg`. -/
theorem sphericalQRBasis_orthonormal_and_degree {M n : ℕ}
    {w : Fin M → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hdet : IsNodeDetermining x (sphericalHarmonicTriangularBasis n)) :
    let R := qrFactorR w x (sphericalHarmonicTriangularBasis n)
    let p := qrTransformedBasis (sphericalHarmonicTriangularBasis n) R
    Quadrature.IsQuadOrthonormal w x p ∧
      Submodule.span ℝ (Set.range p) = Quadrature.spherePolySubmodule n ∧
      (∀ j : Fin ((n + 1) ^ 2),
        p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1) ∧
          (0 < triangularDeg j.1 →
            p j ∉ Quadrature.spherePolySubmodule (triangularDeg j.1 - 1))) := by
  intro R p
  have hQR := qrFactor_mul hw hdet
  have hQ := qrFactorQ_transpose_mul_self hw hdet
  have hRut := qrFactorR_isUpperTriangular w x (sphericalHarmonicTriangularBasis n)
  have hRunit := qrFactorR_isUnit hw hdet
  refine ⟨isQuadOrthonormal_qrTransformedBasis (fun i ↦ (hw i).le) hQR hQ hRunit, ?_, ?_⟩
  · rw [span_qrTransformedBasis_eq (sphericalHarmonicTriangularBasis n) hRunit,
      span_sphericalHarmonicTriangularBasis]
  · intro j
    have hVW (d : ℕ) :
        Quadrature.spherePolySubmodule d = ⨆ (m : ℕ) (_ : m ≤ d), harmonicFunSubmodule m := by
      rw [spherePolySubmodule_eq_biSup_sphericalHarmonicSubmodule d, Submodule.map_iSup]
      simp_rw [Submodule.map_iSup]
      rfl
    have hmemW (k : Fin ((n + 1) ^ 2)) :
        sphericalHarmonicTriangularBasis n k ∈ harmonicFunSubmodule (triangularDeg k.1) :=
      Submodule.mem_map.mpr
        ⟨sphericalHarmonicTriangularCMap k.1, sphericalHarmonicTriangularCMap_mem k.1, rfl⟩
    exact qrTransformedBasis_notMem_filtration_of_iSupIndep iSupIndep_harmonicFunSubmodule hVW
      (fun _ _ h ↦ triangularDeg_mono h) (sphericalHarmonicTriangularBasis_linearIndependent n)
      hmemW hRunit hRut j

end BasisTransfer

section CoefficientAndKernelIdentities

variable {α : Type*} {M N : ℕ}

/-- Matrix representation `c^* = U^T W f` of discrete hyperinterpolation coefficients. -/
theorem hyperinterpCoeff_eq_vandermonde_mulVec (w : Fin M → ℝ) (x : Fin M → α)
    (p : Fin N → (α → ℝ)) (f : α → ℝ) :
    (fun j : Fin N ↦ Quadrature.hyperinterpCoeff w x p f j) =
      ((vandermondeMatrix x p)ᵀ * Matrix.diagonal w) *ᵥ (fun i : Fin M ↦ f (x i)) := by
  ext j
  rw [Quadrature.hyperinterpCoeff_apply, Quadrature.quadInner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, vandermondeMatrix_apply]
  ring

/-- Symmetric square-root weight form `c^* = (√W U)^T (√W f)` when `∀ i, 0 ≤ w i`. -/
theorem hyperinterpCoeff_eq_sqrtWeight_mulVec {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : Fin M → α) (p : Fin N → (α → ℝ)) (f : α → ℝ) :
    (fun j : Fin N ↦ Quadrature.hyperinterpCoeff w x p f j) =
      (sqrtWeightMatrix w * vandermondeMatrix x p)ᵀ *ᵥ
        (sqrtWeightMatrix w *ᵥ (fun i : Fin M ↦ f (x i))) := by
  ext j
  rw [Quadrature.hyperinterpCoeff_apply, Quadrature.quadInner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol :
      (sqrtWeightMatrix w * vandermondeMatrix x p) i j = Real.sqrt (w i) * p j (x i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [sqrtWeightMatrix_apply, vandermondeMatrix_apply]
    · intro r _ hri
      simp [sqrtWeightMatrix_apply, hri.symm]
  have hvec :
      (sqrtWeightMatrix w *ᵥ (fun l : Fin M ↦ f (x l))) i = Real.sqrt (w i) * f (x i) := by
    rw [sqrtWeightMatrix_def, Matrix.mulVec_diagonal]
  rw [Matrix.transpose_apply, hcol, hvec]
  calc w i * f (x i) * p j (x i)
      = (Real.sqrt (w i) * Real.sqrt (w i)) * f (x i) * p j (x i) := by
          rw [Real.mul_self_sqrt (hw i)]
    _ = Real.sqrt (w i) * p j (x i) * (Real.sqrt (w i) * f (x i)) := by ring

/-- **QR coefficient matrix identity**: when `∀ i, 0 ≤ w i`, `sqrtW * V = Q * R`, and `IsUnit R`,
the hyperinterpolation coefficients `c^*` of `p = qrTransformedBasis phi R` satisfy
`c^* = Q^T (√W f)`. -/
theorem hyperinterpCoeff_eq_Q_transpose_mulVec {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)}
    {Q : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hQR : sqrtWeightMatrix w * vandermondeMatrix x phi = Q * R) (hR : IsUnit R)
    (f : α → ℝ) :
    (fun j : Fin N ↦ Quadrature.hyperinterpCoeff w x (qrTransformedBasis phi R) f j) =
      Qᵀ *ᵥ (sqrtWeightMatrix w *ᵥ (fun i : Fin M ↦ f (x i))) := by
  rw [hyperinterpCoeff_eq_sqrtWeight_mulVec hw,
    sqrtWeightMatrix_mul_vandermondeMatrix_qrTransformedBasis hQR hR]

/-- Combined matrix hyperinterpolation coefficient identities
`c^* = U^T W f = (√W U)^T (√W f) = Q^T (√W f)`. -/
theorem hyperinterpCoeff_matrix_identities {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin M → α} {phi : Fin N → (α → ℝ)}
    {Q : Matrix (Fin M) (Fin N) ℝ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hQR : sqrtWeightMatrix w * vandermondeMatrix x phi = Q * R) (hR : IsUnit R)
    (f : α → ℝ) :
    let p := qrTransformedBasis phi R
    let U := vandermondeMatrix x p
    let fvec : Fin M → ℝ := fun i ↦ f (x i)
    let cStar : Fin N → ℝ := fun j ↦ Quadrature.quadInner w x f (p j)
    cStar = (Uᵀ * Matrix.diagonal w) *ᵥ fvec ∧
      cStar = (sqrtWeightMatrix w * U)ᵀ *ᵥ (sqrtWeightMatrix w *ᵥ fvec) ∧
      cStar = Qᵀ *ᵥ (sqrtWeightMatrix w *ᵥ fvec) := by
  refine ⟨hyperinterpCoeff_eq_vandermonde_mulVec w x (qrTransformedBasis phi R) f,
    hyperinterpCoeff_eq_sqrtWeight_mulVec hw x (qrTransformedBasis phi R) f,
    hyperinterpCoeff_eq_Q_transpose_mulVec hw hQR hR f⟩

/-- Reproducing kernel `K(a, b) = ∑ j, p j a * p j b` of a finite basis family `p`. -/
@[expose] def reproducingKernel (p : Fin N → (α → ℝ)) (a b : α) : ℝ :=
  ∑ j : Fin N, p j a * p j b

/-- Definitional unfolding of `reproducingKernel`. -/
theorem reproducingKernel_def (p : Fin N → (α → ℝ)) (a b : α) :
    reproducingKernel p a b = ∑ j : Fin N, p j a * p j b := rfl

/-- Evaluation equation for `reproducingKernel`. -/
@[simp, grind =]
theorem reproducingKernel_apply (p : Fin N → (α → ℝ)) (a b : α) :
    reproducingKernel p a b = ∑ j : Fin N, p j a * p j b := rfl

/-- Symmetry of `reproducingKernel`. -/
theorem reproducingKernel_symm (p : Fin N → (α → ℝ)) (a b : α) :
    reproducingKernel p a b = reproducingKernel p b a :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Kernel expansion of hyperinterpolation**:
`Quadrature.hyperinterp w x p f a = ∑ i, w i * f (x i) * (∑ j, p j (x i) * p j a)`. -/
theorem hyperinterp_eq_sum_kernel (w : Fin M → ℝ) (x : Fin M → α) (p : Fin N → (α → ℝ))
    (f : α → ℝ) (a : α) :
    Quadrature.hyperinterp w x p f a =
      ∑ i : Fin M, w i * f (x i) * (∑ j : Fin N, p j (x i) * p j a) := by
  rw [Quadrature.hyperinterp_apply]
  simp_rw [Quadrature.quadInner_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Reproducing-kernel form `Quadrature.hyperinterp w x p f a = ∑ i, w i * f (x i) * K(x i, a)`. -/
theorem hyperinterp_eq_sum_reproducingKernel (w : Fin M → ℝ) (x : Fin M → α)
    (p : Fin N → (α → ℝ)) (f : α → ℝ) (a : α) :
    Quadrature.hyperinterp w x p f a =
      ∑ i : Fin M, w i * f (x i) * reproducingKernel p (x i) a := by
  simpa only [reproducingKernel_apply] using hyperinterp_eq_sum_kernel w x p f a

end CoefficientAndKernelIdentities

end QRAndHyperinterpolation

end Papers.arxiv_2403_05733

end
