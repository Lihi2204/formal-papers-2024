module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.FredholmQuadrature
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Discrete Quadrature SVD, Semi-Discrete Design Spectrum, and Singular-Value Perturbation

This module constructs the discrete singular value decomposition
$(\tilde{\sigma}_{jm}, \tilde{z}_{jm}, \tilde{w}_{jm})$ of the midpoint quadrature matrix $A_m$
and proves Proposition `\ref{prop0mod}` and Lemma `\ref{lem00}` from Section `\ref{s5}` and
Appendix B.2 of Griebel and Jahn (2025), `arXiv:2401.16250`:

1. **Squared singular values**: `singularValue_adjoint_comp` and `singularValue_comp_adjoint`.
2. **Discrete SVD of $A_m$**: `quadSingVal`, `quadRightSingVec`, `quadLeftSingVec`,
   `orthonormal_quadRightSingVec`, `orthonormal_quadLeftSingVec`, `quadratureMatrix_mulVec_right`,
   and `quadratureMatrix_transpose_mulVec_left`.
3. **Proposition `\ref{prop0mod}` and Lemma `\ref{lem00}`**: `normSemiDiscreteAdjOp_comp_adjoint`,
   `normalizedDesignMatrix_posSemidef`, `singularValue_normSemiDiscreteAdjOp_sq_eq_eigenvalues₀`,
   `singularValue_normSemiDiscreteAdjOp_eq_sqrt_eigenvalues₀`,
   `norm_fredholmOp_comp_adjoint_sub_normSemiDiscreteAdjOp_le` (`\eqref{lem00e1b}`),
   `norm_normalizedDesignMatrix_sub_quadratureMatrix_le` (`\eqref{lem00e2}`), and
   `abs_sq_singularValue_sub_quadratureMatrix_le`.

## Main declarations

- `singularValue_adjoint_comp`, `singularValue_comp_adjoint`
- `quadSingVal`, `quadRightSingVec`, `quadLeftSingVec`, `orthonormal_quadRightSingVec`,
  `orthonormal_quadLeftSingVec`, `quadratureMatrix_mulVec_right`,
  `quadratureMatrix_transpose_mulVec_left`
- `normSemiDiscreteAdjOp_comp_adjoint`, `normalizedDesignMatrix_posSemidef`,
  `singularValue_normSemiDiscreteAdjOp_sq_eq`,
  `singularValue_normSemiDiscreteAdjOp_sq_eq_eigenvalues₀`,
  `singularValue_normSemiDiscreteAdjOp_eq_sqrt_eigenvalues₀`
- `norm_fredholmOp_comp_adjoint_sub_normSemiDiscreteAdjOp_le`,
  `norm_normalizedDesignMatrix_sub_quadratureMatrix_le`,
  `abs_sq_singularValue_sub_quadratureMatrix_le`, `abs_sq_singularValue_sub_quadSingVal_sq_le`

## Source correspondence

- `\label{prop0mod}`: `singularValue_normSemiDiscreteAdjOp_sq_eq_eigenvalues₀`,
  `singularValue_normSemiDiscreteAdjOp_eq_sqrt_eigenvalues₀`
- `\label{lem00}`, `\eqref{lem00e1b}`, `\eqref{lem00e2}`:
  `norm_fredholmOp_comp_adjoint_sub_normSemiDiscreteAdjOp_le`,
  `norm_normalizedDesignMatrix_sub_quadratureMatrix_le`,
  `abs_sq_singularValue_sub_quadratureMatrix_le`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace NNReal Matrix

/-! ### Squared Singular Values of $T^* T$ and $T T^*$ -/

section SingularValueSq

private lemma rank_cfc_max_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} (hP : 0 ≤ P) {n : ℕ} {c : ℝ}
    (hc : (P.singularValue n : ℝ) < c) :
    (cfc (fun t : ℝ ↦ max (t - c) 0) P).rank ≤ n := by
  have hcpos : 0 < c := (NNReal.coe_nonneg _).trans_lt hc
  let g : ℝ → ℝ := fun t ↦ max (t - c) 0
  let G : H →L[ℝ] H := cfc g P
  have hPsa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
  have hGsa : IsSelfAdjoint G := cfc_predicate g P
  let A : H →L[ℝ] H := cfc (fun t : ℝ ↦ g t ^ 2 * (t ^ 2 - c ^ 2)) P
  have hAnonneg : 0 ≤ A := cfc_nonneg fun t _ ↦ by
    rcases le_or_gt t c with htc | hct
    · simp [g, max_eq_right (sub_nonpos.mpr htc)]
    · exact mul_nonneg (sq_nonneg _) (by nlinarith)
  have hAeq : A = G * (P * P - algebraMap ℝ (H →L[ℝ] H) (c ^ 2)) * G := by
    have h1 : (fun t : ℝ ↦ g t ^ 2 * (t ^ 2 - c ^ 2)) = fun t ↦ g t * (t ^ 2 - c ^ 2) * g t := by
      ext t; ring
    change cfc (fun t : ℝ ↦ g t ^ 2 * (t ^ 2 - c ^ 2)) P = _
    rw [h1, cfc_mul (fun t ↦ g t * (t ^ 2 - c ^ 2)) g P, cfc_mul g (fun t ↦ t ^ 2 - c ^ 2) P,
      cfc_sub (fun t : ℝ ↦ t ^ 2) (fun _ ↦ c ^ 2) P, cfc_pow_id P 2 hPsa,
      cfc_const (c ^ 2) P hPsa, sq]
  have hcoer : ∀ z ∈ LinearMap.range (G : H →ₗ[ℝ] H), c * ‖z‖ ≤ ‖P z‖ := by
    rintro z ⟨x, rfl⟩
    change c * ‖G x‖ ≤ ‖P (G x)‖
    have h0 : 0 ≤ ⟪x, A x⟫_ℝ := (nonneg_iff_isPositive.mp hAnonneg).inner_nonneg_right x
    have hcalc : ⟪x, A x⟫_ℝ = ‖P (G x)‖ ^ 2 - c ^ 2 * ‖G x‖ ^ 2 := by
      rw [hAeq, mul_def, mul_def, comp_apply, comp_apply]
      nth_rw 1 [← hGsa.adjoint_eq]
      rw [adjoint_inner_right G, sub_apply, mul_def, comp_apply, Algebra.algebraMap_eq_smul_one,
        smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right]
      nth_rw 1 [← hPsa.adjoint_eq]
      rw [adjoint_inner_right P, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact (pow_le_pow_iff_left₀ (mul_nonneg hcpos.le (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp (by rw [mul_pow]; linarith)
  by_contra hgt
  have hcard : (n : Cardinal) < Module.rank ℝ (LinearMap.range (G : H →ₗ[ℝ] H)) := by
    change ¬ (G.rank ≤ n) at hgt; exact lt_of_not_ge hgt
  exact absurd (P.le_singularValue_of_lt_rank hcard hcoer) hc.not_ge

private lemma rank_comp_le_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B : H →L[ℝ] H) {n : ℕ} (hB : B.rank ≤ n) : (A * B).rank ≤ n := by
  rw [mul_def]
  have hcomp := (LinearMap.lift_rank_comp_le_right (B : H →ₗ[ℝ] H)
    (A : H →ₗ[ℝ] H)).trans (Cardinal.lift_le.mpr hB)
  rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hcomp

private lemma singularValue_sq_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} (hP : 0 ≤ P) (j : ℕ) :
    ((P.comp P).singularValue j : ℝ) = (P.singularValue j : ℝ) ^ 2 := by
  have hPsa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
  have hspecP : ∀ t ∈ spectrum ℝ P, 0 ≤ t := fun t ht ↦ spectrum_nonneg_of_nonneg hP ht
  have hPP : P.comp P = P * P := rfl
  have hle : ((P.comp P).singularValue j : ℝ) ≤ (P.singularValue j : ℝ) ^ 2 := by
    suffices hsqrt : √((P.comp P).singularValue j : ℝ) ≤ (P.singularValue j : ℝ) from
      (Real.sq_sqrt (NNReal.coe_nonneg _)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2)
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hc_nonneg : 0 ≤ c := (NNReal.coe_nonneg _).trans hc.le
    let h : ℝ → ℝ := fun t ↦ min t c
    let R : H →L[ℝ] H := cfc (fun t : ℝ ↦ t + h t) P * cfc (fun t : ℝ ↦ max (t - c) 0) P
    have hRrank : R.rank ≤ j := rank_comp_le_right _ _ (rank_cfc_max_sub_le hP hc)
    have hdiff : P * P - R = cfc (fun t : ℝ ↦ h t ^ 2) P := by
      have hmul : R = cfc (fun t : ℝ ↦ (t + h t) * max (t - c) 0) P :=
        (cfc_mul (fun t : ℝ ↦ t + h t) (fun t : ℝ ↦ max (t - c) 0) P).symm
      rw [← sq, ← cfc_pow_id (R := ℝ) P 2 hPsa, hmul,
        ← cfc_sub (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ (t + h t) * max (t - c) 0) P]
      refine cfc_congr fun t _ ↦ ?_
      rcases le_total t c with htc | hct
      · simp [h, min_eq_left htc, max_eq_right (sub_nonpos.mpr htc)]
      · simp only [h, min_eq_right hct, max_eq_left (sub_nonneg.mpr hct)]; ring
    have hnorm : ‖P.comp P - R‖ ≤ c ^ 2 := by
      rw [hPP, hdiff]
      refine norm_cfc_le (𝕜 := ℝ) (sq_nonneg c) fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_min (hspecP t ht) hc_nonneg) (min_le_right t c) 2
    exact (Real.sqrt_le_iff).mpr ⟨hc_nonneg,
      (NNReal.coe_le_coe.mpr ((P.comp P).singularValue_le_nnnorm_sub hRrank)).trans hnorm⟩
  have hge : (P.singularValue j : ℝ) ^ 2 ≤ ((P.comp P).singularValue j : ℝ) := by
    suffices hle_sqrt : (P.singularValue j : ℝ) ≤ √((P.comp P).singularValue j : ℝ) from
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hle_sqrt 2).trans_eq
        (Real.sq_sqrt (NNReal.coe_nonneg _))
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hcpos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
    have hc2 : ((P.comp P).singularValue j : ℝ) < c ^ 2 := by
      have hpow := pow_lt_pow_left₀ hc (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (NNReal.coe_nonneg _)] at hpow
    have hPPnonneg : 0 ≤ P * P := by
      rw [← hPP]
      exact nonneg_iff_isPositive.mpr (by
        simpa [hPsa.adjoint_eq] using isPositive_adjoint_comp_self P)
    have hGQ_eq : cfc (fun s : ℝ ↦ max (s - c ^ 2) 0) (P * P) =
        cfc (fun t : ℝ ↦ max (t ^ 2 - c ^ 2) 0) P := by
      rw [← sq, ← cfc_pow_id (R := ℝ) P 2 hPsa]
      exact (cfc_comp (fun s : ℝ ↦ max (s - c ^ 2) 0) (fun t : ℝ ↦ t ^ 2) P).symm
    have hGeq : cfc (fun t : ℝ ↦ max (t - c) 0) P =
        cfc (fun t : ℝ ↦ (t + c)⁻¹) P * cfc (fun s : ℝ ↦ max (s - c ^ 2) 0) (P * P) := by
      rw [hGQ_eq]
      have _hcont : ContinuousOn (fun t : ℝ ↦ (t + c)⁻¹) (spectrum ℝ P) :=
        (continuousOn_id.add continuousOn_const).inv₀ fun t ht ↦ by dsimp; linarith [hspecP t ht]
      rw [← cfc_mul (fun t : ℝ ↦ (t + c)⁻¹) (fun t : ℝ ↦ max (t ^ 2 - c ^ 2) 0) P]
      refine cfc_congr fun t ht ↦ ?_
      have htc_pos : 0 < t + c := by linarith [hspecP t ht]
      rcases le_total t c with htc | hct
      · have ht2 : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (hspecP t ht) htc 2
        simp [max_eq_right (sub_nonpos.mpr htc), max_eq_right (sub_nonpos.mpr ht2)]
      · have ht2 : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hcpos.le hct 2
        rw [max_eq_left (sub_nonneg.mpr hct), max_eq_left (sub_nonneg.mpr ht2),
          show t ^ 2 - c ^ 2 = (t + c) * (t - c) by ring, inv_mul_cancel_left₀ htc_pos.ne']
    have hGrank : (cfc (fun t : ℝ ↦ max (t - c) 0) P).rank ≤ j := by
      rw [hGeq]; exact rank_comp_le_right _ _ (rank_cfc_max_sub_le hPPnonneg hc2)
    have hPsub : P - cfc (fun t : ℝ ↦ max (t - c) 0) P = cfc (fun t : ℝ ↦ min t c) P := by
      nth_rw 1 [← cfc_id' ℝ P hPsa]
      rw [← cfc_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ max (t - c) 0) P]
      refine cfc_congr fun t _ ↦ ?_
      rcases le_total t c with htc | hct
      · simp [min_eq_left htc, max_eq_right (sub_nonpos.mpr htc)]
      · simp [min_eq_right hct, max_eq_left (sub_nonneg.mpr hct)]
    have hnorm : ‖P - cfc (fun t : ℝ ↦ max (t - c) 0) P‖ ≤ c := by
      rw [hPsub]
      refine norm_cfc_le (𝕜 := ℝ) hcpos.le fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hspecP t ht) hcpos.le)]; exact min_le_right t c
    exact (NNReal.coe_le_coe.mpr (P.singularValue_le_nnnorm_sub hGrank)).trans hnorm
  exact le_antisymm hle hge

/-- For any bounded linear operator `T` between real Hilbert spaces, the approximation numbers of
`T† ∘ T` are the squares of the approximation numbers of `T`. -/
theorem singularValue_adjoint_comp {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (T : H₁ →L[ℝ] H₂) (j : ℕ) :
    (T.adjoint.comp T).singularValue j = T.singularValue j ^ 2 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, ← T.singularValue_modulus j, ← T.modulus_comp_modulus]
  exact singularValue_sq_of_nonneg T.modulus_nonneg j

/-- For any bounded linear operator `T` between real Hilbert spaces, the approximation numbers of
`T ∘ T†` are the squares of the approximation numbers of `T`. -/
theorem singularValue_comp_adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (T : H₁ →L[ℝ] H₂) (j : ℕ) :
    (T.comp T.adjoint).singularValue j = T.singularValue j ^ 2 := by
  simpa only [adjoint_adjoint, singularValue_adjoint] using singularValue_adjoint_comp T.adjoint j

end SingularValueSq

/-! ### Discrete SVD of the Midpoint Quadrature Matrix -/

section DiscreteSVD

/-- The $j$-th singular value $\tilde{\sigma}_{jm}$ (0-indexed) of the midpoint quadrature matrix
`quadratureMatrix κ m`. -/
def quadSingVal (κ : ℝ → ℝ → ℝ) (m j : ℕ) : ℝ :=
  ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (quadratureMatrix κ m)).singularValue j : ℝ)

theorem quadSingVal_def (κ : ℝ → ℝ → ℝ) (m j : ℕ) :
    quadSingVal κ m j =
      ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (quadratureMatrix κ m)).singularValue j : ℝ) :=
  by rfl

theorem quadSingVal_nonneg (κ : ℝ → ℝ → ℝ) (m j : ℕ) : 0 ≤ quadSingVal κ m j := by
  rw [quadSingVal_def]; exact NNReal.coe_nonneg _

theorem quadSingVal_eq_linearMap_singularValues (κ : ℝ → ℝ → ℝ) (m j : ℕ) :
    quadSingVal κ m j = (quadratureMatrix κ m).toEuclideanLin.singularValues j := by
  rw [quadSingVal_def, singularValue_eq_linearMap_singularValues,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

private def quadRightSingBasis (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  ((quadratureMatrix κ m).toEuclideanLin.rightSingularBasis).reindex
    (finCongr finrank_euclideanSpace_fin)

private theorem quadLeftSingBasis_exists (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ
        (EuclideanSpace ℝ (Fin m)),
      ∀ (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))), (i : ℕ) = (j : ℕ) →
        (quadratureMatrix κ m).toEuclideanLin.singularValues i ≠ 0 →
          b j = (quadratureMatrix κ m).toEuclideanLin.leftSingularVector i :=
  (quadratureMatrix κ m).toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector

private def quadLeftSingBasis (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  (quadLeftSingBasis_exists κ m).choose.reindex (finCongr finrank_euclideanSpace_fin)

/-- The $j$-th right singular vector $\tilde{z}_{jm} \in \mathbb{R}^m$ of `quadratureMatrix κ m`. -/
def quadRightSingVec (κ : ℝ → ℝ → ℝ) (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  quadRightSingBasis κ m j

/-- The $j$-th left singular vector $\tilde{w}_{jm} \in \mathbb{R}^m$ of `quadratureMatrix κ m`. -/
def quadLeftSingVec (κ : ℝ → ℝ → ℝ) (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  quadLeftSingBasis κ m j

theorem orthonormal_quadRightSingVec (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    Orthonormal ℝ (quadRightSingVec κ m) :=
  (quadRightSingBasis κ m).orthonormal

theorem orthonormal_quadLeftSingVec (κ : ℝ → ℝ → ℝ) (m : ℕ) :
    Orthonormal ℝ (quadLeftSingVec κ m) :=
  (quadLeftSingBasis κ m).orthonormal

@[simp] theorem inner_quadRightSingVec (κ : ℝ → ℝ → ℝ) (m : ℕ) (i j : Fin m) :
    ⟪quadRightSingVec κ m i, quadRightSingVec κ m j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_quadRightSingVec κ m) i j

@[simp] theorem inner_quadLeftSingVec (κ : ℝ → ℝ → ℝ) (m : ℕ) (i j : Fin m) :
    ⟪quadLeftSingVec κ m i, quadLeftSingVec κ m j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_quadLeftSingVec κ m) i j

/-- Forward singular vector equation $A_m \tilde{z}_{jm} = \tilde{\sigma}_{jm} \tilde{w}_{jm}$. -/
theorem quadratureMatrix_mulVec_right (κ : ℝ → ℝ → ℝ) (m : ℕ) (j : Fin m) :
    quadratureMatrix κ m *ᵥ (quadRightSingVec κ m j).ofLp =
      quadSingVal κ m j • (quadLeftSingVec κ m j).ofLp := by
  let A := quadratureMatrix κ m
  let T := A.toEuclideanLin
  let j₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    (finCongr finrank_euclideanSpace_fin).symm j
  have hj₀ : (j₀ : ℕ) = (j : ℕ) := rfl
  have hT := T.apply_rightSingularBasis j₀
  have hquad : T (quadRightSingVec κ m j) = quadSingVal κ m j • quadLeftSingVec κ m j := by
    change T (quadRightSingBasis κ m j) = quadSingVal κ m j • quadLeftSingBasis κ m j
    rw [quadRightSingBasis, OrthonormalBasis.reindex_apply]
    change T (T.rightSingularBasis j₀) = _
    rw [hT, quadSingVal_eq_linearMap_singularValues]
    change (T.singularValues j₀ : ℝ) • T.leftSingularVector j₀ =
      T.singularValues j • quadLeftSingBasis κ m j
    rcases eq_or_ne (T.singularValues j₀) 0 with h0 | hne
    · have h0' : T.singularValues j = 0 := by rwa [← hj₀]
      simp [h0, h0']
    · have hw := (quadLeftSingBasis_exists κ m).choose_spec j₀ j₀ rfl hne
      have hleft : quadLeftSingBasis κ m j = (quadLeftSingBasis_exists κ m).choose j₀ := by
        rw [quadLeftSingBasis, OrthonormalBasis.reindex_apply]
      rw [hleft, hw, hj₀]
  have hof := congrArg WithLp.ofLp hquad
  simpa [T, A, Matrix.toLpLin_apply, WithLp.ofLp_smul] using hof

/-- Adjoint singular vector equation $A_m^T \tilde{w}_{jm} = \tilde{\sigma}_{jm} \tilde{z}_{jm}$. -/
theorem quadratureMatrix_transpose_mulVec_left (κ : ℝ → ℝ → ℝ) (m : ℕ) (j : Fin m) :
    (quadratureMatrix κ m)ᵀ *ᵥ (quadLeftSingVec κ m j).ofLp =
      quadSingVal κ m j • (quadRightSingVec κ m j).ofLp := by
  let A := quadratureMatrix κ m
  let T := A.toEuclideanLin
  let j₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    (finCongr finrank_euclideanSpace_fin).symm j
  have hj₀ : (j₀ : ℕ) = (j : ℕ) := rfl
  have hleft : quadLeftSingVec κ m j = (quadLeftSingBasis_exists κ m).choose j₀ := by
    change quadLeftSingBasis κ m j = _
    rw [quadLeftSingBasis, OrthonormalBasis.reindex_apply]
  have hright : quadRightSingVec κ m j = T.rightSingularBasis j₀ := by
    change quadRightSingBasis κ m j = _
    rw [quadRightSingBasis, OrthonormalBasis.reindex_apply]
  have hadj : LinearMap.adjoint T (quadLeftSingVec κ m j) =
      quadSingVal κ m j • quadRightSingVec κ m j := by
    rw [hleft, hright, quadSingVal_eq_linearMap_singularValues, ← hj₀]
    change LinearMap.adjoint T ((quadLeftSingBasis_exists κ m).choose j₀) =
      T.singularValues j₀ • T.rightSingularBasis j₀
    rcases eq_or_ne (T.singularValues j₀) 0 with h0 | hne
    · rw [h0, zero_smul]
      refine T.rightSingularBasis.repr.injective (PiLp.ext fun k ↦ ?_)
      rw [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.zero_apply,
        LinearMap.adjoint_inner_right, T.apply_rightSingularBasis k]
      rcases eq_or_ne (T.singularValues k) 0 with hk0 | hkne
      · simp [hk0]
      · have hkj : k ≠ j₀ := fun h ↦ hkne (h ▸ h0)
        have hwk := (quadLeftSingBasis_exists κ m).choose_spec k k rfl hkne
        change ⟪(T.singularValues k : ℝ) • T.leftSingularVector k,
          (quadLeftSingBasis_exists κ m).choose j₀⟫_ℝ = 0
        rw [← hwk, inner_smul_left, RCLike.conj_to_real,
          (quadLeftSingBasis_exists κ m).choose.orthonormal.inner_eq_zero hkj, mul_zero]
    · rw [(quadLeftSingBasis_exists κ m).choose_spec j₀ j₀ rfl hne,
        T.adjoint_leftSingularVector j₀]
      rfl
  have hTadj : LinearMap.adjoint T = (Aᵀ).toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hTadj] at hadj
  have hof := congrArg WithLp.ofLp hadj
  simpa [A, Matrix.toLpLin_apply, WithLp.ofLp_smul] using hof

end DiscreteSVD

/-! ### Proposition `\ref{prop0mod}` and Lemma `\ref{lem00}` -/

section Prop0ModAndLemma00

private lemma isFiniteMeasure_unitIcc : IsFiniteMeasure unitIccMeasure := by
  change IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)); exact ⟨by simp [Real.volume_Icc]⟩
private lemma isFiniteMeasure_unitSq : IsFiniteMeasure (unitIccMeasure.prod unitIccMeasure) :=
  @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ isFiniteMeasure_unitIcc isFiniteMeasure_unitIcc
private lemma unitSq_real_univ : (unitIccMeasure.prod unitIccMeasure).real Set.univ = 1 := by
  change ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) 1))).real Set.univ = 1
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]; simp [Real.volume_Icc]
private lemma norm_le_of_ae_bound_unitSq {f : Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure)}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ p ∂(unitIccMeasure.prod unitIccMeasure), |f p| ≤ C) :
    ‖f‖ ≤ C := by
  have : IsFiniteMeasure (unitIccMeasure.prod unitIccMeasure) := isFiniteMeasure_unitSq
  refine (Lp.norm_le_of_ae_bound hC (hf.mono fun _ hp ↦ by rwa [Real.norm_eq_abs])).trans_eq ?_
  have h1 : (measureUnivNNReal (unitIccMeasure.prod unitIccMeasure) : ℝ) = 1 := by
    rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, ← Measure.real_def, unitSq_real_univ]
  rw [h1]; norm_num
private lemma integral_unitIcc_eq_interval (f : ℝ → ℝ) :
    ∫ x, f x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, f x := by
  change ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
private lemma ae_mem_unitSq :
    ∀ᵐ p ∂(unitIccMeasure.prod unitIccMeasure), p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ p ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Icc (0 : ℝ) 1))), p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
private lemma inner_kernelColSlice_eq_integral (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (l : Fin m) (g : Lp ℝ 2 unitIccMeasure) :
    ⟪kernelColSlice κ hκ m l, g⟫_ℝ = ∫ x in (0 : ℝ)..1, κ x (midpointGrid m l) * g x := by
  rw [L2.inner_def, ← integral_unitIcc_eq_interval]
  refine integral_congr_ae ((coeFn_kernelColSlice κ hκ m l).mono fun x hx ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
private lemma inner_kernelColSlice_kernelColSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (i j : Fin m) :
    ⟪kernelColSlice κ hκ m i, kernelColSlice κ hκ m j⟫_ℝ =
      ∫ x in (0 : ℝ)..1, κ x (midpointGrid m i) * κ x (midpointGrid m j) := by
  rw [inner_kernelColSlice_eq_integral, ← integral_unitIcc_eq_interval,
    ← integral_unitIcc_eq_interval]
  exact integral_congr_ae ((coeFn_kernelColSlice κ hκ m j).mono fun x hx ↦ by dsimp only; rw [hx])

/-- $Q_m Q_m^* = S_m$ on $\mathbb{R}^m$. -/
theorem normSemiDiscreteAdjOp_comp_adjoint (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) :
    (normSemiDiscreteAdjOp κ hκ m).comp (normSemiDiscreteAdjOp κ hκ m).adjoint =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (normalizedDesignMatrix κ m) := by
  ext α i
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hsq : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  rw [comp_apply, Matrix.toEuclideanCLM_apply_apply, normSemiDiscreteAdjOp_apply,
    ← inner_kernelColSlice_eq_integral κ hκ m i, normSemiDiscreteAdjOp_adjoint_eq_sum,
    inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, inner_kernelColSlice_kernelColSlice, normalizedDesignMatrix_apply]
  field_simp [hm0.ne', Real.sqrt_ne_zero'.mpr hm0]; rw [hsq]; ring

/-- The normalized design matrix $S_m$ is positive semidefinite. -/
theorem normalizedDesignMatrix_posSemidef (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) : (normalizedDesignMatrix κ m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, normalizedDesignMatrix_apply]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  · let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    change 0 ≤ y.ofLp ⬝ᵥ ((normalizedDesignMatrix κ m) *ᵥ y.ofLp)
    rw [← Matrix.inner_toEuclideanCLM, ← normSemiDiscreteAdjOp_comp_adjoint κ hκ m,
      comp_apply, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- The squared approximation numbers of $Q_m$ equal the approximation numbers of
`Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (normalizedDesignMatrix κ m)`. -/
theorem singularValue_normSemiDiscreteAdjOp_sq_eq (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m j : ℕ) :
    ((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2 =
      ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (normalizedDesignMatrix κ m)).singularValue j :
        ℝ) := by
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦
    (T.singularValue j : ℝ)) (normSemiDiscreteAdjOp_comp_adjoint κ hκ m)
  simpa only [singularValue_comp_adjoint, NNReal.coe_pow] using h

private lemma posSemidef_singularValue_toEuclideanCLM_eq_eigenvalues₀ {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) {j : ℕ} (hj : j < m) :
    ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) S).singularValue j : ℝ) =
      hS.isHermitian.eigenvalues₀ ⟨j, (Fintype.card_fin m).symm ▸ hj⟩ := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  let e := hsymm.eigenvectorBasis hn
  let μ := hsymm.eigenvalues hn
  have hμ_nonneg : ∀ k : Fin m, 0 ≤ μ k := fun k ↦ by
    have heig := hS.eigenvalues₀_nonneg ⟨k.1, (Fintype.card_fin m).symm ▸ k.2⟩
    have hcast := LinearMap.IsSymmetric.eigenvalues_cast hsymm hn finrank_euclideanSpace
      (Fintype.card_fin m).symm k
    change 0 ≤ hsymm.eigenvalues finrank_euclideanSpace (Fin.cast (Fintype.card_fin m).symm k)
      at heig
    rwa [← hcast] at heig
  have heig_sq : ∀ k : Fin m,
      (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin) (e k) = (μ k ^ 2 : ℝ) • e k := by
    intro k
    have hk : S.toEuclideanLin (e k) = μ k • e k := hsymm.apply_eigenvectorBasis hn k
    rw [LinearMap.comp_apply, hsymm.adjoint_eq, hk, map_smul, hk, smul_smul, ← sq]
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis S.toEuclideanLin e
    (fun _ _ hab ↦ pow_le_pow_left₀ (hμ_nonneg _) (hsymm.eigenvalues_antitone hn hab) 2)
    heig_sq ⟨j, hj⟩
  rw [singularValue_eq_linearMap_singularValues, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    (sq_eq_sq₀ (S.toEuclideanLin.singularValues_nonneg j) (hμ_nonneg ⟨j, hj⟩)).mp hsq]
  exact LinearMap.IsSymmetric.eigenvalues_cast hsymm hn finrank_euclideanSpace
    (Fintype.card_fin m).symm ⟨j, hj⟩

/-- Proposition `\ref{prop0mod}` (squared form): for `j < m`, the squared $j$-th singular value of
$Q_m$ equals the $j$-th largest eigenvalue of the normalized design matrix $S_m$. -/
theorem singularValue_normSemiDiscreteAdjOp_sq_eq_eigenvalues₀ (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hj : j < m) :
    ((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2 =
      (normalizedDesignMatrix_posSemidef κ hκ m).isHermitian.eigenvalues₀
        ⟨j, (Fintype.card_fin m).symm ▸ hj⟩ := by
  rw [singularValue_normSemiDiscreteAdjOp_sq_eq]
  exact posSemidef_singularValue_toEuclideanCLM_eq_eigenvalues₀
    (normalizedDesignMatrix_posSemidef κ hκ m) hj

/-- Proposition `\ref{prop0mod}`: for `j < m`, $\sigma'_{jm} = \sqrt{\rho_{jm}}$, where
$\sigma'_{jm}$ is the $j$-th singular value of $Q_m$ and $\rho_{jm}$ is the $j$-th largest
eigenvalue of $S_m$. -/
theorem singularValue_normSemiDiscreteAdjOp_eq_sqrt_eigenvalues₀ (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hj : j < m) :
    ((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) =
      Real.sqrt ((normalizedDesignMatrix_posSemidef κ hκ m).isHermitian.eigenvalues₀
        ⟨j, (Fintype.card_fin m).symm ▸ hj⟩) := by
  rw [← Real.sqrt_sq (NNReal.coe_nonneg _),
    singularValue_normSemiDiscreteAdjOp_sq_eq_eigenvalues₀ κ hκ hj]

private lemma coeFn_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → Lp ℝ 2 unitIccMeasure) :
    ((∑ l ∈ s, c l • v l : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun x ↦ ∑ l ∈ s, c l * v l x := by
  classical
  induction s using Finset.induction with
  | empty => exact (Lp.coeFn_zero ℝ 2 unitIccMeasure).mono fun _ hx ↦ hx
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • v a) (∑ l ∈ s, c l • v l),
        Lp.coeFn_smul (c a) (v a), ih] with x hadd hsmul hsum
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_insert ha]

private lemma memLp_qmKernel (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ) :
    MemLp (fun p : ℝ × ℝ ↦ (1 / (m : ℝ)) *
      ∑ l : Fin m, κ p.1 (midpointGrid m l) * κ p.2 (midpointGrid m l))
      2 (unitIccMeasure.prod unitIccMeasure) := by
  have : IsFiniteMeasure (unitIccMeasure.prod unitIccMeasure) := isFiniteMeasure_unitSq
  let k : ℝ × ℝ → ℝ := fun p ↦ (1 / (m : ℝ)) *
    ∑ l : Fin m, κ p.1 (midpointGrid m l) * κ p.2 (midpointGrid m l)
  have hcont : ContinuousOn k (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun l _ ↦
      ((hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m l)).continuousOn.comp
        continuous_fst.continuousOn fun _ (hp : _ ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↦ hp.1).mul
      ((hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m l)).continuousOn.comp
        continuous_snd.continuousOn fun _ (hp : _ ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↦ hp.2))
  refine MemLp.of_bound ?_ (C_K ^ 2) (ae_mem_unitSq.mono fun p hp ↦ ?_)
  · change AEStronglyMeasurable k
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  · rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]; exact sq_nonneg C_K
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
    change |(1 / (m : ℝ)) * ∑ l : Fin m, κ p.1 (midpointGrid m l) * κ p.2 (midpointGrid m l)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (1 / (m : ℝ)) * ∑ l : Fin m, |κ p.1 (midpointGrid m l) * κ p.2 (midpointGrid m l)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ _l : Fin m, C_K ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (hκ.abs_le p.1 hp.1 _ (midpointGrid_mem_Icc m l))
              (hκ.abs_le p.2 hp.2 _ (midpointGrid_mem_Icc m l)) (abs_nonneg _) hκ.nonneg)
          (by positivity)
      _ = C_K ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm0]

/-- Operator-norm estimate $\|K K^* - Q_m^* Q_m\| \le \frac{C_K^2}{6 m^2}$ (`\eqref{lem00e1b}`)
for $m \ge 1$. -/
theorem norm_fredholmOp_comp_adjoint_sub_normSemiDiscreteAdjOp_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m) :
    ‖(fredholmOp κ hκ).comp (fredholmOp κ hκ).adjoint -
        (normSemiDiscreteAdjOp κ hκ m).adjoint.comp (normSemiDiscreteAdjOp κ hκ m)‖ ≤
      C_K ^ 2 / (6 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
  let k_Qm : ℝ × ℝ → ℝ := fun p ↦ (1 / (m : ℝ)) *
    ∑ l : Fin m, κ p.1 (midpointGrid m l) * κ p.2 (midpointGrid m l)
  have hk_Qm : MemLp k_Qm 2 (unitIccMeasure.prod unitIccMeasure) := memLp_qmKernel κ hκ m
  have hmem_col : ∀ l : Fin m, MemLp (fun z ↦ κ z (midpointGrid m l)) 2 unitIccMeasure :=
    fun l ↦ by
      have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
      refine MemLp.of_bound ?_ C_K ((ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact hκ.abs_le z hz _ (midpointGrid_mem_Icc m l))
      change AEStronglyMeasurable _ (volume.restrict (Set.Icc (0 : ℝ) 1))
      exact (hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m l)).continuousOn.aestronglyMeasurable
        measurableSet_Icc
  have hQm_eq : (normSemiDiscreteAdjOp κ hκ m).adjoint.comp (normSemiDiscreteAdjOp κ hκ m) =
      hilbertSchmidtIntegralCLM (hk_Qm.toLp k_Qm) := by
    refine eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hk_Qm fun h ↦ ?_
    rw [comp_apply, normSemiDiscreteAdjOp_adjoint_eq_sum]
    have hcoeff : ∀ l : Fin m, (normSemiDiscreteAdjOp κ hκ m h l / Real.sqrt (m : ℝ)) =
        (1 / (m : ℝ)) * ∫ z, κ z (midpointGrid m l) * h z ∂unitIccMeasure := fun l ↦ by
      rw [normSemiDiscreteAdjOp_apply, ← integral_unitIcc_eq_interval]
      field_simp [hm_pos.ne', Real.sqrt_ne_zero'.mpr hm_pos]; rw [hsq_m]; ring
    have hint : ∀ l : Fin m, Integrable (fun z ↦ κ z (midpointGrid m l) * h z) unitIccMeasure :=
      fun l ↦ memLp_one_iff_integrable.mp ((hmem_col l).mul (Lp.memLp h))
    filter_upwards [coeFn_finset_sum_smul Finset.univ
      (fun l ↦ normSemiDiscreteAdjOp κ hκ m h l / Real.sqrt (m : ℝ)) (kernelColSlice κ hκ m),
      Filter.eventually_all.mpr fun l ↦ coeFn_kernelColSlice κ hκ m l] with x hx hcol
    rw [hx]
    have hsum : ∑ l : Fin m,
        (normSemiDiscreteAdjOp κ hκ m h l / Real.sqrt (m : ℝ)) * kernelColSlice κ hκ m l x =
        ∑ l : Fin m, ∫ z, ((1 / (m : ℝ)) * (κ x (midpointGrid m l) * κ z (midpointGrid m l))) *
          h z ∂unitIccMeasure := Finset.sum_congr rfl fun l _ ↦ by
      have hcl : kernelColSlice κ hκ m l x = κ x (midpointGrid m l) := hcol l
      rw [hcoeff l, hcl, mul_assoc, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)
    rw [hsum, ← integral_finsetSum Finset.univ fun l _ ↦
      (((hint l).const_mul (κ x (midpointGrid m l))).const_mul (1 / (m : ℝ))).congr
        (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp only [k_Qm, Finset.mul_sum, Finset.sum_mul])
  have hK_eq : (fredholmOp κ hκ).comp (fredholmOp κ hκ).adjoint =
      hilbertSchmidtIntegralCLM
        (compKernelL2 (fredholmKernelL2 κ hκ) (adjointKernelL2 (fredholmKernelL2 κ hκ))) := by
    rw [fredholmOp_def, adjoint_hilbertSchmidtIntegralCLM, ← hilbertSchmidtIntegralCLM_compKernelL2]
  rw [hK_eq, hQm_eq, ← map_sub]
  refine (norm_hilbertSchmidtIntegralCLM_apply_le _).trans
    (norm_le_of_ae_bound_unitSq (by positivity) ?_)
  have hadj_ae : (adjointKernelL2 (fredholmKernelL2 κ hκ) : ℝ × ℝ → ℝ) =ᵐ[
      unitIccMeasure.prod unitIccMeasure] fun q ↦ κ q.2 q.1 := by
    filter_upwards [coeFn_adjointKernelL2 (fredholmKernelL2 κ hκ),
      (Measure.measurePreserving_swap (μ := unitIccMeasure)
        (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_fredholmKernelL2 κ hκ)] with q h1 h2
    have h2' : fredholmKernelL2 κ hκ q.swap = κ q.2 q.1 := h2
    simp only [h1, starRingEnd_apply, star_trivial, h2']
  have hadj_slice : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), ∀ᵐ y ∂unitIccMeasure,
      adjointKernelL2 (fredholmKernelL2 κ hκ) (y, p.2) = κ p.2 y :=
    (Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually (Measure.ae_ae_of_ae_prod <|
        (Measure.measurePreserving_swap (μ := unitIccMeasure)
          (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp hadj_ae)
  have hker_slice : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), ∀ᵐ y ∂unitIccMeasure,
      fredholmKernelL2 κ hκ (p.1, y) = κ p.1 y :=
    (Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod (coeFn_fredholmKernelL2 κ hκ))
  filter_upwards [ae_mem_unitSq, Lp.coeFn_sub (compKernelL2 (fredholmKernelL2 κ hκ)
    (adjointKernelL2 (fredholmKernelL2 κ hκ))) (hk_Qm.toLp k_Qm),
    coeFn_compKernelL2 (fredholmKernelL2 κ hκ) (adjointKernelL2 (fredholmKernelL2 κ hκ)),
    hk_Qm.coeFn_toLp, hker_slice, hadj_slice] with p hp hsub hcomp hqm hk1 hk2
  rw [hsub, Pi.sub_apply, hcomp, hqm, show ∫ y, fredholmKernelL2 κ hκ (p.1, y) *
      adjointKernelL2 (fredholmKernelL2 κ hκ) (y, p.2) ∂unitIccMeasure =
      ∫ y in (0 : ℝ)..1, κ p.1 y * κ p.2 y from by
    rw [← integral_unitIcc_eq_interval]
    exact integral_congr_ae ((hk1.and hk2).mono fun y ⟨hy1, hy2⟩ ↦ by dsimp only; rw [hy1, hy2])]
  exact (abs_integral_sub_midpoint_mul_le hm (hκ.contDiffOn_snd p.1 hp.1)
    (hκ.contDiffOn_snd p.2 hp.2) (fun y hy ↦ hκ.abs_le p.1 hp.1 y (Set.Ioo_subset_Icc_self hy))
    (fun y hy ↦ hκ.abs_deriv_snd_le p.1 hp.1 y hy)
    (fun y hy ↦ hκ.abs_iteratedDeriv_snd_le p.1 hp.1 y hy)
    (fun y hy ↦ hκ.abs_le p.2 hp.2 y (Set.Ioo_subset_Icc_self hy))
    (fun y hy ↦ hκ.abs_deriv_snd_le p.2 hp.2 y hy)
    (fun y hy ↦ hκ.abs_iteratedDeriv_snd_le p.2 hp.2 y hy)).trans_eq (by ring)

/-- Operator-norm estimate $\|S_m - A_m^T A_m\| \le \frac{C_K^2}{6 m^2}$ (`\eqref{lem00e2}`)
for $m \ge 1$. -/
theorem norm_normalizedDesignMatrix_sub_quadratureMatrix_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (normalizedDesignMatrix κ m -
        (quadratureMatrix κ m)ᵀ * quadratureMatrix κ m)‖ ≤ C_K ^ 2 / (6 * (m : ℝ) ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D := normalizedDesignMatrix κ m - (quadratureMatrix κ m)ᵀ * quadratureMatrix κ m
  have hentry : ∀ i j : Fin m, ‖D i j‖ ≤ (1 / (m : ℝ)) * (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by
    intro i j
    have hD : D i j = (1 / (m : ℝ)) * ((∫ x in (0 : ℝ)..1, κ x (midpointGrid m i) *
        κ x (midpointGrid m j)) - (1 / (m : ℝ)) * ∑ l : Fin m,
          κ (midpointGrid m l) (midpointGrid m i) * κ (midpointGrid m l) (midpointGrid m j)) := by
      simp only [D, Matrix.sub_apply, normalizedDesignMatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, quadratureMatrix_apply]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by ring)
    rw [hD, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_integral_sub_midpoint_mul_le hm
      (hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m i))
      (hκ.contDiffOn_fst _ (midpointGrid_mem_Icc m j))
      (fun x hx ↦ hκ.abs_le x (Set.Ioo_subset_Icc_self hx) _ (midpointGrid_mem_Icc m i))
      (fun x hx ↦ hκ.abs_deriv_fst_le x hx _ (midpointGrid_mem_Icc m i))
      (fun x hx ↦ hκ.abs_iteratedDeriv_fst_le x hx _ (midpointGrid_mem_Icc m i))
      (fun x hx ↦ hκ.abs_le x (Set.Ioo_subset_Icc_self hx) _ (midpointGrid_mem_Icc m j))
      (fun x hx ↦ hκ.abs_deriv_fst_le x hx _ (midpointGrid_mem_Icc m j))
      (fun x hx ↦ hκ.abs_iteratedDeriv_fst_le x hx _ (midpointGrid_mem_Icc m j))).trans_eq
      (by ring)) (by positivity)
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  refine (Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry w).trans_eq ?_
  rw [Fintype.card_fin]; field_simp [hm0]

/-- Lemma `\ref{lem00}`: squared singular-value perturbation bound
$|\sigma_j(K)^2 - \tilde{\sigma}_{jm}^2| \le \frac{C_K^2}{3 m^2}$ for $m \ge 1$. -/
theorem abs_sq_singularValue_sub_quadratureMatrix_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    |((fredholmOp κ hκ).singularValue j : ℝ) ^ 2 -
        ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (quadratureMatrix κ m)).singularValue j : ℝ) ^ 2| ≤ C_K ^ 2 / (3 * (m : ℝ) ^ 2) := by
  have h1 : |((fredholmOp κ hκ).singularValue j : ℝ) ^ 2 -
      ((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2| ≤ C_K ^ 2 / (6 * (m : ℝ) ^ 2) := by
    rw [show ((fredholmOp κ hκ).singularValue j : ℝ) ^ 2 =
        (((fredholmOp κ hκ).comp (fredholmOp κ hκ).adjoint).singularValue j : ℝ) by
      rw [singularValue_comp_adjoint, NNReal.coe_pow],
      show ((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2 =
        (((normSemiDiscreteAdjOp κ hκ m).adjoint.comp
          (normSemiDiscreteAdjOp κ hκ m)).singularValue j : ℝ) by
      rw [singularValue_adjoint_comp, NNReal.coe_pow]]
    exact (abs_singularValue_sub_singularValue_le _ _ j).trans
      (norm_fredholmOp_comp_adjoint_sub_normSemiDiscreteAdjOp_le κ hκ hm)
  have h2 : |((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2 -
      ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (quadratureMatrix κ m)).singularValue j : ℝ) ^ 2| ≤ C_K ^ 2 / (6 * (m : ℝ) ^ 2) := by
    have hAm : ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (quadratureMatrix κ m)).singularValue j : ℝ) ^ 2 =
        ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          ((quadratureMatrix κ m)ᵀ * quadratureMatrix κ m)).singularValue j : ℝ) := by
      rw [← NNReal.coe_pow, ← singularValue_adjoint_comp,
        Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← mul_def, ← map_mul]
    rw [singularValue_normSemiDiscreteAdjOp_sq_eq, hAm]
    refine (abs_singularValue_sub_singularValue_le _ _ j).trans ?_
    rw [← map_sub]; exact norm_normalizedDesignMatrix_sub_quadratureMatrix_le κ hκ hm
  calc _ ≤ |((fredholmOp κ hκ).singularValue j : ℝ) ^ 2 -
          ((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2| +
        |((normSemiDiscreteAdjOp κ hκ m).singularValue j : ℝ) ^ 2 -
          ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
            (quadratureMatrix κ m)).singularValue j : ℝ) ^ 2| := abs_sub_le _ _ _
    _ ≤ C_K ^ 2 / (6 * (m : ℝ) ^ 2) + C_K ^ 2 / (6 * (m : ℝ) ^ 2) := add_le_add h1 h2
    _ = C_K ^ 2 / (3 * (m : ℝ) ^ 2) := by ring

/-- Lemma `\ref{lem00}` restated in terms of `quadSingVal`:
$|\sigma_j(K)^2 - \tilde{\sigma}_{jm}^2| \le \frac{C_K^2}{3 m^2}$ for $m \ge 1$. -/
theorem abs_sq_singularValue_sub_quadSingVal_sq_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    |((fredholmOp κ hκ).singularValue j : ℝ) ^ 2 - quadSingVal κ m j ^ 2| ≤
      C_K ^ 2 / (3 * (m : ℝ) ^ 2) := by
  rw [quadSingVal_def]; exact abs_sq_singularValue_sub_quadratureMatrix_le κ hκ hm j

end Prop0ModAndLemma00

end Papers.arxiv_2401_16250
