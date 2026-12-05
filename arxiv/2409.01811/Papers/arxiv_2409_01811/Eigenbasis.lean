module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Valerio d'Agostino, Sebastian
   Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio
   Neff, "A constitutive condition for idealized isotropic Cauchy elasticity involving the
   logarithmic strain", arXiv:2409.01811, https://arxiv.org/abs/2409.01811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Isotropic.Defs
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDomain
public import Papers.arxiv_2409_01811.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Eigenbasis Representations and Quadratic-Form Splits for $Q_{\mathrm{hyp}}$ and $Q_{\mathrm{ela}}$

Eigenbasis representations of isotropic hyperelastic and Cauchy-elastic second Piola–Kirchhoff
stresses, orthonormal eigenframe differentiation, and the orthogonal normal/shear splitting of
the corotational stability quadratic forms $Q_{\mathrm{hyp}}$ and $Q_{\mathrm{ela}}$.

## Main declarations (in `Papers.arxiv_2409_01811`)

- **Hyperelastic eigenbasis representations (`prop1`, `cor2`, `\eqref{eq:stress_Kirchh_dec}`,
  `\eqref{eq:der stress_Kirchh_dec}`)**: `energyOfStrainEigenvalues`, `rankOneOuter`,
  `sum_rankOneOuter_eigenvectors_eq`,
  `energy_eq_energyOfStrainEigenvalues_of_isSpecialOrthogonalInvariantOn`,
  `pk2Stress_eq_spectralLift_partial`, `hasDerivAt_pk2Stress_eigenbasis`.
- **Eigenframe differentiation (`lem3` / `\eqref{eq.3}`, `\eqref{eq:eigen_diff}`, `\eqref{eq.2}`)**:
  `skew_unitary_transpose_mul_deriv`, `hasDerivAt_symm_eigen_decomp`,
  `eigenvector_deriv_decomp`.
- **Hyperelastic quadratic form split (`prop5` / `\eqref{eq.all1}`,
  $Q_{\mathrm{hyp}} = Q_{\mathrm{hyp}(1)} + Q_{\mathrm{hyp}(2)}$)**:
  `quadraticHyp1`, `quadraticHyp2`, `matrixQHyp1`, `matrixQHyp2`,
  `prop5_hyperelastic_identities`, `quadraticCauchyRate_hyperelastic_eq_split`,
  `forall_symm_quadraticCauchyRate_hyperelastic_pos_iff`,
  `hasDerivAt_pk2Stress_eigenbasis_distinct`,
  `prop5_hyperelastic_identities_of_distinct_eigenframe`.
- **Cauchy-elastic eigenbasis representation and split (`eigenbasis`, `propeqall.2` /
  `\eqref{eqall.2}`, $Q_{\mathrm{ela}} = Q_{\mathrm{ela}(1)} + Q_{\mathrm{ela}(2)}$)**:
  `cauchy_pk2Stress_eigenbasis_representation`, `quadraticEla1`, `quadraticEla2`,
  `matrixQEla1`, `matrixQEla2`, `propeqall2_cauchy_identities`,
  `quadraticCauchyRate_cauchy_eq_split`, `forall_symm_quadraticCauchyRate_cauchy_pos_iff`,
  `propeqall2_cauchy_identities_of_distinct_eigenframe`.

## Source correspondence

- `Leblond.tex`, Section `\label{sec:leblond}`, Subsection 2.2
  (lines 752–1650): Proposition `\ref{prop1}`, Corollary `\ref{cor2}`, Lemma `\ref{lem3}`,
  Corollary `\eqref{eq.2}`, Proposition `\ref{prop5}`, and the block split
  `\widehat Q_{\mathrm{hyp}} = \mathrm{diag}(\widehat Q_{\mathrm{hyp}(1)},
  \widehat Q_{\mathrm{hyp}(2)})`.
- `Leblond.tex`, Section `\label{sec:leblondcauchy}`, Subsections
  3.1–3.2 (lines 2376–2921): Proposition `\ref{eigenbasis}`, Proposition `\ref{propeqall.2}`,
  and the block split `\widehat Q_{\mathrm{ela}} = \mathrm{diag}(\widehat Q_{\mathrm{ela}(1)},
  \widehat Q_{\mathrm{ela}(2)})`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01811

open Filter Matrix
open scoped Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### Private Matrix and Calculus Helpers -/

section PrivateHelpers

private lemma unitary_mul_transpose' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma spectrum_conj_orthogonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    spectrum ℝ (U * A * Uᵀ) = spectrum ℝ A := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩) (a := A)

private lemma charpoly_conj_orthogonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (U * A * Uᵀ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_transpose_mul' hU, Matrix.one_mul]

private lemma specialOrthogonal_conj_diagonal_fin3 {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      U * diagonal d * Uᵀ = Q * diagonal d * Qᵀ := by
  have hU_sq : U.det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det (unitary_transpose_mul' hU)
    rwa [det_mul, det_transpose, det_one, ← sq] at hdet
  rcases sq_eq_one_iff.mp hU_sq with hdet1 | hdet_neg1
  · exact ⟨U, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hU, hdet1⟩, rfl⟩
  · let s : Fin 3 → ℝ := ![-1, 1, 1]
    have hs_orth : diagonal s ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [s]
    have hs_det : (diagonal s).det = -1 := by
      rw [det_diagonal]; simp [s, Fin.prod_univ_three]
    refine ⟨U * diagonal s, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Submonoid.mul_mem _ hU hs_orth, by rw [det_mul, hdet_neg1, hs_det]; norm_num⟩, ?_⟩
    have hdiag_conj : diagonal s * diagonal d * (diagonal s)ᵀ = diagonal d := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [s]
    calc U * diagonal d * Uᵀ = U * (diagonal s * diagonal d * (diagonal s)ᵀ) * Uᵀ := by
            rw [hdiag_conj]
      _ = (U * diagonal s) * diagonal d * (U * diagonal s)ᵀ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]

private lemma inv_conj_diagonal_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ) {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᵀ)⁻¹ = U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
  refine Matrix.inv_eq_left_inv ?_
  calc (U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) * (U * diagonal d * Uᵀ)
      = U * diagonal (fun i ↦ (d i)⁻¹) * (Uᵀ * U) * diagonal d * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ (d i)⁻¹) * diagonal d) * Uᵀ := by
          rw [unitary_transpose_mul' hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [hd]
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, unitary_mul_transpose' hU]

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

private lemma hasDerivAt_matrix_iff' {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun s ↦ X s i j) (X' i j) t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  change HasDerivAt (fun s (i : ι) (j : κ) ↦ X s i j) (fun i j ↦ X' i j) t ↔ _
  rw [hasDerivAt_pi]; exact forall_congr' fun _ ↦ hasDerivAt_pi

private lemma hasDerivAt_mat_unique' {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X₁' X₂' : Matrix ι κ ℝ} {t : ℝ}
    (h₁ : HasDerivAt X X₁' t) (h₂ : HasDerivAt X X₂' t) : X₁' = X₂' := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.unique h₁ h₂

private lemma hasDerivAt_mat_congr_deriv' {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X₁' X₂' : Matrix ι κ ℝ} {t : ℝ}
    (hX : HasDerivAt X X₁' t) (heq : X₁' = X₂') : HasDerivAt X X₂' t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.congr_deriv hX heq

private lemma hasDerivAt_mat_smul' {ι κ : Type*} [Finite ι] [Finite κ]
    {c : ℝ → ℝ} {c' : ℝ} {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ c s • X s) (c t • X' + c' • X t) t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.smul hc hX

private lemma hasDerivAt_mat_const' {ι κ : Type*} [Finite ι] [Finite κ]
    (t : ℝ) (C : Matrix ι κ ℝ) : HasDerivAt (fun _ : ℝ ↦ C) 0 t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact hasDerivAt_const t C

end ElementwiseNorm

private lemma hasDerivAt_matrix_transpose' {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ (X s)ᵀ) X'ᵀ t :=
  hasDerivAt_matrix_iff'.mpr fun i j ↦ hasDerivAt_matrix_iff'.mp hX j i

private lemma hasDerivAt_mat_mul' {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ]
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ} {A' : Matrix ι κ ℝ} {B' : Matrix κ μ ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff']; intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : κ, A s i k * B s k j)
      (∑ k : κ, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_iff'.mp hA i k).mul (hasDerivAt_matrix_iff'.mp hB k j)
  have hfun : (fun s ↦ (A s * B s) i j) = fun s ↦ ∑ k : κ, A s i k * B s k j := by
    funext s; simp only [Matrix.mul_apply]
  rw [hfun]; refine hsum.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

end PrivateHelpers

/-! ### 1. Hyperelastic Eigenbasis Representation (`prop1` and `cor2`) -/

section HyperelasticEigenbasis

/-- Rank-one outer product `(u ⊗ v)_{ij} = u_i v_j` on `Fin 3`
(Appendix `\label{appendixnotation}`). -/
def rankOneOuter (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec u v

theorem rankOneOuter_def (u v : Fin 3 → ℝ) : rankOneOuter u v = Matrix.vecMulVec u v := rfl
@[simp, grind =] theorem rankOneOuter_apply (u v : Fin 3 → ℝ) (i j : Fin 3) :
    rankOneOuter u v i j = u i * v j := rfl

/-- Spectral sum expansion `U * diagonal d * Uᵀ = ∑ i, d i • (U_col i ⊗ U_col i)`. -/
theorem sum_rankOneOuter_eigenvectors_eq (U : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    U * diagonal d * Uᵀ =
      ∑ i : Fin 3, d i • rankOneOuter (fun r ↦ U r i) (fun r ↦ U r i) := by
  ext r c
  simp only [Matrix.mul_apply, diagonal_apply, transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Auxiliary isotropic energy `W̆(e) = W(diag(e₁, e₂, e₃))` expressed in terms of the principal
Green–Lagrange strains `e = (e₁, e₂, e₃)` (Proposition `\ref{prop1}`). -/
noncomputable def energyOfStrainEigenvalues (W : Matrix.SymmFrobenius (Fin 3) → ℝ)
    (e : Fin 3 → ℝ) : ℝ :=
  W (Matrix.SymmFrobenius.ofIsSymm (diagonal e) (Matrix.isSymm_diagonal e))

theorem energyOfStrainEigenvalues_def (W : Matrix.SymmFrobenius (Fin 3) → ℝ) (e : Fin 3 → ℝ) :
    energyOfStrainEigenvalues W e =
      W (Matrix.SymmFrobenius.ofIsSymm (diagonal e) (Matrix.isSymm_diagonal e)) := rfl

/-- **Proposition `\ref{prop1}`**: for an `SO(3)`-invariant hyperelastic energy density `W(E)` on
`spectralDomain (Fin 3) S`, `W(E) = W̆(e)` where `e` are the eigenvalues of `E = U * diag(e) * Uᵀ`.
-/
theorem energy_eq_energyOfStrainEigenvalues_of_isSpecialOrthogonalInvariantOn
    {W : Matrix.SymmFrobenius (Fin 3) → ℝ} {S : Set ℝ}
    (hW_inv : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ Matrix.spectralDomain (Fin 3) S,
        W (Matrix.SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
          (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    {E U : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) {e : Fin 3 → ℝ} (he : ∀ i, e i ∈ S)
    (hEU : E = U * diagonal e * Uᵀ) :
    W (Matrix.SymmFrobenius.ofIsSymm E hE) = energyOfStrainEigenvalues W e := by
  obtain ⟨Q, hQ_SO, hQU⟩ := specialOrthogonal_conj_diagonal_fin3 hU e
  let D := Matrix.SymmFrobenius.ofIsSymm (diagonal e) (Matrix.isSymm_diagonal e)
  have hD_mem : D ∈ Matrix.spectralDomain (Fin 3) S := by
    rw [Matrix.mem_spectralDomain, Matrix.SymmFrobenius.toMatrix_ofIsSymm, _root_.spectrum_diagonal]
    rintro x ⟨i, rfl⟩; exact he i
  have hED : Matrix.SymmFrobenius.ofIsSymm E hE =
      Matrix.SymmFrobenius.ofIsSymm (Q * D.toMatrix * Qᵀ)
        (D.isSymm_toMatrix.conjOrthogonal Q) :=
    Matrix.SymmFrobenius.toMatrix_injective (by
      simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, D]; exact hEU.trans hQU)
  rw [hED, hW_inv Q hQ_SO D hD_mem, energyOfStrainEigenvalues_def]

/-- **Corollary `\ref{cor2}` (`\eqref{eq:stress_Kirchh_dec}`)**: for an `SO(3)`-invariant `C¹`
hyperelastic energy `W` on `spectralDomain (Fin 3) S`, the second Piola–Kirchhoff stress
`S₂ = ∇W(E)` is diagonal in the eigenbasis `U` of `E` with eigenvalues `∂W̆/∂e_i (e)`:
`S₂ = ∑ i, (∂W̆/∂e_i)(e) • (U_col i ⊗ U_col i)`. -/
theorem pk2Stress_eq_spectralLift_partial
    {W : Matrix.SymmFrobenius (Fin 3) → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hW_inv : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ Matrix.spectralDomain (Fin 3) S,
        W (Matrix.SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
          (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_diff : ∀ A ∈ Matrix.spectralDomain (Fin 3) S, DifferentiableAt ℝ W A)
    {E U : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) {e : Fin 3 → ℝ} (he : ∀ i, e i ∈ S)
    (hEU : E = U * diagonal e * Uᵀ) :
    (gradient W (Matrix.SymmFrobenius.ofIsSymm E hE)).toMatrix =
      ∑ i : Fin 3,
        fderiv ℝ (energyOfStrainEigenvalues W) e (Pi.single i 1) •
          rankOneOuter (fun r ↦ U r i) (fun r ↦ U r i) := by
  let Es := Matrix.SymmFrobenius.ofIsSymm E hE
  have hEs_mem : Es ∈ Matrix.spectralDomain (Fin 3) S := by
    rw [Matrix.mem_spectralDomain, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hEU,
      spectrum_conj_orthogonal' hU, _root_.spectrum_diagonal]
    rintro x ⟨i, rfl⟩; exact he i
  have hgrad := Matrix.gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn
    (by decide : 3 ≤ Fintype.card (Fin 3)) hS hW_inv hW_diff hEs_mem
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun d i ↦
    fderiv ℝ (energyOfStrainEigenvalues W) d (Pi.single i 1)
  have hg_eq : Matrix.IsPermEquivariantOn g S := fun σ d hd ↦ by
    ext i
    let Q : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ
    have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul,
        inv_mul_cancel, permMatrix_one]
    have hW_perm : energyOfStrainEigenvalues W =ᶠ[𝓝 (d ∘ ⇑σ)]
        fun y ↦ energyOfStrainEigenvalues W (y ∘ ⇑σ⁻¹) := by
      refine Filter.eventuallyEq_of_mem
        ((isOpen_set_pi Set.finite_univ fun _ _ ↦ hS).mem_nhds fun k _ ↦ hd (σ k))
        fun y hy ↦ ?_
      have hy_mem : ∀ k, y k ∈ S := fun k ↦ hy k (Set.mem_univ k)
      have hU_y : diagonal y = Q * diagonal (y ∘ ⇑σ⁻¹) * Qᵀ := by
        ext a b
        simp only [Q, Matrix.mul_apply, transpose_apply, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, diagonal_apply, (Equiv.injective σ).eq_iff, Function.comp_apply]
        by_cases hab : a = b <;> simp [hab]
      exact energy_eq_energyOfStrainEigenvalues_of_isSpecialOrthogonalInvariantOn
        hW_inv (Matrix.isSymm_diagonal y) hQ_orth (fun k ↦ hy_mem (σ⁻¹ k)) hU_y
    let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v ∘ ⇑σ⁻¹
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hL_single : L (Pi.single i 1) = Pi.single (σ i) 1 := by
      ext k; simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Function.comp_apply, Pi.single_apply]
      by_cases hki : k = σ i
      · subst hki; simp
      · have hne : σ⁻¹ k ≠ i := fun h ↦ hki (by rw [← h]; simp)
        simp only [hki, hne, ↓reduceIte]
    have hdiff_d : DifferentiableAt ℝ (energyOfStrainEigenvalues W) d := by
      let diagCLM : (Fin 3 → ℝ) →L[ℝ] Matrix.SymmFrobenius (Fin 3) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ Matrix.SymmFrobenius.ofIsSymm (diagonal v) (Matrix.isSymm_diagonal v)
            map_add' := fun u v ↦ Matrix.SymmFrobenius.toMatrix_injective (by
              ext a b; by_cases hab : a = b <;> simp [hab])
            map_smul' := fun r v ↦ Matrix.SymmFrobenius.toMatrix_injective (by
              ext a b; by_cases hab : a = b <;> simp [hab]) }
      have hD_mem' : diagCLM d ∈ Matrix.spectralDomain (Fin 3) S := by
        rw [Matrix.mem_spectralDomain]; change spectrum ℝ (diagonal d) ⊆ S
        rw [_root_.spectrum_diagonal]; rintro x ⟨k, rfl⟩; exact hd k
      exact (hW_diff (diagCLM d) hD_mem').comp d diagCLM.differentiableAt
    have hcomp_eq : (fun y ↦ energyOfStrainEigenvalues W (y ∘ ⇑σ⁻¹)) =
        energyOfStrainEigenvalues W ∘ ⇑L := rfl
    have hcomp : fderiv ℝ (energyOfStrainEigenvalues W ∘ ⇑L) (d ∘ ⇑σ) =
        (fderiv ℝ (energyOfStrainEigenvalues W) d).comp L := by
      have hd_eq : L (d ∘ ⇑σ) = d := by ext k; simp [L]
      have hdiff_Ld : DifferentiableAt ℝ (energyOfStrainEigenvalues W) (L (d ∘ ⇑σ)) := by
        rwa [hd_eq]
      simpa only [hd_eq] using (hdiff_Ld.hasFDerivAt.comp (d ∘ ⇑σ) L.hasFDerivAt).fderiv
    change fderiv ℝ (energyOfStrainEigenvalues W) (d ∘ ⇑σ) (Pi.single i 1) =
      fderiv ℝ (energyOfStrainEigenvalues W) d (Pi.single (σ i) 1)
    rw [hW_perm.fderiv_eq, hcomp_eq, hcomp, ContinuousLinearMap.comp_apply, hL_single]
  change (gradient W Es).toMatrix = _
  rw [hgrad]
  change Matrix.spectralLift g E = _
  rw [Matrix.spectralLift_eq_orthogonal_conj hg_eq hU hEU he, sum_rankOneOuter_eigenvectors_eq]

/-- **Equation `\eqref{eq:der stress_Kirchh_dec}`**: material time derivative of the spectral
stress representation `S₂(t) = ∑ i, g_i(e(t)) • (U^i(t) ⊗ U^i(t))`. -/
theorem hasDerivAt_pk2Stress_eigenbasis
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ : Fin 3 → ℝ}
    {g : Fin 3 → (Fin 3 → ℝ) → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hU : HasDerivAt U U'₀ t)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s ↦ g i (e s)) (∑ j : Fin 3, H i j * e'₀ j) t) :
    HasDerivAt
      (fun s ↦ ∑ i : Fin 3, g i (e s) •
        rankOneOuter (fun r ↦ U s r i) (fun r ↦ U s r i))
      (∑ i : Fin 3,
        ((∑ j : Fin 3, H i j * e'₀ j) • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U t r i) +
          g i (e t) •
            (rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i) +
              rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)))) t := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have houter : HasDerivAt (fun s ↦ rankOneOuter (fun r ↦ U s r i) (fun r ↦ U s r i))
      (rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i) +
        rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)) t := by
    rw [hasDerivAt_matrix_iff']; intro a b
    have ha : HasDerivAt (fun s ↦ U s a i) (U'₀ a i) t := hasDerivAt_matrix_iff'.mp hU a i
    have hb : HasDerivAt (fun s ↦ U s b i) (U'₀ b i) t := hasDerivAt_matrix_iff'.mp hU b i
    have hmul := ha.mul hb
    have hfun : (fun s ↦ rankOneOuter (fun r ↦ U s r i) (fun r ↦ U s r i) a b) =
        fun s ↦ U s a i * U s b i := rfl
    rw [hfun]
    refine hmul.congr_deriv ?_
    simp only [Matrix.add_apply, rankOneOuter_apply]
  exact hasDerivAt_mat_congr_deriv' (hasDerivAt_mat_smul' (hg i) houter) (add_comm _ _)

end HyperelasticEigenbasis

/-! ### 2. Orthonormal Eigenframe Differentiation (`lem3` and `\eqref{eq.2}`) -/

section EigenframeDifferentiation

/-- Skew-symmetry of `U(t)ᵀ * U'(t)` along any differentiable curve `U(t) ∈ O(ι)` (Leblond
eq. L1034–1052: `⟨U̇^k, U^j⟩ = -⟨U^k, U̇^j⟩`). -/
theorem skew_unitary_transpose_mul_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℝ → Matrix ι ι ℝ} {U'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ Matrix.unitaryGroup ι ℝ) (hU : HasDerivAt U U'₀ t) :
    ((U t)ᵀ * U'₀)ᵀ = -((U t)ᵀ * U'₀) := by
  have hprod : HasDerivAt (fun s ↦ (U s)ᵀ * U s) (U'₀ᵀ * U t + (U t)ᵀ * U'₀) t :=
    hasDerivAt_mat_mul' (hasDerivAt_matrix_transpose' hU) hU
  have hconst : (fun s ↦ (U s)ᵀ * U s) = fun _ ↦ (1 : Matrix ι ι ℝ) :=
    funext fun s ↦ unitary_transpose_mul' (hU_orth s)
  rw [hconst] at hprod
  have hzero : U'₀ᵀ * U t + (U t)ᵀ * U'₀ = 0 :=
    hasDerivAt_mat_unique' hprod (hasDerivAt_mat_const' t (1 : Matrix ι ι ℝ))
  rw [transpose_mul, transpose_transpose]
  exact eq_neg_of_add_eq_zero_left hzero

/-- **Lemma `\ref{lem3}` (`\eqref{eq.3}`, `\eqref{eq:eigen_diff}`)**: differentiating the spectral
decomposition `E(s) = U(s) * diagonal (e s) * U(s)ᵀ` yields
`Ė = ∑ i, (ė_i U^i ⊗ U^i + e_i U̇^i ⊗ U^i + e_i U^i ⊗ U̇^i)` and, in the orthonormal eigenbasis
`{U^i}`, `Ė_{jj} = ė_j` on the diagonal and `Ė_{jk} = (e_j - e_k) ⟨U̇^j, U^k⟩` off the diagonal.
-/
theorem hasDerivAt_symm_eigen_decomp
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ : Fin 3 → ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    HasDerivAt (fun s ↦ U s * diagonal (e s) * (U s)ᵀ) E'₀ t ∧
      E'₀ = ∑ i : Fin 3,
        (e'₀ i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U t r i) +
          e t i • rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i) +
          e t i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)) ∧
      (∀ j : Fin 3, ((U t)ᵀ * E'₀ * U t) j j = e'₀ j) ∧
      (∀ j k : Fin 3, j ≠ k →
        ((U t)ᵀ * E'₀ * U t) j k = (e t j - e t k) * ∑ r : Fin 3, U'₀ r j * U t r k) := by
  intro E'₀
  have hdiag : HasDerivAt (fun s ↦ diagonal (e s)) (diagonal e'₀) t := by
    rw [hasDerivAt_matrix_iff']; intro i j
    by_cases hij : i = j
    · subst hij
      have hpi : HasDerivAt (fun s ↦ e s i) (e'₀ i) t := hasDerivAt_pi.mp he i
      simpa only [diagonal_apply_eq] using hpi
    · have h0 : (fun s ↦ diagonal (e s) i j) = fun _ ↦ (0 : ℝ) :=
        funext fun s ↦ diagonal_apply_ne (e s) hij
      rw [h0, diagonal_apply_ne e'₀ hij]; exact hasDerivAt_const t (0 : ℝ)
  have hUD : HasDerivAt (fun s ↦ U s * diagonal (e s))
      (U'₀ * diagonal (e t) + U t * diagonal e'₀) t :=
    hasDerivAt_mat_mul' hU hdiag
  have hE_deriv : HasDerivAt (fun s ↦ U s * diagonal (e s) * (U s)ᵀ) E'₀ t := by
    refine hasDerivAt_mat_congr_deriv'
      (hasDerivAt_mat_mul' hUD (hasDerivAt_matrix_transpose' hU)) ?_
    simp only [E'₀, Matrix.add_mul]
  have hE_sum : E'₀ = ∑ i : Fin 3,
      (e'₀ i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U t r i) +
        e t i • rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i) +
        e t i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)) := by
    ext a b
    simp only [E'₀, Matrix.add_apply, Matrix.mul_apply, diagonal_apply, transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hskew := skew_unitary_transpose_mul_deriv hU_orth hU
  have hUTU : (U t)ᵀ * U t = 1 := unitary_transpose_mul' (hU_orth t)
  have htilde_eq : (U t)ᵀ * E'₀ * U t = ((U t)ᵀ * U'₀) * diagonal (e t) + diagonal e'₀ +
      diagonal (e t) * (U'₀ᵀ * U t) := by
    simp only [E'₀, Matrix.mul_add, Matrix.add_mul]
    calc (U t)ᵀ * (U'₀ * diagonal (e t) * (U t)ᵀ) * U t +
          (U t)ᵀ * (U t * diagonal e'₀ * (U t)ᵀ) * U t +
          (U t)ᵀ * (U t * diagonal (e t) * U'₀ᵀ) * U t
        = ((U t)ᵀ * U'₀) * diagonal (e t) * ((U t)ᵀ * U t) +
            ((U t)ᵀ * U t) * diagonal e'₀ * ((U t)ᵀ * U t) +
            ((U t)ᵀ * U t) * diagonal (e t) * (U'₀ᵀ * U t) := by
              simp only [Matrix.mul_assoc]
      _ = ((U t)ᵀ * U'₀) * diagonal (e t) + diagonal e'₀ + diagonal (e t) * (U'₀ᵀ * U t) := by
            rw [hUTU, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have h_entry : ∀ j k : Fin 3,
      ((U t)ᵀ * E'₀ * U t) j k = (if j = k then e'₀ j else 0) +
        (e t j - e t k) * ∑ r : Fin 3, U'₀ r j * U t r k := fun j k ↦ by
    have hjk := congrFun (congrFun htilde_eq j) k
    have hskew_jk := congrFun (congrFun hskew j) k
    simp only [transpose_apply, Matrix.neg_apply, Matrix.mul_apply] at hskew_jk
    rw [hjk]
    simp only [Matrix.add_apply, Matrix.mul_apply, diagonal_apply, transpose_apply]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hsum1 : ∑ r : Fin 3, U t r j * U'₀ r k = ∑ r : Fin 3, U'₀ r k * U t r j :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have hsum2 : ∑ r : Fin 3, U t r k * U'₀ r j = ∑ r : Fin 3, U'₀ r j * U t r k :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hsum2] at hskew_jk
    rw [hskew_jk, hsum1]; ring
  refine ⟨hE_deriv, hE_sum, fun j ↦ by simp [h_entry], fun j k hjk ↦ ?_⟩
  simp only [h_entry j k, hjk, ↓reduceIte, zero_add]

/-- **Corollary (`\eqref{eq.2}`)**: orthogonal decomposition of the eigenvector derivative `U̇^j` in
the eigenbasis `{U^k}`: `Ė_{jk} = 0` whenever `e_j = e_k` (`j ≠ k`), and when `e_j` is a simple
eigenvalue (`∀ k ≠ j, e_j ≠ e_k`), `U̇^j = ∑_{k ≠ j} (Ė_{jk} / (e_j - e_k)) U^k`. -/
theorem eigenvector_deriv_decomp
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ : Fin 3 → ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    (∀ j k : Fin 3, j ≠ k → e t j = e t k → ((U t)ᵀ * E'₀ * U t) j k = 0) ∧
      (∀ j : Fin 3, (∀ k : Fin 3, k ≠ j → e t j ≠ e t k) →
        (fun r ↦ U'₀ r j) =
          ∑ k ∈ Finset.univ.erase j,
            (((U t)ᵀ * E'₀ * U t) j k / (e t j - e t k)) • (fun r ↦ U t r k)) := by
  intro E'₀
  obtain ⟨_, _, _, hoff⟩ := hasDerivAt_symm_eigen_decomp hU_orth hU he
  refine ⟨fun j k hjk hejk ↦ by rw [hoff j k hjk, hejk, sub_self, zero_mul], fun j hsimple ↦ ?_⟩
  have hskew := skew_unitary_transpose_mul_deriv hU_orth hU
  have hdiag0 : ∑ r : Fin 3, U'₀ r j * U t r j = 0 := by
    have hjj := congrFun (congrFun hskew j) j
    simp only [transpose_apply, Matrix.neg_apply, Matrix.mul_apply] at hjj
    have hsum_eq : ∑ r : Fin 3, U t r j * U'₀ r j = ∑ r : Fin 3, U'₀ r j * U t r j :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    linarith
  have hUUT : U t * (U t)ᵀ = 1 := unitary_mul_transpose' (hU_orth t)
  ext r
  have hLHS : U'₀ r j = ∑ k : Fin 3, U t r k * ∑ s : Fin 3, U'₀ s j * U t s k := by
    have hrecon : U'₀ r j = ((U t * (U t)ᵀ) * U'₀) r j := by rw [hUUT, Matrix.one_mul]
    rw [hrecon, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (U t r k * ·) ?_
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hLHS, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag0, mul_zero, zero_add]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  rw [hoff j k hkj.symm, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hsimple k hkj)), mul_comm]

end EigenframeDifferentiation

/-! ### 3. Hyperelastic Quadratic Form Split -/

section HyperelasticQuadraticSplit

/-- Normal (diagonal) part $Q_{\mathrm{hyp}(1)}(\dot E_{11}, \dot E_{22}, \dot E_{33})$ of the
hyperelastic corotational quadratic form (`Leblond.tex` L1441 / L2044). -/
noncomputable def quadraticHyp1 (dW : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq : Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (H i i + (1 / lamSq i) * dW i) * (v i) ^ 2) +
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      (H i j - (1 / 2 : ℝ) * ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i)) * v i * v j

/-- Shear (off-diagonal) part $Q_{\mathrm{hyp}(2)}(\dot E_{12}, \dot E_{23}, \dot E_{31})$ of the
hyperelastic corotational quadratic form, parameterized by off-diagonal derivative coefficients
`dd i j` (`Leblond.tex` L1495 / L2102). -/
noncomputable def quadraticHyp2 (dW : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    (dd i j + (1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * (w i j) ^ 2

/-- Symmetric `3 × 3` matrix $\widehat Q_{\mathrm{hyp}(1)}$ representing `quadraticHyp1`
(`Leblond.tex` L1547–1619). -/
noncomputable def matrixQHyp1 (dW : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then H i i + (1 / lamSq i) * dW i
    else H i j - (1 / 2 : ℝ) * ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i)

/-- Diagonal `3 × 3` matrix $\widehat Q_{\mathrm{hyp}(2)}$ representing `quadraticHyp2` on the
shear vector `(E'₂₃, E'₁₃, E'₁₂)` (`Leblond.tex` L1622–1649, including the symmetry factor `2`
from summing over ordered off-diagonal pairs `i ≠ j`). -/
noncomputable def matrixQHyp2 (dW : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
    2 * (dd i j + (1 / lamSq i) * dW j + (1 / lamSq j) * dW i)
  diagonal ![c 1 2, c 0 2, c 0 1]

theorem isSymm_matrixQHyp1 {dW : Fin 3 → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    (lamSq : Fin 3 → ℝ) : (matrixQHyp1 dW H lamSq).IsSymm := by
  ext i j; simp only [matrixQHyp1, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, hH.apply j i]; ring

theorem quadraticHyp1_eq_dotProduct_matrixQHyp1 (dW : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq v : Fin 3 → ℝ) :
    quadraticHyp1 dW H lamSq v = v ⬝ᵥ (matrixQHyp1 dW H lamSq *ᵥ v) := by
  simp only [quadraticHyp1, dotProduct, mulVec, matrixQHyp1, Matrix.of_apply, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.isValue,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
  ring

theorem quadraticHyp2_eq_dotProduct_matrixQHyp2 (dW : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (hdd : ∀ i j, dd j i = dd i j) (lamSq : Fin 3 → ℝ)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ i j, w j i = w i j) :
    quadraticHyp2 dW dd lamSq w =
      ![w 1 2, w 0 2, w 0 1] ⬝ᵥ (matrixQHyp2 dW dd lamSq *ᵥ ![w 1 2, w 0 2, w 0 1]) := by
  have h10 : w 1 0 = w 0 1 := hw 0 1
  have h20 : w 2 0 = w 0 2 := hw 0 2
  have h21 : w 2 1 = w 1 2 := hw 1 2
  have hd01 : dd 1 0 = dd 0 1 := hdd 0 1
  have hd02 : dd 2 0 = dd 0 2 := hdd 0 2
  have hd12 : dd 2 1 = dd 1 2 := hdd 1 2
  simp only [quadraticHyp2, matrixQHyp2, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.isValue,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h10, h20, h21, hd01, hd02, hd12]
  ring

/-- **Proposition `\ref{prop5}` (`\eqref{eq.all1}`)**: eigenbasis expansion of the three terms
`⟪S₂', E'⟫_ℝ`, `⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ`, and `tr(C⁻¹ * E' * S₂ * E')` in isotropic
hyperelasticity, parameterized by positive squared stretches `0 < λ_i²` and off-diagonal
rate coefficients `dd i j`. -/
theorem prop5_hyperelastic_identities
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lamSq dW : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then ∑ k : Fin 3, H i k * E'tilde k k
      else dd i j * E'tilde i j
    let C := U * diagonal lamSq * Uᵀ
    let S₂ := U * diagonal dW * Uᵀ
    let E' := U * E'tilde * Uᵀ
    let S₂' := U * S₂'tilde * Uᵀ
    ⟪S₂', E'⟫_ℝ =
      (∑ i : Fin 3, ∑ j : Fin 3, H i j * E'tilde j j * E'tilde i i) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, dd i j * (E'tilde i j) ^ 2) ∧
    ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ =
      (∑ i : Fin 3, (1 / lamSq i) * dW i * (E'tilde i i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * E'tilde i i * E'tilde j j ∧
    (C⁻¹ * E' * S₂ * E').trace =
      (∑ i : Fin 3, (1 / lamSq i) * (E'tilde i i) ^ 2 * dW i) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * (E'tilde i j) ^ 2 := by
  intro S₂'tilde C S₂ E' S₂'
  have hUTU : Uᵀ * U = 1 := unitary_transpose_mul' hU
  have hCinv : C⁻¹ = U * diagonal (fun i ↦ (lamSq i)⁻¹) * Uᵀ :=
    inv_conj_diagonal_unitary hU fun i ↦ (hlam i).ne'
  have hinner_conj : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      ⟪U * A * Uᵀ, U * B * Uᵀ⟫_ℝ = ⟪A, B⟫_ℝ := fun A B ↦ by
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial]
    have htr : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, (∑ i, ∑ j, Y i j * X i j) = (X * Yᵀ).trace := by
      intro X Y
      simp only [trace, diag, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
      ring
    rw [htr, htr]
    have hTB : (U * B * Uᵀ)ᵀ = U * Bᵀ * Uᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have hprod : (U * A * Uᵀ) * (U * B * Uᵀ)ᵀ = U * (A * Bᵀ) * Uᵀ := by
      rw [hTB]
      calc (U * A * Uᵀ) * (U * Bᵀ * Uᵀ) = U * A * (Uᵀ * U) * Bᵀ * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (A * Bᵀ) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, trace_mul_cycle, hUTU, Matrix.one_mul]
  have htr_conj : (C⁻¹ * E' * S₂ * E').trace =
      (diagonal (fun i ↦ (lamSq i)⁻¹) * E'tilde * diagonal dW * E'tilde).trace := by
    have hprod : C⁻¹ * E' * S₂ * E' =
        U * (diagonal (fun i ↦ (lamSq i)⁻¹) * E'tilde * diagonal dW * E'tilde) * Uᵀ := by
      simp only [hCinv, E', S₂]
      calc (U * diagonal (fun i ↦ (lamSq i)⁻¹) * Uᵀ) * (U * E'tilde * Uᵀ) *
            (U * diagonal dW * Uᵀ) * (U * E'tilde * Uᵀ)
          = U * diagonal (fun i ↦ (lamSq i)⁻¹) * (Uᵀ * U) * E'tilde * (Uᵀ * U) *
              diagonal dW * (Uᵀ * U) * E'tilde * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ (lamSq i)⁻¹) * E'tilde * diagonal dW * E'tilde) * Uᵀ := by
              rw [hUTU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hprod, trace_mul_cycle, hUTU, Matrix.one_mul]
  have h1 : ⟪S₂', E'⟫_ℝ =
      (∑ i : Fin 3, ∑ j : Fin 3, H i j * E'tilde j j * E'tilde i i) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, dd i j * (E'tilde i j) ^ 2) := by
    rw [hinner_conj]
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial, S₂'tilde,
      Matrix.of_apply, Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Fin.isValue, (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
    ring
  have h2 : ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ =
      (∑ i : Fin 3, (1 / lamSq i) * dW i * (E'tilde i i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * E'tilde i i * E'tilde j j := by
    rw [hCinv, hinner_conj, hinner_conj]
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial, diagonal_apply,
      Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.isValue,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
    ring
  have h3 : (C⁻¹ * E' * S₂ * E').trace =
      (∑ i : Fin 3, (1 / lamSq i) * (E'tilde i i) ^ 2 * dW i) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * (E'tilde i j) ^ 2 := by
    rw [htr_conj]
    have h01 : E'tilde 1 0 = E'tilde 0 1 := hE'.apply 0 1
    have h02 : E'tilde 2 0 = E'tilde 0 2 := hE'.apply 0 2
    have h12 : E'tilde 2 1 = E'tilde 1 2 := hE'.apply 1 2
    simp only [trace, diag, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_three,
      Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.isValue,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
      h01, h02, h12]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Decomposition $Q_{\mathrm{hyp}}(\dot E) = Q_{\mathrm{hyp}(1)}(\dot E_{11}, \dot E_{22},
\dot E_{33}) + Q_{\mathrm{hyp}(2)}(\dot E_{12}, \dot E_{23}, \dot E_{31})$** (`Leblond.tex`
L1425–1496). -/
theorem quadraticCauchyRate_hyperelastic_eq_split
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lamSq dW : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then ∑ k : Fin 3, H i k * E'tilde k k
      else dd i j * E'tilde i j
    quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal dW * Uᵀ)
        (U * S₂'tilde * Uᵀ) (U * E'tilde * Uᵀ) =
      quadraticHyp1 dW H lamSq (fun i ↦ E'tilde i i) +
        quadraticHyp2 dW dd lamSq E'tilde := by
  intro S₂'tilde
  obtain ⟨h1, h2, h3⟩ := prop5_hyperelastic_identities hU hlam H dd E'tilde hE'
  rw [quadraticCauchyRate_def, h1, h2, h3]
  simp only [quadraticHyp1, quadraticHyp2, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  ring

/-- **Block positive-definiteness criterion for $Q_{\mathrm{hyp}}$**: $Q_{\mathrm{hyp}}(\dot E) > 0$
for all symmetric $\dot E \neq 0$ if and only if both $\widehat Q_{\mathrm{hyp}(1)}$ and
$\widehat Q_{\mathrm{hyp}(2)}$ are positive definite (`Leblond.tex` L1423–1650). -/
theorem forall_symm_quadraticCauchyRate_hyperelastic_pos_iff
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lamSq dW : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    {dd : Fin 3 → Fin 3 → ℝ} (hdd : ∀ i j, dd j i = dd i j) :
    (∀ E' : Matrix (Fin 3) (Fin 3) ℝ, E'.IsSymm → E' ≠ 0 →
      let E'tilde := Uᵀ * E' * U
      let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
        if i = j then ∑ k : Fin 3, H i k * E'tilde k k
        else dd i j * E'tilde i j
      0 < quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal dW * Uᵀ)
            (U * S₂'tilde * Uᵀ) E') ↔
      (matrixQHyp1 dW H lamSq).PosDef ∧ (matrixQHyp2 dW dd lamSq).PosDef := by
  have hUTU : Uᵀ * U = 1 := unitary_transpose_mul' hU
  have hUUT : U * Uᵀ = 1 := unitary_mul_transpose' hU
  have hQ1_symm : (matrixQHyp1 dW H lamSq).IsSymm := isSymm_matrixQHyp1 hH lamSq
  have hQ2_symm : (matrixQHyp2 dW dd lamSq).IsSymm := Matrix.isSymm_diagonal _
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  simp only [star_trivial, isHermitian_iff_isSymm.mpr hQ1_symm,
    isHermitian_iff_isSymm.mpr hQ2_symm, true_and]
  refine ⟨fun hall ↦ ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨hQ1, hQ2⟩ E' hE' hE'_ne ↦ ?_⟩
  · let E' := U * diagonal v * Uᵀ
    have hE'_symm : E'.IsSymm := (Matrix.isSymm_diagonal v).conjOrthogonal U
    have hE'_ne : E' ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      have hdiag0 : diagonal v = 0 := by
        calc diagonal v = (Uᵀ * U) * diagonal v * (Uᵀ * U) := by
              rw [hUTU, Matrix.one_mul, Matrix.mul_one]
          _ = Uᵀ * E' * U := by simp only [E', Matrix.mul_assoc]
          _ = 0 := by rw [h0]; simp
      simpa using congrFun (congrFun hdiag0 i) i)
    have hpos := hall E' hE'_symm hE'_ne
    have htilde : Uᵀ * E' * U = diagonal v := by
      calc Uᵀ * (U * diagonal v * Uᵀ) * U = (Uᵀ * U) * diagonal v * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal v := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
    have hsplit := quadraticCauchyRate_hyperelastic_eq_split (dW := dW) hU hlam H dd
      (diagonal v) (Matrix.isSymm_diagonal v)
    dsimp only at hpos hsplit
    rw [htilde] at hpos
    rw [hsplit] at hpos
    have hq2_0 : quadraticHyp2 dW dd lamSq (diagonal v) = 0 := by
      simp [quadraticHyp2, Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [hq2_0, add_zero, quadraticHyp1_eq_dotProduct_matrixQHyp1] at hpos
    simpa [diagonal_apply] using hpos
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
      | 0, 0 => 0 | 0, 1 => w 2 | 0, 2 => w 1
      | 1, 0 => w 2 | 1, 1 => 0 | 1, 2 => w 0
      | 2, 0 => w 1 | 2, 1 => w 0 | 2, 2 => 0
    have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    let E' := U * M * Uᵀ
    have hE'_symm : E'.IsSymm := hM_symm.conjOrthogonal U
    have hE'_ne : E' ≠ 0 := fun h0 ↦ hw (funext fun idx ↦ by
      have hM0 : M = 0 := by
        calc M = (Uᵀ * U) * M * (Uᵀ * U) := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
          _ = Uᵀ * E' * U := by simp only [E', Matrix.mul_assoc]
          _ = 0 := by rw [h0]; simp
      fin_cases idx
      · simpa [M] using congrFun (congrFun hM0 1) 2
      · simpa [M] using congrFun (congrFun hM0 0) 2
      · simpa [M] using congrFun (congrFun hM0 0) 1)
    have hpos := hall E' hE'_symm hE'_ne
    have htilde : Uᵀ * E' * U = M := by
      calc Uᵀ * (U * M * Uᵀ) * U = (Uᵀ * U) * M * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
    have hsplit := quadraticCauchyRate_hyperelastic_eq_split (dW := dW) hU hlam H dd M hM_symm
    dsimp only at hpos hsplit
    rw [htilde] at hpos
    rw [hsplit] at hpos
    have hq1_0 : quadraticHyp1 dW H lamSq (fun i ↦ M i i) = 0 := by
      simp [quadraticHyp1, M, Fin.sum_univ_three, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    have hMw : ![M 1 2, M 0 2, M 0 1] = w := by ext idx; fin_cases idx <;> rfl
    rw [hq1_0, zero_add, quadraticHyp2_eq_dotProduct_matrixQHyp2 dW dd hdd lamSq hM_symm.apply,
      hMw] at hpos
    exact hpos
  · let E'tilde := Uᵀ * E' * U
    have hE'tilde_symm : E'tilde.IsSymm := by
      simpa only [E'tilde, transpose_transpose] using hE'.conjOrthogonal Uᵀ
    have hconj : U * E'tilde * Uᵀ = E' := by
      calc U * (Uᵀ * E' * U) * Uᵀ = (U * Uᵀ) * E' * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = E' := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
    have hsplit := quadraticCauchyRate_hyperelastic_eq_split (dW := dW) hU hlam H dd
      E'tilde hE'tilde_symm
    dsimp only at hsplit ⊢
    rw [hconj] at hsplit
    change 0 < quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal dW * Uᵀ)
      (U * (Matrix.of fun i j ↦ if i = j then ∑ k : Fin 3, H i k * E'tilde k k
        else dd i j * E'tilde i j) * Uᵀ) E'
    rw [hsplit, quadraticHyp1_eq_dotProduct_matrixQHyp1,
      quadraticHyp2_eq_dotProduct_matrixQHyp2 dW dd hdd lamSq hE'tilde_symm.apply]
    let v : Fin 3 → ℝ := fun i ↦ E'tilde i i
    let w : Fin 3 → ℝ := ![E'tilde 1 2, E'tilde 0 2, E'tilde 0 1]
    by_cases hv : v = 0
    · have hw : w ≠ 0 := fun hw0 ↦ hE'_ne (by
        rw [← hconj]; have htilde0 : E'tilde = 0 := by
          ext i j; fin_cases i <;> fin_cases j
          · exact congrFun hv 0
          · exact congrFun hw0 2
          · exact congrFun hw0 1
          · exact (hE'tilde_symm.apply 0 1).trans (congrFun hw0 2)
          · exact congrFun hv 1
          · exact congrFun hw0 0
          · exact (hE'tilde_symm.apply 0 2).trans (congrFun hw0 1)
          · exact (hE'tilde_symm.apply 1 2).trans (congrFun hw0 0)
          · exact congrFun hv 2
        simp [htilde0])
      have hq1_0 : v ⬝ᵥ (matrixQHyp1 dW H lamSq *ᵥ v) = 0 := by simp [hv]
      rw [hq1_0, zero_add]; exact hQ2 hw
    · by_cases hw : w = 0
      · have hq2_0 : w ⬝ᵥ (matrixQHyp2 dW dd lamSq *ᵥ w) = 0 := by simp [hw]
        rw [hq2_0, add_zero]; exact hQ1 hv
      · exact add_pos (hQ1 hv) (hQ2 hw)

/-- **Equation `\eqref{eq:Spunto}`**: differentiating `S₂(s) = ∑ i, g_i(e(s)) • (U^i(s) ⊗ U^i(s))`
along an orthonormal eigenframe `E(s) = U(s) diag(e(s)) U(s)ᵀ` with pairwise distinct eigenvalues
`e_i(t) ≠ e_j(t)` gives `S₂'(t) = U(t) S₂'tilde U(t)ᵀ` with off-diagonal divided differences
`((g_i(e(t)) - g_j(e(t))) / (e_i(t) - e_j(t))) * E'tilde_{ij}`. -/
theorem hasDerivAt_pk2Stress_eigenbasis_distinct
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ : Fin 3 → ℝ}
    {g : Fin 3 → (Fin 3 → ℝ) → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t)
    (hdist : Pairwise fun i j ↦ e t i ≠ e t j)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s ↦ g i (e s)) (∑ j : Fin 3, H i j * e'₀ j) t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    let E'tilde := (U t)ᵀ * E'₀ * U t
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then ∑ k : Fin 3, H i k * E'tilde k k
      else ((g i (e t) - g j (e t)) / (e t i - e t j)) * E'tilde i j
    HasDerivAt
      (fun s ↦ ∑ i : Fin 3, g i (e s) •
        rankOneOuter (fun r ↦ U s r i) (fun r ↦ U s r i))
      (U t * S₂'tilde * (U t)ᵀ) t := by
  intro E'₀ E'tilde S₂'tilde
  have hderiv := hasDerivAt_pk2Stress_eigenbasis hU hg
  obtain ⟨_, _, hdiag, _⟩ := hasDerivAt_symm_eigen_decomp hU_orth hU he
  obtain ⟨_, hvec⟩ := eigenvector_deriv_decomp hU_orth hU he
  have hE'₀_symm : E'₀.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [E'₀]
    simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
    abel
  have hE'tilde_symm : E'tilde.IsSymm := by
    simpa only [E'tilde, transpose_transpose] using hE'₀_symm.conjOrthogonal (U t)ᵀ
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i ↦
    if k = i then 0 else E'tilde i k / (e t i - e t k)
  have hU'eq : U'₀ = U t * A := by
    ext r i
    have hv := congrFun (hvec i fun k hki ↦ hdist hki.symm) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
    rw [hv, Matrix.mul_apply]
    symm
    calc ∑ k : Fin 3, U t r k * A k i
        = U t r i * A i i + ∑ k ∈ Finset.univ.erase i, U t r k * A k i :=
            (Finset.add_sum_erase Finset.univ (fun k ↦ U t r k * A k i) (Finset.mem_univ i)).symm
      _ = ∑ k ∈ Finset.univ.erase i, (E'tilde i k / (e t i - e t k)) * U t r k := by
            simp only [A, Matrix.of_apply, ↓reduceIte, mul_zero, zero_add]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, E'tilde, mul_comm]
  let d : Fin 3 → ℝ := fun i ↦ g i (e t)
  let diagVec : Fin 3 → ℝ := fun i ↦ ∑ k : Fin 3, H i k * e'₀ k
  have hdiag_et : ∀ k, E'tilde k k = e'₀ k := hdiag
  have hterm1 : (∑ i : Fin 3,
      diagVec i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U t r i)) =
      U t * diagonal (fun i ↦ ∑ k : Fin 3, H i k * E'tilde k k) * (U t)ᵀ := by
    rw [← sum_rankOneOuter_eigenvectors_eq]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, diagVec, hdiag_et]
    · simp only [diagonal_apply_ne _ hij]
  have hterm2 : (∑ i : Fin 3,
      d i • rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i)) =
      U t * (A * diagonal d) * (U t)ᵀ := by
    have hraw : (∑ i : Fin 3,
        d i • rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i)) =
        U'₀ * diagonal d * (U t)ᵀ := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hraw, hU'eq, Matrix.mul_assoc (U t) A (diagonal d)]
  have hterm3 : (∑ i : Fin 3,
      d i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)) =
      U t * (diagonal d * Aᵀ) * (U t)ᵀ := by
    have hraw : (∑ i : Fin 3,
        d i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)) =
        U t * diagonal d * U'₀ᵀ := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hraw, hU'eq, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U t) (diagonal d) Aᵀ]
  have hsum_mat :
      (∑ i : Fin 3,
        ((∑ j : Fin 3, H i j * e'₀ j) • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U t r i) +
          g i (e t) •
            (rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i) +
              rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i)))) =
      U t * S₂'tilde * (U t)ᵀ := by
    simp only [smul_add, Finset.sum_add_distrib]
    change (∑ i : Fin 3, diagVec i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U t r i)) +
      ((∑ i : Fin 3, d i • rankOneOuter (fun r ↦ U'₀ r i) (fun r ↦ U t r i)) +
        (∑ i : Fin 3, d i • rankOneOuter (fun r ↦ U t r i) (fun r ↦ U'₀ r i))) =
      U t * S₂'tilde * (U t)ᵀ
    rw [hterm1, hterm2, hterm3, show U t * diagonal (fun i ↦ ∑ k : Fin 3, H i k * E'tilde k k) *
        (U t)ᵀ + (U t * (A * diagonal d) * (U t)ᵀ + U t * (diagonal d * Aᵀ) * (U t)ᵀ) =
        U t * (diagonal (fun i ↦ ∑ k : Fin 3, H i k * E'tilde k k) +
          (A * diagonal d + diagonal d * Aᵀ)) * (U t)ᵀ by
      simp only [Matrix.mul_add, Matrix.add_mul]]
    congr 2
    ext j k
    simp only [Matrix.add_apply, diagonal_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      transpose_apply, S₂'tilde, Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk; simp [A]
    · have hkj : k ≠ j := Ne.symm hjk
      have hsym : E'tilde k j = E'tilde j k := hE'tilde_symm.apply j k
      have hsub : e t k - e t j = -(e t j - e t k) := by ring
      simp only [A, Matrix.of_apply, hjk, hkj, ↓reduceIte, zero_add, hsym, hsub, div_neg, d]
      ring
  exact hasDerivAt_mat_congr_deriv' hderiv hsum_mat

/-- Distinct-eigenvalue form of Proposition `\ref{prop5}` (`\eqref{eq.all1}`) and the
`$Q_{\mathrm{hyp}} = Q_{\mathrm{hyp}(1)} + Q_{\mathrm{hyp}(2)}$` split derived directly along a
differentiable orthonormal eigenframe `U(s), e(s)` with `Pairwise (· ≠ ·) (e t)`. -/
theorem prop5_hyperelastic_identities_of_distinct_eigenframe
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ : Fin 3 → ℝ} {lamSq : Fin 3 → ℝ}
    {wGrad : Fin 3 → (Fin 3 → ℝ) → ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t)
    (hdist : Pairwise fun i j ↦ e t i ≠ e t j) (hlam : ∀ i, 0 < lamSq i)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s ↦ wGrad i (e s)) (∑ j : Fin 3, H i j * e'₀ j) t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    let E'tilde := (U t)ᵀ * E'₀ * U t
    let dW := fun i ↦ wGrad i (e t)
    let dd : Fin 3 → Fin 3 → ℝ := fun i j ↦ (dW i - dW j) / (e t i - e t j)
    let C := U t * diagonal lamSq * (U t)ᵀ
    let S₂ := fun s ↦ ∑ i : Fin 3, wGrad i (e s) •
      rankOneOuter (fun r ↦ U s r i) (fun r ↦ U s r i)
    let S₂'₀ := deriv S₂ t
    ⟪S₂'₀, E'₀⟫_ℝ =
      (∑ i : Fin 3, ∑ j : Fin 3, H i j * E'tilde j j * E'tilde i i) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, dd i j * (E'tilde i j) ^ 2) ∧
    ⟪C⁻¹, E'₀⟫_ℝ * ⟪S₂ t, E'₀⟫_ℝ =
      (∑ i : Fin 3, (1 / lamSq i) * dW i * (E'tilde i i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * E'tilde i i * E'tilde j j ∧
    (C⁻¹ * E'₀ * S₂ t * E'₀).trace =
      (∑ i : Fin 3, (1 / lamSq i) * (E'tilde i i) ^ 2 * dW i) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * dW j + (1 / lamSq j) * dW i) * (E'tilde i j) ^ 2 ∧
    quadraticCauchyRate C (S₂ t) S₂'₀ E'₀ =
      quadraticHyp1 dW H lamSq (fun i ↦ E'tilde i i) +
        quadraticHyp2 dW dd lamSq E'tilde := by
  intro E'₀ E'tilde dW dd C S₂ S₂'₀
  have hE'₀_symm : E'₀.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [E'₀]
    simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
    abel
  have hE'tilde_symm : E'tilde.IsSymm := by
    simpa only [E'tilde, transpose_transpose] using hE'₀_symm.conjOrthogonal (U t)ᵀ
  have hconj : U t * E'tilde * (U t)ᵀ = E'₀ := by
    calc U t * ((U t)ᵀ * E'₀ * U t) * (U t)ᵀ
        = (U t * (U t)ᵀ) * E'₀ * (U t * (U t)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = E'₀ := by
          rw [unitary_mul_transpose' (hU_orth t), Matrix.one_mul, Matrix.mul_one]
  have hS₂_deriv := hasDerivAt_pk2Stress_eigenbasis_distinct hU_orth hU he hdist hg
  have hS₂'_eq : S₂'₀ = U t * (Matrix.of fun i j ↦
      if i = j then ∑ k : Fin 3, H i k * E'tilde k k
      else dd i j * E'tilde i j) * (U t)ᵀ := hS₂_deriv.deriv
  have hS₂_eq : S₂ t = U t * diagonal dW * (U t)ᵀ := by
    dsimp only [S₂, dW]; rw [sum_rankOneOuter_eigenvectors_eq]
  have hids := prop5_hyperelastic_identities (dW := dW) (hU_orth t) hlam H dd E'tilde hE'tilde_symm
  have hspl := quadraticCauchyRate_hyperelastic_eq_split (dW := dW) (hU_orth t) hlam H dd
    E'tilde hE'tilde_symm
  dsimp only at hids hspl ⊢
  rw [hconj] at hids hspl
  rw [hS₂'_eq, hS₂_eq]
  exact ⟨hids.1, hids.2.1, hids.2.2, hspl⟩

end HyperelasticQuadraticSplit

/-! ### 4. Cauchy-Elastic Eigenbasis Representation and $Q_{\mathrm{ela}}$ Split -/

section CauchyElasticEigenbasis

/-- **Proposition `\ref{eigenbasis}`**: for an isotropic (`SO(3)`-equivariant) Cauchy-elastic
second Piola–Kirchhoff stress response `S₂(C)` on `Sym^{++}(3)`, there exist scalar response
functions `s̆_j(e)` (`j = 1, 2, 3`) of the principal Green–Lagrange strains `e = (e₁, e₂, e₃)`
such that `S₂(2 E + I) = ∑ j, s̆_j(e) • (U^j ⊗ U^j)` in any orthonormal eigenbasis `{U^j}` of `E`.
-/
theorem cauchy_pk2Stress_eigenbasis_representation
    {S₂ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS₂_iso : Matrix.IsSpecialOrthogonalEquivariantOn S₂ (Set.Ioi (0 : ℝ))) :
    ∃ sBreve : Fin 3 → (Fin 3 → ℝ) → ℝ,
      ∀ {E U : Matrix (Fin 3) (Fin 3) ℝ}, E.IsSymm →
        U ∈ Matrix.unitaryGroup (Fin 3) ℝ → ∀ {e : Fin 3 → ℝ},
        (∀ i, 0 < 1 + 2 * e i) → E = U * diagonal e * Uᵀ →
        S₂ ((2 : ℝ) • E + 1) =
          ∑ j : Fin 3, sBreve j e • rankOneOuter (fun r ↦ U r j) (fun r ↦ U r j) := by
  obtain ⟨γ₀, γ₁, γ₂, hRE⟩ :=
    Matrix.rivlinEricksen_exists_of_isSpecialOrthogonalEquivariantOn hS₂_iso
  let c₀ : ℝ → ℝ → ℝ → ℝ := fun i₁ i₂ i₃ ↦ γ₀ i₁ i₂ i₃ + γ₁ i₁ i₂ i₃ + γ₂ i₁ i₂ i₃
  let c₁ : ℝ → ℝ → ℝ → ℝ := fun i₁ i₂ i₃ ↦ 2 * γ₁ i₁ i₂ i₃ + 4 * γ₂ i₁ i₂ i₃
  let c₂ : ℝ → ℝ → ℝ → ℝ := fun i₁ i₂ i₃ ↦ 4 * γ₂ i₁ i₂ i₃
  let invs : (Fin 3 → ℝ) → ℝ × ℝ × ℝ := fun e ↦
    let hC := isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal (fun i ↦ 1 + 2 * e i))
    (Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hC 1,
      Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hC 2,
      Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hC 3)
  let sBreve : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j e ↦
    let (i₁, i₂, i₃) := invs e
    c₀ i₁ i₂ i₃ + c₁ i₁ i₂ i₃ * e j + c₂ i₁ i₂ i₃ * (e j) ^ 2
  refine ⟨sBreve, fun {E U} hE hU {e} he hEU ↦ ?_⟩
  let C : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • E + 1
  have hC_symm : C.IsSymm := (hE.smul (2 : ℝ)).add Matrix.isSymm_one
  have hUUT : U * Uᵀ = 1 := unitary_mul_transpose' hU
  have hUTU : Uᵀ * U = 1 := unitary_transpose_mul' hU
  have hC_diag : C = U * diagonal (fun i ↦ 1 + 2 * e i) * Uᵀ := by
    have h1U : (1 : Matrix (Fin 3) (Fin 3) ℝ) = U * 1 * Uᵀ := by rw [Matrix.mul_one, hUUT]
    calc (2 : ℝ) • E + 1 = (2 : ℝ) • (U * diagonal e * Uᵀ) + U * 1 * Uᵀ := by rw [hEU, ← h1U]
      _ = U * ((2 : ℝ) • diagonal e + 1) * Uᵀ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
      _ = U * diagonal (fun i ↦ 1 + 2 * e i) * Uᵀ := by
            congr 2; ext a b
            by_cases hab : a = b
            · subst hab; simp; ring
            · simp [hab]
  have hC_spec : spectrum ℝ C ⊆ Set.Ioi (0 : ℝ) := by
    rw [hC_diag, spectrum_conj_orthogonal' hU, _root_.spectrum_diagonal]
    rintro x ⟨i, rfl⟩; exact he i
  have hRE_C := hRE C hC_symm hC_spec
  have hchar_eq : C.charpoly = (diagonal (fun i ↦ 1 + 2 * e i)).charpoly := by
    rw [hC_diag]; exact charpoly_conj_orthogonal' hU _
  have hH_C := isHermitian_iff_isSymm.mpr hC_symm
  have hH_D := isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal (fun i ↦ 1 + 2 * e i))
  have hinv_eq : ∀ k ≤ 3, Matrix.eigenEsymm C hH_C k =
      Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hH_D k := fun k hk ↦ by
    have hc := congrArg (fun p ↦ p.coeff (3 - k)) hchar_eq
    rw [Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm C hH_C hk,
      Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm _ hH_D hk] at hc
    exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) hc
  have hC2 : C ^ 2 = (4 : ℝ) • (E ^ 2) + (4 : ℝ) • E + 1 := by
    change ((2 : ℝ) • E + 1) ^ 2 = _
    rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq E]
    module
  have hE2 : E ^ 2 = U * diagonal (fun j ↦ (e j) ^ 2) * Uᵀ := by
    rw [hEU, sq]
    calc (U * diagonal e * Uᵀ) * (U * diagonal e * Uᵀ)
        = U * diagonal e * (Uᵀ * U) * diagonal e * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal e * diagonal e) * Uᵀ := by
            rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j ↦ (e j) ^ 2) * Uᵀ := by
            congr 2; ext a b; by_cases hab : a = b <;> simp [hab, sq]
  change S₂ C = _
  rw [hRE_C, hinv_eq 1 (by decide), hinv_eq 2 (by decide), hinv_eq 3 (by decide)]
  set i₁ := Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hH_D 1
  set i₂ := Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hH_D 2
  set i₃ := Matrix.eigenEsymm (diagonal (fun i ↦ 1 + 2 * e i)) hH_D 3
  have hexpand : γ₀ i₁ i₂ i₃ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + γ₁ i₁ i₂ i₃ • C +
      γ₂ i₁ i₂ i₃ • (C ^ 2) =
      c₀ i₁ i₂ i₃ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c₁ i₁ i₂ i₃ • E +
        c₂ i₁ i₂ i₃ • (E ^ 2) := by
    rw [show C = (2 : ℝ) • E + 1 from rfl, hC2]; simp only [c₀, c₁, c₂]; module
  rw [hexpand, ← sum_rankOneOuter_eigenvectors_eq]
  have h1U : (1 : Matrix (Fin 3) (Fin 3) ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
    rw [show diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one, hUUT]
  calc c₀ i₁ i₂ i₃ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c₁ i₁ i₂ i₃ • E + c₂ i₁ i₂ i₃ • (E ^ 2)
      = U * (c₀ i₁ i₂ i₃ • diagonal (fun _ ↦ (1 : ℝ)) + c₁ i₁ i₂ i₃ • diagonal e +
          c₂ i₁ i₂ i₃ • diagonal (fun j ↦ (e j) ^ 2)) * Uᵀ := by
            nth_rw 1 [hEU]; rw [h1U, hE2]
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
    _ = U * diagonal (fun j ↦ sBreve j e) * Uᵀ := by
            congr 2; ext a b
            by_cases hab : a = b
            · subst hab; simp [sBreve, invs, i₁, i₂, i₃, add_assoc]
            · simp [hab]

/-- Normal (diagonal) part $Q_{\mathrm{ela}(1)}(\dot E_{11}, \dot E_{22}, \dot E_{33})$ of the
Cauchy-elastic corotational quadratic form (`Leblond.tex` L2715–2738). -/
noncomputable def quadraticEla1 (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq : Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (Ds i i + (1 / lamSq i) * s i) * (v i) ^ 2) +
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      (Ds i j - (1 / 2 : ℝ) * ((1 / lamSq i) * s j + (1 / lamSq j) * s i)) * v i * v j

/-- Shear (off-diagonal) part $Q_{\mathrm{ela}(2)}(\dot E_{12}, \dot E_{23}, \dot E_{31})$ of the
Cauchy-elastic corotational quadratic form (`Leblond.tex` L2741–2756). -/
noncomputable def quadraticEla2 (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  quadraticHyp2 s dd lamSq w

/-- `3 × 3` matrix $\widehat Q_{\mathrm{ela}(1)}$ representing `quadraticEla1`
(`Leblond.tex` L2806–2870). -/
noncomputable def matrixQEla1 (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Ds i i + (1 / lamSq i) * s i
    else Ds i j - (1 / 2 : ℝ) * ((1 / lamSq i) * s j + (1 / lamSq j) * s i)

/-- Diagonal `3 × 3` matrix $\widehat Q_{\mathrm{ela}(2)}$ representing `quadraticEla2` on the
shear vector `(E'₂₃, E'₁₃, E'₁₂)` (`Leblond.tex` L2873–2921). -/
noncomputable def matrixQEla2 (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (lamSq : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  matrixQHyp2 s dd lamSq

theorem quadraticEla1_eq_dotProduct_matrixQEla1 (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq v : Fin 3 → ℝ) :
    quadraticEla1 s Ds lamSq v = v ⬝ᵥ (matrixQEla1 s Ds lamSq *ᵥ v) := by
  simp only [quadraticEla1, dotProduct, mulVec, matrixQEla1, Matrix.of_apply, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.isValue,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
  ring

/-- Skew-symmetric invariance of the quadratic form (`Leblond.tex` L2998–3022):
`⟨v, Q_{ela(1)} v⟩ = ⟨v, (sym Q_{ela(1)}) v⟩`. -/
theorem dotProduct_matrixQEla1_eq_symPart (s : Fin 3 → ℝ) (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    (lamSq v : Fin 3 → ℝ) :
    v ⬝ᵥ (matrixQEla1 s Ds lamSq *ᵥ v) =
      v ⬝ᵥ (Matrix.infinitesimalStrain (matrixQEla1 s Ds lamSq) *ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.infinitesimalStrain_apply, Fin.sum_univ_three]
  ring

theorem quadraticEla2_eq_dotProduct_matrixQEla2 (s : Fin 3 → ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (hdd : ∀ i j, dd j i = dd i j) (lamSq : Fin 3 → ℝ)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ i j, w j i = w i j) :
    quadraticEla2 s dd lamSq w =
      ![w 1 2, w 0 2, w 0 1] ⬝ᵥ (matrixQEla2 s dd lamSq *ᵥ ![w 1 2, w 0 2, w 0 1]) :=
  quadraticHyp2_eq_dotProduct_matrixQHyp2 s dd hdd lamSq hw

/-- **Proposition `\ref{propeqall.2}` (`\eqref{eqall.2}`)**: eigenbasis expansion of the three
terms `⟪S₂', E'⟫_ℝ`, `⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ`, and `tr(C⁻¹ * E' * S₂ * E')` in isotropic
Cauchy elasticity (where `Ds i j = ∂s̆_i/∂e_j` need not be symmetric). -/
theorem propeqall2_cauchy_identities
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lamSq s : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (Ds : Matrix (Fin 3) (Fin 3) ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
      else dd i j * E'tilde i j
    let C := U * diagonal lamSq * Uᵀ
    let S₂ := U * diagonal s * Uᵀ
    let E' := U * E'tilde * Uᵀ
    let S₂' := U * S₂'tilde * Uᵀ
    ⟪S₂', E'⟫_ℝ =
      (∑ i : Fin 3, ∑ j : Fin 3, Ds i j * E'tilde j j * E'tilde i i) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, dd i j * (E'tilde i j) ^ 2) ∧
    ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ =
      (∑ i : Fin 3, (1 / lamSq i) * s i * (E'tilde i i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * s j + (1 / lamSq j) * s i) * E'tilde i i * E'tilde j j ∧
    (C⁻¹ * E' * S₂ * E').trace =
      (∑ i : Fin 3, (1 / lamSq i) * (E'tilde i i) ^ 2 * s i) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * s j + (1 / lamSq j) * s i) * (E'tilde i j) ^ 2 :=
  prop5_hyperelastic_identities hU hlam Ds dd E'tilde hE'

/-- **Decomposition $Q_{\mathrm{ela}}(\dot E) = Q_{\mathrm{ela}(1)}(\dot E_{11}, \dot E_{22},
\dot E_{33}) + Q_{\mathrm{ela}(2)}(\dot E_{12}, \dot E_{23}, \dot E_{31})$** (`Leblond.tex`
L2707–2757). -/
theorem quadraticCauchyRate_cauchy_eq_split
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lamSq s : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (Ds : Matrix (Fin 3) (Fin 3) ℝ) (dd : Fin 3 → Fin 3 → ℝ)
    (E'tilde : Matrix (Fin 3) (Fin 3) ℝ) (hE' : E'tilde.IsSymm) :
    let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
      else dd i j * E'tilde i j
    quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ)
        (U * S₂'tilde * Uᵀ) (U * E'tilde * Uᵀ) =
      quadraticEla1 s Ds lamSq (fun i ↦ E'tilde i i) +
        quadraticEla2 s dd lamSq E'tilde := by
  intro S₂'tilde
  obtain ⟨h1, h2, h3⟩ := propeqall2_cauchy_identities hU hlam Ds dd E'tilde hE'
  rw [quadraticCauchyRate_def, h1, h2, h3]
  simp only [quadraticEla1, quadraticEla2, quadraticHyp2, Fin.sum_univ_three,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  ring

/-- **Block positive-definiteness criterion for $Q_{\mathrm{ela}}$**: $Q_{\mathrm{ela}}(\dot E) > 0$
for all symmetric $\dot E \neq 0$ if and only if both $\mathrm{sym}\,\widehat Q_{\mathrm{ela}(1)}$
and $\widehat Q_{\mathrm{ela}(2)}$ are positive definite (`Leblond.tex` L2707–2921, L2998–3022). -/
theorem forall_symm_quadraticCauchyRate_cauchy_pos_iff
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lamSq s : Fin 3 → ℝ} (hlam : ∀ i, 0 < lamSq i)
    (Ds : Matrix (Fin 3) (Fin 3) ℝ)
    {dd : Fin 3 → Fin 3 → ℝ} (hdd : ∀ i j, dd j i = dd i j) :
    (∀ E' : Matrix (Fin 3) (Fin 3) ℝ, E'.IsSymm → E' ≠ 0 →
      let E'tilde := Uᵀ * E' * U
      let S₂'tilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
        if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
        else dd i j * E'tilde i j
      0 < quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ)
            (U * S₂'tilde * Uᵀ) E') ↔
      (Matrix.infinitesimalStrain (matrixQEla1 s Ds lamSq)).PosDef ∧
        (matrixQEla2 s dd lamSq).PosDef := by
  let Hsym : Matrix (Fin 3) (Fin 3) ℝ := Matrix.infinitesimalStrain Ds
  have hHsym : Hsym.IsSymm := Matrix.isSymm_infinitesimalStrain Ds
  have hQ1_eq : Matrix.infinitesimalStrain (matrixQEla1 s Ds lamSq) = matrixQHyp1 s Hsym lamSq := by
    ext i j
    simp only [Matrix.infinitesimalStrain_apply, matrixQEla1, matrixQHyp1, Hsym, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring
  have hQ2_eq : matrixQEla2 s dd lamSq = matrixQHyp2 s dd lamSq := rfl
  rw [hQ1_eq, hQ2_eq, ← forall_symm_quadraticCauchyRate_hyperelastic_pos_iff hU hlam hHsym hdd]
  refine forall_congr' fun E' ↦ forall_congr' fun hE' ↦ forall_congr' fun _ ↦ ?_
  let E'tilde := Uᵀ * E' * U
  have hE'tilde_symm : E'tilde.IsSymm := by
    simpa only [E'tilde, transpose_transpose] using hE'.conjOrthogonal Uᵀ
  have hconj : U * E'tilde * Uᵀ = E' := by
    calc U * (Uᵀ * E' * U) * Uᵀ = (U * Uᵀ) * E' * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = E' := by rw [unitary_mul_transpose' hU, Matrix.one_mul, Matrix.mul_one]
  have h1 := quadraticCauchyRate_cauchy_eq_split (s := s) hU hlam Ds dd E'tilde hE'tilde_symm
  have h2 := quadraticCauchyRate_hyperelastic_eq_split (dW := s) hU hlam Hsym dd E'tilde
    hE'tilde_symm
  dsimp only at h1 h2
  rw [hconj] at h1 h2
  change 0 < quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ)
    (U * (Matrix.of fun i j ↦ if i = j then ∑ k : Fin 3, Ds i k * E'tilde k k
      else dd i j * E'tilde i j) * Uᵀ) E' ↔
    0 < quadraticCauchyRate (U * diagonal lamSq * Uᵀ) (U * diagonal s * Uᵀ)
    (U * (Matrix.of fun i j ↦ if i = j then ∑ k : Fin 3, Hsym i k * E'tilde k k
      else dd i j * E'tilde i j) * Uᵀ) E'
  rw [h1, h2, quadraticEla1_eq_dotProduct_matrixQEla1, dotProduct_matrixQEla1_eq_symPart,
    hQ1_eq, quadraticHyp1_eq_dotProduct_matrixQHyp1]
  rfl

/-- Distinct-eigenvalue form of Proposition `\ref{propeqall.2}` (`\eqref{eqall.2}`) and the
`$Q_{\mathrm{ela}} = Q_{\mathrm{ela}(1)} + Q_{\mathrm{ela}(2)}$` split along a differentiable
orthonormal eigenframe `U(s), e(s)` with `Pairwise (· ≠ ·) (e t)`. -/
theorem propeqall2_cauchy_identities_of_distinct_eigenframe
    {U : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {U'₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {e : ℝ → Fin 3 → ℝ} {e'₀ : Fin 3 → ℝ} {lamSq : Fin 3 → ℝ}
    {sBreve : Fin 3 → (Fin 3 → ℝ) → ℝ} {Ds : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hU_orth : ∀ s, U s ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    (hU : HasDerivAt U U'₀ t) (he : HasDerivAt e e'₀ t)
    (hdist : Pairwise fun i j ↦ e t i ≠ e t j) (hlam : ∀ i, 0 < lamSq i)
    (hs : ∀ i : Fin 3, HasDerivAt (fun r ↦ sBreve i (e r)) (∑ j : Fin 3, Ds i j * e'₀ j) t) :
    let E'₀ := U'₀ * diagonal (e t) * (U t)ᵀ + U t * diagonal e'₀ * (U t)ᵀ +
      U t * diagonal (e t) * U'₀ᵀ
    let E'tilde := (U t)ᵀ * E'₀ * U t
    let s := fun i ↦ sBreve i (e t)
    let dd : Fin 3 → Fin 3 → ℝ := fun i j ↦ (s i - s j) / (e t i - e t j)
    let C := U t * diagonal lamSq * (U t)ᵀ
    let S₂ := fun r ↦ ∑ i : Fin 3, sBreve i (e r) •
      rankOneOuter (fun a ↦ U r a i) (fun a ↦ U r a i)
    let S₂'₀ := deriv S₂ t
    ⟪S₂'₀, E'₀⟫_ℝ =
      (∑ i : Fin 3, ∑ j : Fin 3, Ds i j * E'tilde j j * E'tilde i i) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, dd i j * (E'tilde i j) ^ 2) ∧
    ⟪C⁻¹, E'₀⟫_ℝ * ⟪S₂ t, E'₀⟫_ℝ =
      (∑ i : Fin 3, (1 / lamSq i) * s i * (E'tilde i i) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * s j + (1 / lamSq j) * s i) * E'tilde i i * E'tilde j j ∧
    (C⁻¹ * E'₀ * S₂ t * E'₀).trace =
      (∑ i : Fin 3, (1 / lamSq i) * (E'tilde i i) ^ 2 * s i) +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          ((1 / lamSq i) * s j + (1 / lamSq j) * s i) * (E'tilde i j) ^ 2 ∧
    quadraticCauchyRate C (S₂ t) S₂'₀ E'₀ =
      quadraticEla1 s Ds lamSq (fun i ↦ E'tilde i i) +
        quadraticEla2 s dd lamSq E'tilde :=
  prop5_hyperelastic_identities_of_distinct_eigenframe hU_orth hU he hdist hlam hs

end CauchyElasticEigenbasis

end Papers.arxiv_2409_01811
