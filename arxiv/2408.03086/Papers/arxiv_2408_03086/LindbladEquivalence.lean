/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_03086.TimeDependentLindblad

/-!
# Spectral Diagonalization and Two-Way Time-Dependent Lindblad Equivalence

Formalization of the second half of Subsection 6.2 of
`GCI_8.tex` (arXiv:2408.03086) under standard Lean axioms:
diagonal GKSL / Lindblad generators and their Hermiticity-preserving and trace-annihilating
properties; spectral diagonalization of the principal $(N^2 - 1) \times (N^2 - 1)$ GKS submatrix
into standard Lindblad form; disproof and repair of the missing adjoint in the inverse submatrix
reconstruction formula ; uniqueness of the unitary change of basis on the
traceless subspace; reconstruction of the full $N^2 \times N^2$ GKS matrix and transformation to
arbitrary Hilbert–Schmidt orthonormal bases; the two-way equivalence between Hermiticity-preserving
trace-annihilating GKS generators and diagonal Lindblad generators; and $N = 2$ non-vacuity
witnesses.

## Main declarations

- **Diagonal Lindblad superoperator and spectral reduction**: `lindbladDiagOp`,
  `isHermiticityPreserving_lindbladDiagOp`, `isTraceAnnihilatingOp_lindbladDiagOp`,
  `lindbladSubmatrix_eq_eigenvectorUnitary_mul_diagonal`, `reconstructLindbladSubmatrix`,
  `eq_lindbladDiagOp_spectral`, `erratum_3c_reconk_printed_counterexample`.
- **Inverse GKS matrix reconstruction and two-way equivalence**: `tracelessBasisUnitary`,
  `existsUnique_unitary_traceless_basis`, `reconstructLindbladGKSMatrix`,
  `isHermitian_and_trace_reconstructLindbladGKSMatrix`, `expandF_reconstructLindbladGKSMatrix`,
  `lindbladDiagOp_eq_sum_reconstructLindbladGKSMatrix`,
  `gksMatrix_lindbladDiagOp_arbitrary_basis`,
  `isHermiticityPreserving_and_isTraceAnnihilatingOp_iff_exists_lindbladDiagOp`.
- **Non-vacuity witnesses on $N = 2$**: `openSystemEvolutionOp_n2_witness`,
  `lindblad_equivalence_n2_witness`.

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.2,
 (`openSystemEvolutionOp_n2_witness`),
(`lindbladDiagOp_eq_sum_reconstructLindbladGKSMatrix`,
`gksMatrix_lindbladDiagOp_arbitrary_basis`),
(`lindbladSubmatrix_eq_eigenvectorUnitary_mul_diagonal`),  and
(`lindbladDiagOp`, `isHermiticityPreserving_lindbladDiagOp`, `isTraceAnnihilatingOp_lindbladDiagOp`,
`eq_lindbladDiagOp_spectral`),  (`tracelessBasisUnitary`,
`existsUnique_unitary_traceless_basis`),  (`reconstructLindbladSubmatrix`,
`erratum_3c_reconk_printed_counterexample`), , ,
, and  (`reconstructLindbladGKSMatrix`,
`isHermitian_and_trace_reconstructLindbladGKSMatrix`, `expandF_reconstructLindbladGKSMatrix`,
`isHermiticityPreserving_and_isTraceAnnihilatingOp_iff_exists_lindbladDiagOp`,
`lindblad_equivalence_n2_witness`).

## Formalization notes

- Equation  prints $\mathsf{k}(t) := W(t)\Delta(t)W(t)$ without the adjoint on
  the right factor $W(t)^*$; `reconstructLindbladSubmatrix` uses $W \Delta W^*$ and
  `erratum_3c_reconk_printed_counterexample` witnesses non-Hermiticity of $W \Delta W$ on
  `Fin 3`.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Spectral diagonalization,  repair, and two-way Lindblad equivalence -/

section SpectralAndLindbladEquivalence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The diagonal GKSL / Lindblad generator superoperator
$\mathcal{L}_{H,\gamma,A}(\rho) = -\mathrm{i}[H, \rho] + \sum_\alpha \gamma_\alpha
(A_\alpha \rho A_\alpha^* - \tfrac{1}{2}\{A_\alpha^* A_\alpha, \rho\})$. -/
def lindbladDiagOp {ι₀ : Type*} [Fintype ι₀] (H_op : H →ₗ[ℂ] H) (rates : ι₀ → ℝ)
    (A : ι₀ → H →ₗ[ℂ] H) : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ := -(Complex.I • (H_op ∘ₗ ρ - ρ ∘ₗ H_op)) +
    ∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ ρ ∘ₗ star (A α) -
      (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ ρ + ρ ∘ₗ (star (A α) ∘ₗ A α)))
  map_add' ρ₁ ρ₂ := by
    refine LinearMap.ext fun v ↦ ?_
    have hsum : (∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ (ρ₁ + ρ₂) ∘ₗ star (A α) -
          (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ (ρ₁ + ρ₂) +
            (ρ₁ + ρ₂) ∘ₗ (star (A α) ∘ₗ A α)))) v =
        (∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ ρ₁ ∘ₗ star (A α) -
          (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ ρ₁ + ρ₁ ∘ₗ (star (A α) ∘ₗ A α)))) v +
        (∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ ρ₂ ∘ₗ star (A α) -
          (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ ρ₂ + ρ₂ ∘ₗ (star (A α) ∘ₗ A α)))) v := by
      simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, map_add]
      module
    simp only [LinearMap.add_apply]
    rw [hsum]
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.add_apply, map_add]
    module
  map_smul' c ρ := by
    refine LinearMap.ext fun v ↦ ?_
    have hsum : (∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ (c • ρ) ∘ₗ star (A α) -
          (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ (c • ρ) +
            (c • ρ) ∘ₗ (star (A α) ∘ₗ A α)))) v =
        c • (∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ ρ ∘ₗ star (A α) -
          (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ ρ + ρ ∘ₗ (star (A α) ∘ₗ A α)))) v := by
      simp only [LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, map_smul]
      module
    rw [LinearMap.smul_apply, RingHom.id_apply, LinearMap.add_apply, LinearMap.add_apply,
      smul_add, hsum]
    congr 1
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_smul]
    module

theorem lindbladDiagOp_def {ι₀ : Type*} [Fintype ι₀] (H_op : H →ₗ[ℂ] H) (rates : ι₀ → ℝ)
    (A : ι₀ → H →ₗ[ℂ] H) (ρ : H →ₗ[ℂ] H) :
    lindbladDiagOp H_op rates A ρ = -(Complex.I • (H_op ∘ₗ ρ - ρ ∘ₗ H_op)) +
      ∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ ρ ∘ₗ star (A α) -
        (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ ρ + ρ ∘ₗ (star (A α) ∘ₗ A α))) := by rfl

@[simp, grind =] theorem lindbladDiagOp_apply {ι₀ : Type*} [Fintype ι₀] (H_op : H →ₗ[ℂ] H)
    (rates : ι₀ → ℝ) (A : ι₀ → H →ₗ[ℂ] H) (ρ : H →ₗ[ℂ] H) :
    lindbladDiagOp H_op rates A ρ = -(Complex.I • (H_op ∘ₗ ρ - ρ ∘ₗ H_op)) +
      ∑ α : ι₀, (rates α : ℂ) • (A α ∘ₗ ρ ∘ₗ star (A α) -
        (2⁻¹ : ℂ) • ((star (A α) ∘ₗ A α) ∘ₗ ρ + ρ ∘ₗ (star (A α) ∘ₗ A α))) := by rfl

/-- For any self-adjoint Hamiltonian $H$ and real rates, `lindbladDiagOp H rates A` is
Hermiticity-preserving. -/
theorem isHermiticityPreserving_lindbladDiagOp {ι₀ : Type*} [Fintype ι₀]
    {H_op : H →ₗ[ℂ] H} (hH : IsSelfAdjoint H_op) (rates : ι₀ → ℝ) (A : ι₀ → H →ₗ[ℂ] H) :
    IsHermiticityPreserving (lindbladDiagOp H_op rates A) := by
  rw [isHermiticityPreserving_iff_map_star]
  intro X
  rw [lindbladDiagOp_apply, lindbladDiagOp_apply, star_add]
  congr 1
  · change -(Complex.I • (H_op * star X - star X * H_op)) =
      star (-(Complex.I • (H_op * X - X * H_op)))
    rw [star_neg, star_smul, star_sub, star_mul, star_mul, hH.star_eq]
    refine LinearMap.ext fun v ↦ ?_
    simp only [Complex.star_def, Complex.conj_I, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    module
  · rw [star_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (rates α : ℂ) • (A α * star X * star (A α) -
        (2⁻¹ : ℂ) • ((star (A α) * A α) * star X + star X * (star (A α) * A α))) =
      star ((rates α : ℂ) • (A α * X * star (A α) -
        (2⁻¹ : ℂ) • ((star (A α) * A α) * X + X * (star (A α) * A α))))
    rw [star_smul, star_sub, star_smul, star_add]
    simp only [star_mul, star_star, mul_assoc, Complex.star_def, Complex.conj_ofReal, map_inv₀,
      map_ofNat]
    rw [add_comm (star X * (star (A α) * A α))]

/-- Every diagonal Lindblad generator `lindbladDiagOp H_op rates A` is trace-annihilating. -/
theorem isTraceAnnihilatingOp_lindbladDiagOp {ι₀ : Type*} [Fintype ι₀]
    (H_op : H →ₗ[ℂ] H) (rates : ι₀ → ℝ) (A : ι₀ → H →ₗ[ℂ] H) :
    IsTraceAnnihilatingOp (lindbladDiagOp H_op rates A) := by
  rw [isTraceAnnihilatingOp_iff]
  intro X
  rw [lindbladDiagOp_apply, map_add, map_neg, map_smul, map_sub]
  have hcomm : (H_op ∘ₗ X).trace ℂ H - (X ∘ₗ H_op).trace ℂ H = 0 := by
    change (H_op * X).trace ℂ H - (X * H_op).trace ℂ H = 0
    rw [LinearMap.trace_mul_comm, sub_self]
  rw [hcomm, smul_zero, neg_zero, zero_add, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [map_smul, map_sub, map_smul, map_add]
  have h1 : (A α ∘ₗ X ∘ₗ star (A α)).trace ℂ H = ((star (A α) ∘ₗ A α) ∘ₗ X).trace ℂ H := by
    change ((A α * X) * star (A α)).trace ℂ H = (star (A α) * A α * X).trace ℂ H
    rw [LinearMap.trace_mul_comm, mul_assoc]
  have h2 : (X ∘ₗ (star (A α) ∘ₗ A α)).trace ℂ H = ((star (A α) ∘ₗ A α) ∘ₗ X).trace ℂ H :=
    LinearMap.trace_mul_comm ℂ X (star (A α) * A α)
  rw [h1, h2, ← two_smul ℂ, smul_smul]
  norm_num

section SubmatrixReconstruction
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Spectral diagonalization $\mathsf{k}_{\mathrm{sub}} = W \Delta W^*$ of a Hermitian
`lindbladSubmatrix`. -/
theorem lindbladSubmatrix_eq_eigenvectorUnitary_mul_diagonal {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] {k : Matrix (Option ι₀) (Option ι₀) ℂ}
    (hk : (lindbladSubmatrix k).IsHermitian) :
    lindbladSubmatrix k =
      (hk.eigenvectorUnitary : Matrix ι₀ ι₀ ℂ) *
        Matrix.diagonal (fun α ↦ (hk.eigenvalues α : ℂ)) *
        star (hk.eigenvectorUnitary : Matrix ι₀ ι₀ ℂ) := by
  have hspec := hk.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  exact hspec

/-- Submatrix reconstruction $\mathsf{k}_{\mathrm{sub}} = W \Delta W^*$ from a matrix $W$ and
real eigenvalues `rates`. -/
def reconstructLindbladSubmatrix {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (W : Matrix ι₀ ι₀ ℂ) (rates : ι₀ → ℝ) : Matrix ι₀ ι₀ ℂ :=
  W * Matrix.diagonal (fun α ↦ (rates α : ℂ)) * star W

theorem reconstructLindbladSubmatrix_def {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (W : Matrix ι₀ ι₀ ℂ) (rates : ι₀ → ℝ) :
    reconstructLindbladSubmatrix W rates =
      W * Matrix.diagonal (fun α ↦ (rates α : ℂ)) * star W := by rfl

end SubmatrixReconstruction

private lemma lindbladDiagOp_eq_nondiag_of_submatrix {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (F_sub : ι₀ → H →ₗ[ℂ] H) (H_op : H →ₗ[ℂ] H) (W : Matrix ι₀ ι₀ ℂ) (rates : ι₀ → ℝ)
    (ρ : H →ₗ[ℂ] H) :
    lindbladDiagOp H_op rates (fun γ ↦ ∑ α : ι₀, W α γ • F_sub α) ρ =
      -(Complex.I • (H_op ∘ₗ ρ - ρ ∘ₗ H_op)) +
        ∑ α : ι₀, ∑ β : ι₀, reconstructLindbladSubmatrix W rates α β •
          (F_sub α ∘ₗ ρ ∘ₗ star (F_sub β) -
            (2⁻¹ : ℂ) • ((star (F_sub β) ∘ₗ F_sub α) ∘ₗ ρ +
              ρ ∘ₗ (star (F_sub β) ∘ₗ F_sub α))) := by
  rw [lindbladDiagOp_apply]
  congr 1
  have hentry (α β : ι₀) : reconstructLindbladSubmatrix W rates α β =
      ∑ γ : ι₀, (rates γ : ℂ) * W α γ * star (W β γ) := by
    rw [reconstructLindbladSubmatrix_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    ring
  have h1 : ∑ γ : ι₀, (rates γ : ℂ) •
        ((∑ α : ι₀, W α γ • F_sub α) ∘ₗ ρ ∘ₗ star (∑ β : ι₀, W β γ • F_sub β)) =
      ∑ α : ι₀, ∑ β : ι₀, reconstructLindbladSubmatrix W rates α β •
        (F_sub α ∘ₗ ρ ∘ₗ star (F_sub β)) := by
    have hterm (γ : ι₀) : (rates γ : ℂ) •
          ((∑ α : ι₀, W α γ • F_sub α) ∘ₗ ρ ∘ₗ star (∑ β : ι₀, W β γ • F_sub β)) =
        ∑ p : ι₀ × ι₀, ((rates γ : ℂ) * W p.1 γ * star (W p.2 γ)) •
          (F_sub p.1 ∘ₗ ρ ∘ₗ star (F_sub p.2)) := by
      rw [Fintype.sum_prod_type]
      change (rates γ : ℂ) • ((∑ α, W α γ • F_sub α) * ρ * star (∑ β, W β γ • F_sub β)) = _
      simp only [star_sum, star_smul]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_smul,
        smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_smul, hentry]
  have h2 : ∑ γ : ι₀, (rates γ : ℂ) •
        (star (∑ β : ι₀, W β γ • F_sub β) ∘ₗ (∑ α : ι₀, W α γ • F_sub α)) =
      ∑ α : ι₀, ∑ β : ι₀, reconstructLindbladSubmatrix W rates α β •
        (star (F_sub β) ∘ₗ F_sub α) := by
    have hterm (γ : ι₀) : (rates γ : ℂ) •
          (star (∑ β : ι₀, W β γ • F_sub β) ∘ₗ (∑ α : ι₀, W α γ • F_sub α)) =
        ∑ p : ι₀ × ι₀, ((rates γ : ℂ) * W p.1 γ * star (W p.2 γ)) •
          (star (F_sub p.2) ∘ₗ F_sub p.1) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      change (rates γ : ℂ) • (star (∑ β, W β γ • F_sub β) * (∑ α, W α γ • F_sub α)) = _
      simp only [star_sum, star_smul]
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_smul,
        smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_smul, hentry]
  refine LinearMap.ext fun v ↦ ?_
  have h1v := congrArg (fun T : H →ₗ[ℂ] H ↦ T v) h1
  have h2l := congrArg (fun T : H →ₗ[ℂ] H ↦ T (ρ v)) h2
  have h2r := congrArg (fun T : H →ₗ[ℂ] H ↦ ρ (T v)) h2
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.comp_apply, map_sum, map_smul] at h1v h2l h2r ⊢
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [h1v]
  congr 1
  simp_rw [← smul_comm (2⁻¹ : ℂ), smul_add, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [h2l, h2r]

/-- Spectral diagonalization of `lindbladSubmatrix (gksMatrix F 𝒦)` yields real eigenvalues
`rates` and traceless Hilbert–Schmidt orthonormal Lindblad operators $A_\alpha$ spanning
`tracelessOpSubspace H` such that $\mathcal{K} = \mathcal{L}_{H, \mathrm{rates}, A}$. -/
theorem eq_lindbladDiagOp_spectral {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving 𝒦)
    (hTA : IsTraceAnnihilatingOp 𝒦) :
    let k := gksMatrix F 𝒦
    let hk_sub := isHermitian_lindbladSubmatrix
      ((isHermiticityPreserving_iff_isHermitian_gksMatrix hF.1 𝒦).mp hHP)
    let W : Matrix ι₀ ι₀ ℂ := (hk_sub.eigenvectorUnitary : Matrix ι₀ ι₀ ℂ)
    let rates : ι₀ → ℝ := hk_sub.eigenvalues
    let A : ι₀ → H →ₗ[ℂ] H := fun α ↦ ∑ β : ι₀, W β α • F (some β)
    lindbladSubmatrix k = W * Matrix.diagonal (fun α ↦ (rates α : ℂ)) * star W ∧
      (∀ α, (A α).trace ℂ H = 0) ∧
      IsHSOrthonormal A ∧
      Submodule.span ℂ (Set.range A) = tracelessOpSubspace H ∧
      𝒦 = lindbladDiagOp (lindbladHamiltonian F k) rates A := by
  intro k hk_sub W rates A
  have hdiag := lindbladSubmatrix_eq_eigenvectorUnitary_mul_diagonal hk_sub
  have hAtr (α : ι₀) : (A α).trace ℂ H = 0 := by
    dsimp only [A]
    rw [map_sum]
    exact Finset.sum_eq_zero fun β _ ↦ by
      rw [map_smul, trace_adapted_some_eq_zero hF β, smul_zero]
  have hWunit : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hk_sub.eigenvectorUnitary.2
  have hFsub := isHSOrthonormal_and_span_adapted_some hF
  have hAon : IsHSOrthonormal A := by
    refine (isHSOrthonormal_iff_ite A).mpr fun α₁ α₂ ↦ ?_
    dsimp only [A]
    simp_rw [hsInner_sum_left, hsInner_sum_right, hsInner_smul_left, hsInner_smul_right,
      (isHSOrthonormal_iff_ite _).mp hFsub.1]
    have hcol : ∑ β₁ : ι₀, ∑ β₂ : ι₀,
        star (W β₁ α₁) * (W β₂ α₂ * if β₁ = β₂ then (1 : ℂ) else 0) = (star W * W) α₁ α₂ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [Finset.sum_eq_single β₁]
      · simp [Matrix.star_apply]
      · intro β₂ _ hne; simp [hne.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ β₁))
    rw [hcol, hWunit, Matrix.one_apply]
  have hAspan : Submodule.span ℂ (Set.range A) = tracelessOpSubspace H := by
    have hle : Submodule.span ℂ (Set.range A) ≤ tracelessOpSubspace H := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact (mem_tracelessOpSubspace_iff _).mpr (hAtr α)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← hFsub.2, finrank_span_eq_card hAon.linearIndependent,
      finrank_span_eq_card hFsub.1.linearIndependent]
  refine ⟨hdiag, hAtr, hAon, hAspan, LinearMap.ext fun ρ ↦ ?_⟩
  rw [lindbladDiagOp_eq_nondiag_of_submatrix (fun β ↦ F (some β)) (lindbladHamiltonian F k) W
      rates ρ,
    reconstructLindbladSubmatrix_def, ← hdiag, apply_eq_nondiag_lindblad hF hHP hTA ρ]
  simp_rw [lindbladSubmatrix_apply]
  rfl

/-- For the cyclic permutation unitary $W \in \mathrm{U}(3)$ relating permuted Pauli operators
$A = (F_2, F_3, F_1)$ to $(F_1, F_2, F_3)$ on `EuclideanSpace ℂ (Fin 2)` and real diagonal matrix
$\Delta = \mathrm{diag}(1, 0, 0)$, the unstarred product $W \Delta W$ is not Hermitian and differs
from $W \Delta W^*$. -/
theorem erratum_3c_reconk_printed_counterexample :
    let Wmat : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = j + 1 then 1 else 0
    let rates : Fin 3 → ℝ := ![1, 0, 0]
    let Δ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun α ↦ (rates α : ℂ)
    let A : Fin 3 → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun α ↦ ∑ β : Fin 3, Wmat β α • pauliAdaptedONB (some β)
    Wmat ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      IsHSOrthonormal A ∧
      (∀ α, (A α).trace ℂ (EuclideanSpace ℂ (Fin 2)) = 0) ∧
      ¬ (Wmat * Δ * Wmat).IsHermitian ∧
      Wmat * Δ * Wmat ≠ Wmat * Δ * star Wmat := by
  intro Wmat rates Δ A
  have hW : Wmat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Wmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hFsub := isHSOrthonormal_and_span_adapted_some isAdaptedHSOrthonormalBasis_pauliAdaptedONB
  have hAon : IsHSOrthonormal A := by
    refine (isHSOrthonormal_iff_ite A).mpr fun α₁ α₂ ↦ ?_
    dsimp only [A]
    simp_rw [hsInner_sum_left, hsInner_sum_right, hsInner_smul_left, hsInner_smul_right,
      (isHSOrthonormal_iff_ite _).mp hFsub.1]
    fin_cases α₁ <;> fin_cases α₂ <;> simp [Wmat]
  have hAtr (α : Fin 3) : (A α).trace ℂ (EuclideanSpace ℂ (Fin 2)) = 0 := by
    dsimp only [A]
    rw [map_sum]
    exact Finset.sum_eq_zero fun β _ ↦ by
      rw [map_smul, trace_adapted_some_eq_zero isAdaptedHSOrthonormalBasis_pauliAdaptedONB β,
        smul_zero]
  have h12 : (Wmat * Δ * Wmat) 1 2 = 1 := by
    simp [Wmat, Δ, rates, Matrix.mul_apply]
  have h21 : (Wmat * Δ * Wmat) 2 1 = 0 := by
    simp [Wmat, Δ, rates, Matrix.mul_apply, Fin.sum_univ_three]
  have hnotH : ¬ (Wmat * Δ * Wmat).IsHermitian := by
    intro hH
    have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) hH.eq
    simp only [Matrix.conjTranspose_apply, h12, h21, star_zero] at heq
    exact zero_ne_one heq
  have hH_rep : (Wmat * Δ * star Wmat).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hΔ : Δᴴ = Δ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Δ, rates]
    rw [hΔ]
  refine ⟨hW, hAon, hAtr, hnotH, fun heq ↦ hnotH (heq ▸ hH_rep)⟩

/-- The unique unitary matrix $W \in \mathrm{U}(\iota_0)$ expanding a traceless Hilbert–Schmidt
orthonormal family $A$ in the traceless part of an adapted orthonormal basis $F$. -/
def tracelessBasisUnitary {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {A : ι₀ → H →ₗ[ℂ] H} (hA_on : IsHSOrthonormal A) (hA_tr : ∀ α, (A α).trace ℂ H = 0) :
    Matrix.unitaryGroup ι₀ ℂ :=
  ⟨Matrix.of fun β α ↦ hsInner (F (some β)) (A α), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext α₁ α₂
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    have hrep := hs_sum_repr_traceless hF (hA_tr α₂)
    have hinner : hsInner (A α₁) (A α₂) =
        ∑ β : ι₀, star (hsInner (F (some β)) (A α₁)) * hsInner (F (some β)) (A α₂) := by
      conv_lhs => rw [← hrep]
      rw [hsInner_sum_right]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hsInner_smul_right, ← hsInner_conj_symm (F (some β)) (A α₁), mul_comm]
    rw [← hinner, (isHSOrthonormal_iff_ite A).mp hA_on]⟩

theorem tracelessBasisUnitary_def {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {A : ι₀ → H →ₗ[ℂ] H} (hA_on : IsHSOrthonormal A) (hA_tr : ∀ α, (A α).trace ℂ H = 0) :
    (tracelessBasisUnitary hF hA_on hA_tr : Matrix ι₀ ι₀ ℂ) =
      Matrix.of fun β α ↦ hsInner (F (some β)) (A α) := by rfl

@[simp, grind =] theorem tracelessBasisUnitary_apply {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {A : ι₀ → H →ₗ[ℂ] H} (hA_on : IsHSOrthonormal A) (hA_tr : ∀ α, (A α).trace ℂ H = 0)
    (β α : ι₀) :
    (tracelessBasisUnitary hF hA_on hA_tr : Matrix ι₀ ι₀ ℂ) β α =
      hsInner (F (some β)) (A α) := by rfl

/-- Existence and uniqueness of the unitary matrix $W \in \mathrm{U}(\iota_0)$ satisfying
$A_\alpha = \sum_\beta W_{\beta\alpha} F_{\mathrm{some}\,\beta}$. -/
theorem existsUnique_unitary_traceless_basis {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {A : ι₀ → H →ₗ[ℂ] H} (hA_on : IsHSOrthonormal A) (hA_tr : ∀ α, (A α).trace ℂ H = 0) :
    ∃! W : Matrix.unitaryGroup ι₀ ℂ,
      ∀ α, A α = ∑ β : ι₀, (W : Matrix ι₀ ι₀ ℂ) β α • F (some β) := by
  refine ⟨tracelessBasisUnitary hF hA_on hA_tr,
    fun α ↦ (hs_sum_repr_traceless hF (hA_tr α)).symm, fun W hW ↦ ?_⟩
  have hFsub := (isHSOrthonormal_and_span_adapted_some hF).1
  ext β α
  rw [tracelessBasisUnitary_apply, hW α, hsInner_sum_right]
  simp_rw [hsInner_smul_right, (isHSOrthonormal_iff_ite _).mp hFsub]
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hγβ; simp [hγβ.symm]
  · intro hβ; exact False.elim (hβ (Finset.mem_univ β))

/-- Full $N^2 \times N^2$ GKS matrix reconstructed from $H$, `rates`, and $W$ in an adapted
Hilbert–Schmidt orthonormal basis. -/
def reconstructLindbladGKSMatrix {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (F : Option ι₀ → H →ₗ[ℂ] H) (H_op : H →ₗ[ℂ] H) (rates : ι₀ → ℝ)
    (W : Matrix ι₀ ι₀ ℂ) : Matrix (Option ι₀) (Option ι₀) ℂ :=
  let k_sub := reconstructLindbladSubmatrix W rates
  let k00 : ℂ := -∑ α : ι₀, k_sub α α
  let G : H →ₗ[ℂ] H :=
    -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, k_sub α β • (star (F (some β)) ∘ₗ F (some α)))
  let G_tilde : H →ₗ[ℂ] H := G - (k00 / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H)
  let F_aux : H →ₗ[ℂ] H := G_tilde - Complex.I • H_op
  Matrix.of fun a b ↦
    match a, b with
    | none, none => k00
    | some α, none => (Real.sqrt (Module.finrank ℂ H) : ℂ) * hsInner (F (some α)) F_aux
    | none, some β => star ((Real.sqrt (Module.finrank ℂ H) : ℂ) * hsInner (F (some β)) F_aux)
    | some α, some β => k_sub α β

theorem reconstructLindbladGKSMatrix_def {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] (F : Option ι₀ → H →ₗ[ℂ] H) (H_op : H →ₗ[ℂ] H) (rates : ι₀ → ℝ)
    (W : Matrix ι₀ ι₀ ℂ) :
    reconstructLindbladGKSMatrix F H_op rates W =
      let k_sub := reconstructLindbladSubmatrix W rates
      let k00 : ℂ := -∑ α : ι₀, k_sub α α
      let G : H →ₗ[ℂ] H :=
        -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, k_sub α β • (star (F (some β)) ∘ₗ F (some α)))
      let G_tilde : H →ₗ[ℂ] H := G - (k00 / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H)
      let F_aux : H →ₗ[ℂ] H := G_tilde - Complex.I • H_op
      Matrix.of fun a b ↦
        match a, b with
        | none, none => k00
        | some α, none => (Real.sqrt (Module.finrank ℂ H) : ℂ) * hsInner (F (some α)) F_aux
        | none, some β => star ((Real.sqrt (Module.finrank ℂ H) : ℂ) * hsInner (F (some β)) F_aux)
        | some α, some β => k_sub α β := by rfl

private lemma isHermitian_reconstructLindbladSubmatrix {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (W : Matrix ι₀ ι₀ ℂ) (rates : ι₀ → ℝ) :
    (reconstructLindbladSubmatrix W rates).IsHermitian := by
  rw [reconstructLindbladSubmatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hD : (Matrix.diagonal fun α ↦ (rates α : ℂ))ᴴ = Matrix.diagonal fun α ↦ (rates α : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hD, Matrix.mul_assoc]

/-- The reconstructed full matrix `reconstructLindbladGKSMatrix F H_op rates W` is Hermitian, has
vanishing trace, and has principal submatrix `reconstructLindbladSubmatrix W rates`. -/
theorem isHermitian_and_trace_reconstructLindbladGKSMatrix {ι₀ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] (F : Option ι₀ → H →ₗ[ℂ] H) (H_op : H →ₗ[ℂ] H)
    (rates : ι₀ → ℝ) (W : Matrix ι₀ ι₀ ℂ) :
    (reconstructLindbladGKSMatrix F H_op rates W).IsHermitian ∧
      (reconstructLindbladGKSMatrix F H_op rates W).trace = 0 ∧
      lindbladSubmatrix (reconstructLindbladGKSMatrix F H_op rates W) =
        reconstructLindbladSubmatrix W rates := by
  have hk_sub := isHermitian_reconstructLindbladSubmatrix W rates
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    rcases a with _ | α <;> rcases b with _ | β
    · simp only [reconstructLindbladGKSMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_neg, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simpa using congrArg (fun M : Matrix ι₀ ι₀ ℂ ↦ M γ γ) hk_sub.eq
    · simp only [reconstructLindbladGKSMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply]
    · simp only [reconstructLindbladGKSMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_star]
    · simpa [reconstructLindbladGKSMatrix_def] using
        congrArg (fun M : Matrix ι₀ ι₀ ℂ ↦ M α β) hk_sub.eq
  · rw [Matrix.trace, Fintype.sum_option]
    simp [reconstructLindbladGKSMatrix_def]
  · ext α β
    simp [reconstructLindbladGKSMatrix_def]

private lemma trace_reconstruct_tildeG_eq_zero {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (rates : ι₀ → ℝ) (W : Matrix ι₀ ι₀ ℂ) :
    let k_sub := reconstructLindbladSubmatrix W rates
    let k00 : ℂ := -∑ α : ι₀, k_sub α α
    let G : H →ₗ[ℂ] H :=
      -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, k_sub α β • (star (F (some β)) ∘ₗ F (some α)))
    (G - (k00 / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H)).trace ℂ H = 0 := by
  intro k_sub k00 G
  have := hF.nontrivial
  have hFsub := (isHSOrthonormal_and_span_adapted_some hF).1
  have htrG : G.trace ℂ H = -(2⁻¹ : ℂ) * ∑ α : ι₀, k_sub α α := by
    dsimp only [G]
    rw [map_neg, map_smul, map_sum]
    simp_rw [map_sum, map_smul, ← hsInner_def, (isHSOrthonormal_iff_ite _).mp hFsub]
    have hdiag (α : ι₀) : ∑ β : ι₀, k_sub α β • (if β = α then (1 : ℂ) else 0) = k_sub α α := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro hα; exact False.elim (hα (Finset.mem_univ α))
    simp_rw [hdiag]
    simp [smul_eq_mul]
  have hN0 : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have htr1 : ((k00 / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H)).trace ℂ H =
      (2⁻¹ : ℂ) * k00 := by
    rw [map_smul, Module.End.one_eq_id, LinearMap.trace_id, smul_eq_mul]
    field_simp
  rw [map_sub, htrG, htr1]
  dsimp only [k00]
  ring

/-- Expansion formula for a traceless self-adjoint Hamiltonian $H$: $\widetilde{G} - \mathrm{i} H
= \sum_\alpha (\mathsf{k}^{\alpha 0}/\sqrt{N})\, F_\alpha$, recovering
`lindbladHamiltonian F k = H`. -/
theorem expandF_reconstructLindbladGKSMatrix {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {H_op : H →ₗ[ℂ] H} (hH : IsSelfAdjoint H_op) (hH_tr : H_op.trace ℂ H = 0)
    (rates : ι₀ → ℝ) (W : Matrix ι₀ ι₀ ℂ) :
    let k := reconstructLindbladGKSMatrix F H_op rates W
    let k_sub := reconstructLindbladSubmatrix W rates
    let G : H →ₗ[ℂ] H :=
      -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, k_sub α β • (star (F (some β)) ∘ₗ F (some α)))
    let G_tilde : H →ₗ[ℂ] H := G - (k none none / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H)
    G_tilde - Complex.I • H_op =
        ∑ α : ι₀, (k (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) • F (some α) ∧
      lindbladHamiltonian F k = H_op := by
  intro k k_sub G G_tilde
  have := hF.nontrivial
  have hsqrt_ne : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)).ne'
  have htr_tilde : G_tilde.trace ℂ H = 0 := trace_reconstruct_tildeG_eq_zero hF rates W
  have htr_aux : (G_tilde - Complex.I • H_op).trace ℂ H = 0 := by
    rw [map_sub, map_smul, htr_tilde, hH_tr, smul_zero, sub_zero]
  have hexp : G_tilde - Complex.I • H_op = lindbladAuxF F k := by
    rw [lindbladAuxF_def]
    conv_lhs => rw [← hs_sum_repr_traceless hF htr_aux]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    dsimp only [k, G_tilde, G, k_sub]
    rw [reconstructLindbladGKSMatrix_def]
    simp only [Matrix.of_apply]
    exact (mul_div_cancel_left₀ _ hsqrt_ne).symm
  have hk_sub := isHermitian_reconstructLindbladSubmatrix W rates
  have hG_sa : IsSelfAdjoint G := by
    dsimp only [G]
    rw [IsSelfAdjoint, star_neg, star_smul, star_sum]
    simp_rw [star_sum, star_smul]
    have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [h2, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hkαβ : star (k_sub α β) = k_sub β α := by
      simpa using congrArg (fun M : Matrix ι₀ ι₀ ℂ ↦ M β α) hk_sub.eq
    change star (k_sub α β) • star (star (F (some β)) * F (some α)) =
      k_sub β α • (star (F (some α)) * F (some β))
    rw [hkαβ, star_mul, star_star]
  have hGtilde_sa : IsSelfAdjoint G_tilde := by
    refine hG_sa.sub ?_
    have hk00 : star (k none none) = k none none := by
      have hk := (isHermitian_and_trace_reconstructLindbladGKSMatrix F H_op rates W).1
      simpa using congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M none none) hk.eq
    rw [IsSelfAdjoint, star_smul, star_one, star_div₀, hk00]
    simp
  refine ⟨hexp.trans (lindbladAuxF_def F k), ?_⟩
  rw [lindbladHamiltonian_def, ← hexp, star_sub, hGtilde_sa.star_eq, star_smul, hH.star_eq]
  refine LinearMap.ext fun v ↦ ?_
  simp only [Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply]
  have hsub : G_tilde v - Complex.I • H_op v - (G_tilde v + Complex.I • H_op v) =
      ((-2 * Complex.I) : ℂ) • H_op v := by module
  rw [hsub, smul_smul]
  have hc : Complex.I * 2⁻¹ * (-2 * Complex.I) = (1 : ℂ) := by
    calc Complex.I * 2⁻¹ * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp [Complex.I_mul_I]
  rw [hc, one_smul]

/-- For any self-adjoint Hamiltonian $H$, real rates, and traceless Hilbert–Schmidt orthonormal
family $A$, `reconstructLindbladGKSMatrix F H rates W` is the GKS matrix of
`lindbladDiagOp H rates A` in the adapted basis $F$. -/
theorem lindbladDiagOp_eq_sum_reconstructLindbladGKSMatrix {ι₀ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) {H_op : H →ₗ[ℂ] H} (hH : IsSelfAdjoint H_op)
    (rates : ι₀ → ℝ) {A : ι₀ → H →ₗ[ℂ] H} (hA_on : IsHSOrthonormal A)
    (hA_tr : ∀ α, (A α).trace ℂ H = 0) :
    let W := (tracelessBasisUnitary hF hA_on hA_tr : Matrix ι₀ ι₀ ℂ)
    let k := reconstructLindbladGKSMatrix F H_op rates W
    gksMatrix F (lindbladDiagOp H_op rates A) = k ∧
      ∀ ρ, lindbladDiagOp H_op rates A ρ =
        ∑ a : Option ι₀, ∑ b : Option ι₀, k a b • (F a ∘ₗ ρ ∘ₗ star (F b)) := by
  intro W k
  have := hF.nontrivial
  let N := Module.finrank ℂ H
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let H0 : H →ₗ[ℂ] H := H_op - (H_op.trace ℂ H / (N : ℂ)) • (1 : H →ₗ[ℂ] H)
  have hH0_sa : IsSelfAdjoint H0 := by
    refine hH.sub ?_
    have htr_conj : star (H_op.trace ℂ H) = H_op.trace ℂ H := by
      rw [← hsInner_one_right, hsInner_def, hH.star_eq, Module.End.one_eq_id, LinearMap.comp_id]
    rw [IsSelfAdjoint, star_smul, star_one, star_div₀, htr_conj]
    simp [N]
  have hH0_tr : H0.trace ℂ H = 0 := by
    dsimp only [H0]
    rw [map_sub, map_smul, Module.End.one_eq_id, LinearMap.trace_id, smul_eq_mul]
    change H_op.trace ℂ H - H_op.trace ℂ H / (N : ℂ) * (N : ℂ) = 0
    rw [div_mul_cancel₀ _ hN0, sub_self]
  have hk_eq : reconstructLindbladGKSMatrix F H0 rates W = k := by
    ext a b
    rcases a with _ | α <;> rcases b with _ | β
    · rfl
    · simp only [k, reconstructLindbladGKSMatrix_def, Matrix.of_apply, H0]
      have h1 : hsInner (F (some β)) (1 : H →ₗ[ℂ] H) = 0 := by
        rw [hsInner_one_right, trace_adapted_some_eq_zero hF β, star_zero]
      congr 2
      rw [smul_sub, sub_sub_eq_add_sub, hsInner_sub_right, hsInner_add_right, hsInner_smul_right,
        hsInner_smul_right, h1, mul_zero, mul_zero, add_zero, ← hsInner_sub_right]
    · simp only [k, reconstructLindbladGKSMatrix_def, Matrix.of_apply, H0]
      have h1 : hsInner (F (some α)) (1 : H →ₗ[ℂ] H) = 0 := by
        rw [hsInner_one_right, trace_adapted_some_eq_zero hF α, star_zero]
      congr 1
      rw [smul_sub, sub_sub_eq_add_sub, hsInner_sub_right, hsInner_add_right, hsInner_smul_right,
        hsInner_smul_right, h1, mul_zero, mul_zero, add_zero, ← hsInner_sub_right]
    · rfl
  have hexp := expandF_reconstructLindbladGKSMatrix hF hH0_sa hH0_tr rates W
  rw [hk_eq] at hexp
  let ℰ := (gksEquiv hF.1).symm k
  have hgksℰ : gksMatrix F ℰ = k := by
    rw [← gksEquiv_apply hF.1 ℰ]
    exact (gksEquiv hF.1).apply_symm_apply k
  have hk_props := isHermitian_and_trace_reconstructLindbladGKSMatrix F H_op rates W
  have hHPℰ : IsHermiticityPreserving ℰ :=
    (isHermiticityPreserving_iff_isHermitian_gksMatrix hF.1 ℰ).mpr (hgksℰ ▸ hk_props.1)
  have hG_eq : lindbladOpG F k =
      -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, reconstructLindbladSubmatrix W rates α β •
        (star (F (some β)) ∘ₗ F (some α))) := by
    let G : H →ₗ[ℂ] H :=
      -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, reconstructLindbladSubmatrix W rates α β •
        (star (F (some β)) ∘ₗ F (some α)))
    let G_tilde : H →ₗ[ℂ] H := G - (k none none / (2 * (N : ℂ))) • (1 : H →ₗ[ℂ] H)
    have haux : lindbladAuxF F k = G_tilde - Complex.I • H0 := by
      rw [lindbladAuxF_def]
      exact hexp.1.symm
    have htilde : lindbladTildeG F k = G_tilde := by
      obtain ⟨_, _, hcd⟩ := lindbladCartesian_decomp F k
      rw [hexp.2] at hcd
      exact sub_left_inj.mp (hcd.symm.trans haux)
    rw [lindbladOpG_def, htilde]
    exact sub_add_cancel G _
  have hA_eq : A = fun γ ↦ ∑ α : ι₀, W α γ • F (some α) := by
    funext γ
    exact (hs_sum_repr_traceless hF (hA_tr γ)).symm
  have hsum_eq (ρ : H →ₗ[ℂ] H) :
      lindbladDiagOp H_op rates A ρ =
        ∑ a : Option ι₀, ∑ b : Option ι₀, k a b • (F a ∘ₗ ρ ∘ₗ star (F b)) := by
    have hℰρ := apply_eq_commutator_add_anticommutator_add_sum hF hHPℰ ρ
    dsimp only at hℰρ
    rw [hgksℰ, hexp.2, hG_eq] at hℰρ
    have hℰ_eval : ℰ ρ = ∑ a : Option ι₀, ∑ b : Option ι₀, k a b • (F a ∘ₗ ρ ∘ₗ star (F b)) :=
      gksEquiv_symm_apply hF.1 k ρ
    rw [hℰ_eval] at hℰρ
    rw [hℰρ, hA_eq,
      lindbladDiagOp_eq_nondiag_of_submatrix (fun α ↦ F (some α)) H_op W rates ρ]
    have hcommH : H_op ∘ₗ ρ - ρ ∘ₗ H_op = H0 ∘ₗ ρ - ρ ∘ₗ H0 := by
      dsimp only [H0]
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        Module.End.one_eq_id, LinearMap.id_apply, map_sub, map_smul]
      abel
    rw [hcommH, add_assoc]
    congr 1
    have hsub_k (α β : ι₀) : k (some α) (some β) = reconstructLindbladSubmatrix W rates α β := by
      simpa [k] using congrArg (fun M : Matrix ι₀ ι₀ ℂ ↦ M α β) hk_props.2.2
    simp_rw [hsub_k]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.sum_apply, map_neg, map_smul, map_sum, Finset.smul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by module
  exact ⟨(gksMatrix_eq_iff hF.1 _ k).mpr hsum_eq, hsum_eq⟩

/-- Transformation of a diagonal Lindblad generator to an arbitrary Hilbert–Schmidt orthonormal
basis $G$ of $L(\mathcal{H})$ via unitary conjugation of the reconstructed GKS matrix. -/
theorem gksMatrix_lindbladDiagOp_arbitrary_basis {ι₀ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] {F G : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hG : IsHSOrthonormalBasis G) {H_op : H →ₗ[ℂ] H} (hH : IsSelfAdjoint H_op)
    (rates : ι₀ → ℝ) {A : ι₀ → H →ₗ[ℂ] H} (hA_on : IsHSOrthonormal A)
    (hA_tr : ∀ α, (A α).trace ℂ H = 0) :
    let W := (tracelessBasisUnitary hF hA_on hA_tr : Matrix ι₀ ι₀ ℂ)
    let U := (unitaryChangeOfBasis hF.1 hG : Matrix (Option ι₀) (Option ι₀) ℂ)
    Uᵀ ∈ Matrix.unitaryGroup (Option ι₀) ℂ ∧
      gksMatrix G (lindbladDiagOp H_op rates A) =
        Uᵀ * reconstructLindbladGKSMatrix F H_op rates W * Uᵀᴴ ∧
      (gksMatrix G (lindbladDiagOp H_op rates A)).IsHermitian ∧
      (gksMatrix G (lindbladDiagOp H_op rates A)).trace = 0 ∧
      ∀ ρ, lindbladDiagOp H_op rates A ρ =
        ∑ a : Option ι₀, ∑ b : Option ι₀,
          gksMatrix G (lindbladDiagOp H_op rates A) a b • (G a ∘ₗ ρ ∘ₗ star (G b)) := by
  intro W U
  have hcov := gksMatrix_change_of_basis hG (unitaryChangeOfBasis hF.1 hG)
    (fun a ↦ (sum_unitaryChangeOfBasis_smul hF.1 hG a).symm) (lindbladDiagOp H_op rates A)
  have hrec := lindbladDiagOp_eq_sum_reconstructLindbladGKSMatrix hF hH rates hA_on hA_tr
  have hk_props := isHermitian_and_trace_reconstructLindbladGKSMatrix F H_op rates W
  have hgG : gksMatrix G (lindbladDiagOp H_op rates A) =
      Uᵀ * reconstructLindbladGKSMatrix F H_op rates W * Uᵀᴴ := by
    simpa [U, hrec.1] using hcov.2
  have hHG : (gksMatrix G (lindbladDiagOp H_op rates A)).IsHermitian :=
    (isHermiticityPreserving_iff_isHermitian_gksMatrix hG _).mp
      (isHermiticityPreserving_lindbladDiagOp hH rates A)
  have htrG : (gksMatrix G (lindbladDiagOp H_op rates A)).trace = 0 := by
    rw [hgG, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hUunit : Uᵀᴴ * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hcov.1
    rw [hUunit, Matrix.one_mul, hk_props.2.1]
  exact ⟨hcov.1, hgG, hHG, htrG, eq_sum_gksMatrix hG (lindbladDiagOp H_op rates A)⟩

/-- On a nontrivial finite-dimensional complex Hilbert space $\mathcal{H}$ with
$|\iota_0| + 1 = (\dim \mathcal{H})^2$, a linear superoperator $\mathcal{K}$ is
Hermiticity-preserving and trace-annihilating if and only if it admits a diagonal Lindblad
representation $\mathcal{K} = \mathcal{L}_{H, \gamma, A}$ with a traceless self-adjoint Hamiltonian
$H$, real rates $\gamma$, and a traceless Hilbert–Schmidt orthonormal family $A$. -/
theorem isHermiticityPreserving_and_isTraceAnnihilatingOp_iff_exists_lindbladDiagOp
    [Nontrivial H] {ι₀ : Type*} [Fintype ι₀] (hcard : Fintype.card ι₀ + 1 = Module.finrank ℂ H ^ 2)
    (𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsHermiticityPreserving 𝒦 ∧ IsTraceAnnihilatingOp 𝒦 ↔
      ∃ (H_op : H →ₗ[ℂ] H) (rates : ι₀ → ℝ) (A : ι₀ → H →ₗ[ℂ] H),
        IsSelfAdjoint H_op ∧ H_op.trace ℂ H = 0 ∧
          IsHSOrthonormal A ∧ (∀ α, (A α).trace ℂ H = 0) ∧
          𝒦 = lindbladDiagOp H_op rates A := by
  classical
  constructor
  · rintro ⟨hHP, hTA⟩
    obtain ⟨F0, hF0⟩ := exists_isAdaptedHSOrthonormalBasis (H := H)
    have hcard0 : Fintype.card ι₀ = Fintype.card (Fin (Module.finrank ℂ H ^ 2 - 1)) := by
      rw [Fintype.card_fin]
      omega
    let σ : ι₀ ≃ Fin (Module.finrank ℂ H ^ 2 - 1) := Fintype.equivOfCardEq hcard0
    let F : Option ι₀ → H →ₗ[ℂ] H := F0 ∘ Equiv.optionCongr σ
    have hF : IsAdaptedHSOrthonormalBasis F := by
      refine ⟨(isHSOrthonormalBasis_iff_card F).mpr
        ⟨(isHSOrthonormal_iff_ite F).mpr fun a b ↦ ?_, ?_⟩, hF0.2⟩
      · rcases a with _ | α <;> rcases b with _ | β <;>
          simp [F, (isHSOrthonormal_iff_ite F0).mp hF0.1.1, σ.injective.eq_iff]
      · simpa [Fintype.card_option] using hcard
    obtain ⟨_, hAtr, hAon, _, h𝒦⟩ := eq_lindbladDiagOp_spectral hF hHP hTA
    exact ⟨lindbladHamiltonian F (gksMatrix F 𝒦), _, _,
      (lindbladCartesian_decomp F (gksMatrix F 𝒦)).2.1,
      trace_lindbladHamiltonian_eq_zero hF (gksMatrix F 𝒦), hAon, hAtr, h𝒦⟩
  · rintro ⟨H_op, rates, A, hH, _, _, _, rfl⟩
    exact ⟨isHermiticityPreserving_lindbladDiagOp hH rates A,
      isTraceAnnihilatingOp_lindbladDiagOp H_op rates A⟩

end SpectralAndLindbladEquivalence

/-! ### 2. Non-vacuity witnesses on $N = 2$ -/

section NonVacuityWitnesses

/-- Concrete $N = 2$ bipartite open-system witness on
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)` using the swap unitary $U \ne 1$,
showing that `openSystemEvolutionOp U ρE` is completely positive, trace-preserving, and
nontrivial on density states. -/
theorem openSystemEvolutionOp_n2_witness :
    let H2 := EuclideanSpace ℂ (Fin 2)
    let e2 := EuclideanSpace.basisFun (Fin 2) ℂ
    let U : (H2 ⊗[ℂ] H2) →ₗ[ℂ] (H2 ⊗[ℂ] H2) := (TensorProduct.comm ℂ H2 H2).toLinearMap
    let ρE : H2 →ₗ[ℂ] H2 := matrixUnitOp e2 0 0
    let ρ₀ : H2 →ₗ[ℂ] H2 := matrixUnitOp e2 1 1
    IsUnitaryOp U ∧ U ≠ 1 ∧ IsDensityOp ρE ∧ IsDensityOp ρ₀ ∧
      IsCompletelyPositive (openSystemEvolutionOp U ρE) ∧
      IsTracePreservingOp (openSystemEvolutionOp U ρE) ∧
      openSystemEvolutionOp U ρE ρ₀ = ρE ∧
      openSystemEvolutionOp U ρE ≠ LinearMap.id := by
  intro H2 e2 U ρE ρ₀
  have hU_self : U ∘ₗ U = 1 := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp [U, Module.End.one_eq_id]
  have hU_sa : star U = U := by
    rw [LinearMap.star_eq_adjoint]
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro z₁ z₂
    refine TensorProduct.inductionOn z₁ (fun x₁ y₁ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    refine TensorProduct.inductionOn z₂ (fun x₂ y₂ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    simp [U, TensorProduct.inner_tmul, mul_comm]
  have hU : IsUnitaryOp U := by
    rw [isUnitaryOp_iff, hU_sa]
    exact ⟨hU_self, hU_self⟩
  have hU_ne : U ≠ 1 := by
    intro heq
    have h01 := congrArg (fun T : (H2 ⊗[ℂ] H2) →ₗ[ℂ] (H2 ⊗[ℂ] H2) ↦
      ⟪e2 1 ⊗ₜ[ℂ] e2 0, T (e2 0 ⊗ₜ[ℂ] e2 1)⟫_ℂ) heq
    simp [U, Module.End.one_eq_id, TensorProduct.inner_tmul, e2.inner_eq_ite] at h01
  have hdens (i : Fin 2) : IsDensityOp (matrixUnitOp e2 i i) := by
    rw [isDensityOp_iff, ← posSemidef_opToMatrix_iff e2, ← trace_opToMatrix e2,
      opToMatrix_matrixUnitOp]
    have hdiag : (Matrix.single i i (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal fun j ↦ if j = i then 1 else 0 := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases h : j = i <;> simp [h]
    · fin_cases i <;> simp [Matrix.trace]
  have hρE : IsDensityOp ρE := hdens 0
  have hρ₀ : IsDensityOp ρ₀ := hdens 1
  have hprops := openSystemEvolutionOp_properties_of_isDensityOp isHSOrthonormalBasis_pauliOpONB
    hU hρE
  have hswap_map : U ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star U = TensorProduct.map ρE ρ₀ := by
    rw [hU_sa]
    refine TensorProduct.ext' fun x y ↦ ?_
    simp [U]
  have heval : openSystemEvolutionOp U ρE ρ₀ = ρE := by
    rw [openSystemEvolutionOp_apply, hswap_map, partialTraceTwo_tensorMap, hρ₀.2, one_smul]
  have hne_id : openSystemEvolutionOp U ρE ≠ LinearMap.id := by
    intro hid
    have h := congrArg (fun ℰ : (H2 →ₗ[ℂ] H2) →ₗ[ℂ] (H2 →ₗ[ℂ] H2) ↦
      opToMatrix e2 (ℰ ρ₀) 0 0) hid
    rw [heval, LinearMap.id_apply] at h
    simp [ρE, ρ₀] at h
  exact ⟨hU, hU_ne, hρE, hρ₀, hprops.1, hprops.2.1, heval, hne_id⟩

/-- Concrete $N = 2$ non-vacuity witness for the time-dependent Lindblad equivalence with a
nonzero Hamiltonian and mixed-sign rates $(1, -1/2, 0)$ (so $\mathcal{K}$ is Hermiticity-preserving
and trace-annihilating, yet not completely positive). -/
theorem lindblad_equivalence_n2_witness :
    let H2 := EuclideanSpace ℂ (Fin 2)
    let F := pauliAdaptedONB
    let H_op : H2 →ₗ[ℂ] H2 := pauliOpONB 3
    let rates : Fin 3 → ℝ := ![1, -(2⁻¹ : ℝ), 0]
    let A : Fin 3 → H2 →ₗ[ℂ] H2 := fun α ↦ F (some α)
    let 𝒦 := lindbladDiagOp H_op rates A
    IsSelfAdjoint H_op ∧
      H_op.trace ℂ H2 = 0 ∧
      IsHSOrthonormal A ∧
      (∀ α, (A α).trace ℂ H2 = 0) ∧
      𝒦 ≠ 0 ∧
      IsHermiticityPreserving 𝒦 ∧
      IsTraceAnnihilatingOp 𝒦 ∧
      ¬ IsCompletelyPositive 𝒦 ∧
      (gksMatrix F 𝒦).IsHermitian ∧
      (gksMatrix F 𝒦).trace = 0 := by
  intro H2 F H_op rates A 𝒦
  have hF := isAdaptedHSOrthonormalBasis_pauliAdaptedONB
  have hFsub := isHSOrthonormal_and_span_adapted_some hF
  have hH_sa : IsSelfAdjoint H_op := isSelfAdjoint_pauliOpONB 3
  have hH_tr : H_op.trace ℂ H2 = 0 := by simpa [H_op] using trace_adapted_some_eq_zero hF 2
  have hA_on : IsHSOrthonormal A := hFsub.1
  have hA_tr (α : Fin 3) : (A α).trace ℂ H2 = 0 := trace_adapted_some_eq_zero hF α
  have hHP : IsHermiticityPreserving 𝒦 := isHermiticityPreserving_lindbladDiagOp hH_sa rates A
  have hTA : IsTraceAnnihilatingOp 𝒦 := isTraceAnnihilatingOp_lindbladDiagOp H_op rates A
  have hW1 : (tracelessBasisUnitary hF hA_on hA_tr : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    ext β α
    rw [tracelessBasisUnitary_apply, (isHSOrthonormal_iff_ite _).mp hFsub.1, Matrix.one_apply]
  have hrec := lindbladDiagOp_eq_sum_reconstructLindbladGKSMatrix hF hH_sa rates hA_on hA_tr
  have hk_props := isHermitian_and_trace_reconstructLindbladGKSMatrix F H_op rates
    (tracelessBasisUnitary hF hA_on hA_tr : Matrix (Fin 3) (Fin 3) ℂ)
  have hk_11 : gksMatrix F 𝒦 (some 1) (some 1) = -(2⁻¹ : ℂ) := by
    rw [hrec.1]
    have hsub := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hk_props.2.2
    simpa [reconstructLindbladSubmatrix_def, hW1, rates] using hsub
  have hnot_cp : ¬ IsCompletelyPositive 𝒦 := by
    rw [isCompletelyPositive_iff_posSemidef_gksMatrix hF.1]
    intro hpsd
    have hdiag_nn := hpsd.diag_nonneg (i := some 1)
    rw [hk_11] at hdiag_nn
    have hre : (0 : ℝ) ≤ (-(2⁻¹ : ℂ)).re := (Complex.nonneg_iff.mp hdiag_nn).1
    norm_num at hre
  have hne0 : 𝒦 ≠ 0 := by
    intro h0
    rw [← gksEquiv_apply hF.1] at hk_11
    rw [h0, map_zero, Matrix.zero_apply] at hk_11
    norm_num at hk_11
  exact ⟨hH_sa, hH_tr, hA_on, hA_tr, hne0, hHP, hTA, hnot_cp,
    hrec.1 ▸ hk_props.1, hrec.1 ▸ hk_props.2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2408_03086
