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

public import Papers.arxiv_2409_01811.Hill
public import Papers.arxiv_2409_01811.LogarithmicStrain

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classical Quadratic Hencky Model and Material Logarithmic Strain

Constitutive analysis of the classical quadratic Hencky hyperelastic model (`\eqref{eq4}`,
`Leblond.tex` lines 600–609, 2321), linking the spatial Hencky energy `W_Hencky(F)` to the
logarithmic energy `\widehat W(log V)`, the symmetric Green–Lagrange strain energy `W_Hencky(E)`,
its principal-strain reduction `\breve W(e)`, the PK2 response `\breve s(e) = \partial \breve W`,
and the Kirchhoff stress `τ = \nabla \widehat W(log V) = 2 μ log V + λ tr(log V) I`. We prove:
- Kirchhoff `CSP ↔ TSTS-M⁺⁺ ↔ 0 < μ ∧ 0 < 2 μ + 3 λ`, Hill's inequality (`\eqref{eq3}`), and
  strict convexity of `\widehat W` on `Sym(3)`;
- volumetric non-monotonicity and failure of weak/strict/strong Cauchy `TSTS-M` and Cauchy `CSP`
  whenever `0 < 2 μ + 3 λ`.

## Main declarations (in `Papers.arxiv_2409_01811`)

- **Material logarithmic strain bridge**: `materialLogStrainSymm`,
  `materialLogStrainSymm_conj_unitary`, `contDiffOn_materialLogStrainSymm`,
  `materialLogStrainSymm_diagonal`, `materialLogStrainSymm_spectralLiftSymm_strainFromLog`,
  `norm_sq_henckyLogStrain_eq_materialLogStrainSymm`,
  `trace_henckyLogStrain_eq_materialLogStrainSymm`.
- **Quadratic Hencky energies & variational stress linkage**: `henckyEnergy`,
  `henckyLogEnergySymm`, `henckyStrainEnergyAux`, `henckyStrainEnergySymm`, `henckyPK2Principal`,
  `henckyEnergy_eq_henckyLogEnergySymm`, `henckyEnergy_eq_henckyStrainEnergySymm`,
  `logEnergyAux_henckyStrainEnergyAux`, `energyOfStrainEigenvalues_henckyStrainEnergySymm`,
  `logStrainEnergySymm_henckyStrainEnergySymm`, `fderiv_henckyStrainEnergyAux_single`,
  `hyperelasticPK2Stress_henckyStrainEnergySymm`, `toMatrix_gradient_henckyLogEnergySymm`,
  `gradient_henckyLogEnergySymm_eq_logKirchhoffAux`, `kirchhoffFromPK2_hencky_eq_henckyLogStrain`,
  `kirchhoffFromPK2_hencky_eq_cfc_log_leftCauchyGreen`,
  `kirchhoffFromPK2_hencky_eq_gradient_logEnergySymm`.
- **Kirchhoff stability, convexity & Cauchy non-monotonicity**:
  `hencky_kirchhoff_isTSTSMPlusPlus_iff`, `hencky_hill_inequality_of_lame`,
  `hencky_satisfiesKirchhoffCSP_iff`, `hencky_hyperelastic_satisfiesKirchhoffCSP_iff`,
  `hencky_logEnergySymm_strictConvexOn`, `hencky_volumetric_nonmonotone`, `hencky_not_isTSTSM`,
  `hencky_not_isTSTSMPlusPlus`, `hencky_not_satisfiesCSP`,
  `hencky_hyperelastic_not_satisfiesCSP`.

## Source correspondence

- `Leblond.tex`, Introduction (`\eqref{eq4}`, lines 600–609) and
  Section 2.3.3 (line 2321).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_01811

open Filter Matrix NormedSpace Topology
open scoped ContDiff Matrix InnerProductSpace Matrix.Norms.Frobenius

section PrivateHelpers

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Symm3 := Matrix.SymmFrobenius (Fin 3)
private abbrev projFin3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma unitary_mul_transpose_hk {Q : Mat3} (hQ : Q ∈ unitaryGroup (Fin 3) ℝ) : Q * Qᵀ = 1 :=
  by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
       mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul_hk {Q : Mat3} (hQ : Q ∈ unitaryGroup (Fin 3) ℝ) : Qᵀ * Q = 1 :=
  by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
       mem_unitaryGroup_iff'.mp hQ

private lemma norm_sq_ofIsSymm_hk {A : Mat3} (hA : A.IsSymm) :
    ‖A‖ ^ 2 = ‖SymmFrobenius.ofIsSymm A hA‖ ^ 2 := by
  have h1 : ‖A‖ ^ 2 = (A * A).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [h1, SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm]

private noncomputable def affineCauchyOfSymm (E : Symm3) : Symm3 :=
  SymmFrobenius.ofIsSymm (1 + (2 : ℝ) • E.toMatrix) (isSymm_one.add (E.isSymm_toMatrix.smul 2))

private lemma affineCauchyOfSymm_eq_add (E : Symm3) :
    affineCauchyOfSymm E = SymmFrobenius.ofIsSymm (1 : Mat3) isSymm_one + (2 : ℝ) • E :=
  SymmFrobenius.toMatrix_injective (by simp [affineCauchyOfSymm])

private lemma affineCauchyOfSymm_mem_pos {E : Symm3}
    (hE : E ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))) :
    affineCauchyOfSymm E ∈ spectralDomain (Fin 3) (Set.Ioi (0 : ℝ)) := by
  let hH := E.isHermitian_toMatrix; let U : Mat3 := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hH.eigenvectorUnitary.prop
  let d : Fin 3 → ℝ := hH.eigenvalues
  have hd : ∀ i, -1 / 2 < d i := mem_spectralDomain_iff_eigenvalues.mp hE
  have hE_sp : E.toMatrix = U * diagonal d * Uᵀ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  have haff_sp : (affineCauchyOfSymm E).toMatrix = U * diagonal (fun i ↦ 1 + 2 * d i) * Uᵀ := by
    simp only [affineCauchyOfSymm, SymmFrobenius.toMatrix_ofIsSymm]
    calc 1 + (2 : ℝ) • E.toMatrix
        = U * (1 : Mat3) * Uᵀ + (2 : ℝ) • (U * diagonal d * Uᵀ) := by
            rw [Matrix.mul_one, unitary_mul_transpose_hk hU, hE_sp]
      _ = U * (1 + (2 : ℝ) • diagonal d) * Uᵀ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ 1 + 2 * d i) * Uᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [mem_spectralDomain, haff_sp]
  have hsp : spectrum ℝ (U * diagonal (fun i ↦ 1 + 2 * d i) * Uᵀ) =
      spectrum ℝ (diagonal (fun i ↦ 1 + 2 * d i)) := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
        (a := diagonal (fun i ↦ 1 + 2 * d i))
  rw [hsp, _root_.spectrum_diagonal]; rintro x ⟨i, rfl⟩
  exact Set.mem_Ioi.mpr (by linarith [hd i])

private lemma cfc_log_conj_unitary_hk {Q : Mat3} (hQ : Q ∈ unitaryGroup (Fin 3) ℝ)
    {M : Mat3} (hM : M.IsSymm) (hspec : spectrum ℝ M ⊆ Set.Ioi (0 : ℝ)) :
    cfc Real.log (Q * M * Qᵀ) = Q * cfc Real.log M * Qᵀ := by
  have hQ_orth : Q ∈ orthogonalGroup (Fin 3) ℝ := hQ
  have hQM_symm : (Q * M * Qᵀ).IsSymm := hM.conjOrthogonal Q
  have hQM_spec : spectrum ℝ (Q * M * Qᵀ) ⊆ Set.Ioi (0 : ℝ) := by
    have hsp : spectrum ℝ (Q * M * Qᵀ) = spectrum ℝ M := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨Q, hQ⟩) (a := M)
    rwa [hsp]
  let fLog : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ Real.log (x i)
  have hf_eq : IsPermEquivariantOn fLog (Set.Ioi (0 : ℝ)) := fun _ _ _ ↦ rfl
  rw [← spectralLift_cfc_eq_on (f := fLog) (S := Set.Ioi (0 : ℝ)) (fun _ _ _ ↦ rfl) hQM_symm
      hQM_spec,
    ← spectralLift_cfc_eq_on (f := fLog) (S := Set.Ioi (0 : ℝ)) (fun _ _ _ ↦ rfl) hM hspec]
  exact spectralLift_conj_orthogonal hf_eq hQ_orth hM hspec

private lemma hasFDerivAt_halfLogCoord (e : Fin 3 → ℝ) (he : ∀ k, -1 / 2 < e k) (k : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * x k))
      ((1 / (1 + 2 * e k)) • projFin3 k) e := by
  have hpos : 0 < 1 + 2 * e k := by linarith [he k]
  have hinner : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 + 2 * x k) ((2 : ℝ) • projFin3 k) e :=
    (((projFin3 k).hasFDerivAt.const_mul 2).const_add 1).congr_fderiv (by
      ext v; simp [projFin3, smul_eq_mul])
  exact (((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt e hinner).const_mul
    (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [projFin3]; field_simp [hpos.ne'])

end PrivateHelpers

/-! ### 1. Material Logarithmic Strain `log U = (1/2) log (I + 2 E)` -/

section MaterialLogStrain

/-- Material logarithmic strain tensor `log U = (1 / 2) log(I + 2 E)` on symmetric strain tensors
`E` (`Leblond.tex` Appendix `\label{appendixnotation}`, L3641–3643). -/
noncomputable def materialLogStrainSymm (E : Matrix.SymmFrobenius (Fin 3)) :
    Matrix.SymmFrobenius (Fin 3) :=
  (1 / 2 : ℝ) • cfcLogSymm (Matrix.SymmFrobenius.ofIsSymm (1 + (2 : ℝ) • E.toMatrix)
    (Matrix.isSymm_one.add (E.isSymm_toMatrix.smul 2)))

theorem materialLogStrainSymm_def (E : Matrix.SymmFrobenius (Fin 3)) :
    materialLogStrainSymm E =
      (1 / 2 : ℝ) • cfcLogSymm (Matrix.SymmFrobenius.ofIsSymm (1 + (2 : ℝ) • E.toMatrix)
        (Matrix.isSymm_one.add (E.isSymm_toMatrix.smul 2))) := by rfl

/-- Orthogonal equivariance of `materialLogStrainSymm` on `E > -(1/2) I`. -/
theorem materialLogStrainSymm_conj_unitary {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin 3) ℝ) {E : Matrix.SymmFrobenius (Fin 3)}
    (hE : E ∈ Matrix.spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))) :
    materialLogStrainSymm (Matrix.SymmFrobenius.ofIsSymm (Q * E.toMatrix * Qᵀ)
        (E.isSymm_toMatrix.conjOrthogonal Q)) =
      Matrix.SymmFrobenius.ofIsSymm (Q * (materialLogStrainSymm E).toMatrix * Qᵀ)
        ((materialLogStrainSymm E).isSymm_toMatrix.conjOrthogonal Q) := by
  apply SymmFrobenius.toMatrix_injective
  have h1Q : 1 + (2 : ℝ) • (Q * E.toMatrix * Qᵀ) = Q * (1 + (2 : ℝ) • E.toMatrix) * Qᵀ := by
    calc 1 + (2 : ℝ) • (Q * E.toMatrix * Qᵀ)
        = Q * (1 : Mat3) * Qᵀ + (2 : ℝ) • (Q * E.toMatrix * Qᵀ) := by
            rw [Matrix.mul_one, unitary_mul_transpose_hk hQ]
      _ = Q * (1 + (2 : ℝ) • E.toMatrix) * Qᵀ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]
  have hM_spec : spectrum ℝ (1 + (2 : ℝ) • E.toMatrix) ⊆ Set.Ioi (0 : ℝ) := by
    simpa [affineCauchyOfSymm] using mem_spectralDomain.mp (affineCauchyOfSymm_mem_pos hE)
  simp only [materialLogStrainSymm_def, map_smul, toMatrix_cfcLogSymm,
    SymmFrobenius.toMatrix_ofIsSymm]
  rw [h1Q, cfc_log_conj_unitary_hk hQ (isSymm_one.add (E.isSymm_toMatrix.smul 2)) hM_spec,
    ← Matrix.smul_mul, ← Matrix.mul_smul]

/-- Smoothness (`ContDiffOn ℝ k`) of `materialLogStrainSymm` on `E > -(1/2) I`. -/
theorem contDiffOn_materialLogStrainSymm {k : ℕ∞ω} :
    ContDiffOn ℝ k materialLogStrainSymm
      (Matrix.spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))) := by
  have haff_cd : ContDiff ℝ k affineCauchyOfSymm := by
    rw [show affineCauchyOfSymm = fun E : Symm3 ↦
        SymmFrobenius.ofIsSymm (1 : Mat3) isSymm_one +
          ((2 : ℝ) • ContinuousLinearMap.id ℝ Symm3) E from
      funext affineCauchyOfSymm_eq_add]
    exact contDiff_const.add ((2 : ℝ) • ContinuousLinearMap.id ℝ Symm3).contDiff
  have hlog : ContDiffOn ℝ k cfcLogSymm (spectralDomain (Fin 3) (Set.Ioi (0 : ℝ))) := by
    have hfun : cfcLogSymm = fun P : Symm3 ↦ SymmFrobenius.ofIsSymm (cfc Real.log P.toMatrix)
        (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log P.toMatrix)).isSymm :=
      funext fun P ↦ SymmFrobenius.toMatrix_injective (toMatrix_cfcLogSymm P)
    rw [hfun]; exact contDiffOn_cfcLogSymm
  have hcomp := (contDiffOn_const (c := (1 / 2 : ℝ))).smul
    (hlog.comp haff_cd.contDiffOn fun _ hE ↦ affineCauchyOfSymm_mem_pos hE)
  exact hcomp.congr fun x _ ↦ by
    change (1 / 2 : ℝ) • cfcLogSymm (affineCauchyOfSymm x) = materialLogStrainSymm x
    rfl

/-- Evaluation of `materialLogStrainSymm` on diagonal strains `e > -1/2`. -/
theorem materialLogStrainSymm_diagonal {e : Fin 3 → ℝ} (he : ∀ i, -1 / 2 < e i) :
    (materialLogStrainSymm (Matrix.SymmFrobenius.ofIsSymm (diagonal e)
        (isSymm_diagonal e))).toMatrix =
      diagonal fun i ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * e i) := by
  have h1d : (1 : Mat3) + (2 : ℝ) • diagonal e = diagonal (fun i ↦ 1 + 2 * e i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspec : spectrum ℝ (diagonal (fun i ↦ 1 + 2 * e i)) ⊆ Set.Ioi (0 : ℝ) := by
    rw [_root_.spectrum_diagonal]; rintro x ⟨i, rfl⟩; exact Set.mem_Ioi.mpr (by linarith [he i])
  simp only [materialLogStrainSymm_def, map_smul, toMatrix_cfcLogSymm,
    SymmFrobenius.toMatrix_ofIsSymm]
  rw [h1d, ← spectralLift_cfc_eq_on (f := fun x i ↦ Real.log (x i)) (S := Set.Ioi (0 : ℝ))
      (fun _ _ _ ↦ rfl) (isSymm_diagonal _) hspec,
    spectralLift_diagonal (S := Set.Ioi (0 : ℝ)) (fun _ _ _ ↦ rfl)
      (fun i ↦ Set.mem_Ioi.mpr (by linarith [he i]))]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Left inverse identity: `materialLogStrainSymm (spectralLiftSymm strainFromLog H) = H`. -/
theorem materialLogStrainSymm_spectralLiftSymm_strainFromLog (H : Matrix.SymmFrobenius (Fin 3)) :
    materialLogStrainSymm (Matrix.spectralLiftSymm strainFromLog H) = H := by
  apply SymmFrobenius.toMatrix_injective
  let hH := H.isHermitian_toMatrix; let U : Mat3 := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hH.eigenvectorUnitary.prop
  let z : Fin 3 → ℝ := hH.eigenvalues
  have hH_sp : H.toMatrix = U * diagonal z * Uᵀ := by
    simpa only [U, z, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  have hE_sp : (spectralLiftSymm strainFromLog H).toMatrix =
      U * diagonal (strainFromLog z) * Uᵀ := by
    rw [toMatrix_spectralLiftSymm]
    exact spectralLift_eq_orthogonal_conj (fun σ y _ ↦ strainFromLog_comp_perm y σ) hU hH_sp
      (fun _ ↦ Set.mem_univ _)
  have haff : (1 : Mat3) + (2 : ℝ) • (spectralLiftSymm strainFromLog H).toMatrix =
      U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ := by
    rw [hE_sp]
    calc 1 + (2 : ℝ) • (U * diagonal (strainFromLog z) * Uᵀ)
        = U * (1 : Mat3) * Uᵀ + (2 : ℝ) • (U * diagonal (strainFromLog z) * Uᵀ) := by
            rw [Matrix.mul_one, unitary_mul_transpose_hk hU]
      _ = U * (1 + (2 : ℝ) • diagonal (strainFromLog z)) * Uᵀ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, strainFromLog_apply]
  have hsp_pos : spectrum ℝ (diagonal (fun i ↦ Real.exp (2 * z i))) ⊆ Set.Ioi (0 : ℝ) := by
    rw [_root_.spectrum_diagonal]; rintro x ⟨i, rfl⟩; exact Real.exp_pos _
  have hU_sp : spectrum ℝ (U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ) =
      spectrum ℝ (diagonal (fun i ↦ Real.exp (2 * z i))) := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
        (a := diagonal (fun i ↦ Real.exp (2 * z i)))
  simp only [materialLogStrainSymm_def, map_smul, toMatrix_cfcLogSymm,
    SymmFrobenius.toMatrix_ofIsSymm]
  rw [haff, ← spectralLift_cfc_eq_on (f := fun x i ↦ Real.log (x i)) (S := Set.Ioi (0 : ℝ))
      (fun _ _ _ ↦ rfl) ((isSymm_diagonal _).conjOrthogonal U) (hU_sp ▸ hsp_pos),
    spectralLift_eq_orthogonal_conj (S := Set.Ioi (0 : ℝ)) (fun _ _ _ ↦ rfl) hU rfl
      (fun i ↦ Set.mem_Ioi.mpr (Real.exp_pos _)),
    ← Matrix.smul_mul, ← Matrix.mul_smul, hH_sp]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Real.log_exp]

private lemma green_log_decomp_hk {G : Mat3} (hG : G.det ≠ 0) :
    ∃ (U : Mat3) (z : Fin 3 → ℝ), U ∈ unitaryGroup (Fin 3) ℝ ∧
      rightCauchyGreen G = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ ∧
      greenStVenant G = U * diagonal (strainFromLog z) * Uᵀ := by
  have hC_pd := posDef_rightCauchyGreen_of_isUnit (isUnit_iff_isUnit_det _ |>.mpr hG.isUnit)
  let hH_C := hC_pd.isHermitian; let U : Mat3 := hH_C.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hH_C.eigenvectorUnitary.prop
  let z : Fin 3 → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.log (hH_C.eigenvalues i)
  have hexp_d : (fun i ↦ Real.exp (2 * z i)) = hH_C.eigenvalues := funext fun i ↦ by
    simp only [z, ← mul_assoc]; norm_num; exact Real.exp_log (hC_pd.eigenvalues_pos i)
  have hC_decomp : rightCauchyGreen G = U * diagonal (fun i ↦ Real.exp (2 * z i)) * Uᵀ := by
    rw [hexp_d]; simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH_C.spectral_theorem
  refine ⟨U, z, hU, hC_decomp, ?_⟩
  rw [greenStVenant_def, ← rightCauchyGreen_def, hC_decomp]
  nth_rw 1 [show (1 : Mat3) = U * 1 * Uᵀ by rw [Matrix.mul_one, unitary_mul_transpose_hk hU]]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, strainFromLog_apply]

private lemma green_log_spectral_match {F : Mat3} (hF : 0 < F.det) :
    ∃ (U Uhat : Mat3) (lam : Fin 3 → ℝ),
      U ∈ unitaryGroup (Fin 3) ℝ ∧ Uhat ∈ unitaryGroup (Fin 3) ℝ ∧ (∀ i, 0 < lam i) ∧
      (materialLogStrainSymm (SymmFrobenius.ofIsSymm (greenStVenant F)
        (isSymm_greenStVenant F))).toMatrix = U * diagonal (fun i ↦ Real.log (lam i)) * Uᵀ ∧
      henckyLogStrain F = Uhat * diagonal (fun i ↦ Real.log (lam i)) * Uhatᵀ := by
  have hC_pd := posDef_rightCauchyGreen_of_isUnit (isUnit_iff_isUnit_det _ |>.mpr hF.ne'.isUnit)
  let hH := hC_pd.isHermitian; let U : Mat3 := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hH.eigenvectorUnitary.prop
  let lam : Fin 3 → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  have hlam : ∀ i, 0 < lam i := fun i ↦ Real.sqrt_pos.mpr (hC_pd.eigenvalues_pos i)
  have hC : rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
    rw [show (fun i ↦ (lam i) ^ 2) = hH.eigenvalues from
      funext fun i ↦ Real.sq_sqrt (hC_pd.eigenvalues_pos i).le]
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  have hpos_spec : spectrum ℝ (rightCauchyGreen F) ⊆ Set.Ioi (0 : ℝ) := by
    rw [hC, show spectrum ℝ (U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ) =
      spectrum ℝ (diagonal (fun i ↦ (lam i) ^ 2)) by
        simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
          Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
            (a := diagonal (fun i ↦ (lam i) ^ 2)), _root_.spectrum_diagonal]
    rintro x ⟨i, rfl⟩; exact sq_pos_of_pos (hlam i)
  refine ⟨U, spatialEigenframe F U lam, lam, hU, spatialEigenframe_mem_unitaryGroup hU hlam hC,
    hlam, ?_, henckyLogStrain_eq_spatialEigenframe_conj hU hlam hC⟩
  simp only [materialLogStrainSymm_def, map_smul, toMatrix_cfcLogSymm,
    SymmFrobenius.toMatrix_ofIsSymm]
  rw [show (1 : Mat3) + (2 : ℝ) • greenStVenant F = rightCauchyGreen F by
      rw [greenStVenant_def, rightCauchyGreen_def]; ext i j; simp,
    ← spectralLift_cfc_eq_on (f := fun x i ↦ Real.log (x i)) (S := Set.Ioi (0 : ℝ))
      (fun _ _ _ ↦ rfl) (isSymm_rightCauchyGreen F) hpos_spec,
    spectralLift_eq_orthogonal_conj (S := Set.Ioi (0 : ℝ)) (fun _ _ _ ↦ rfl) hU hC
      (fun i ↦ Set.mem_Ioi.mpr (sq_pos_of_pos (hlam i))),
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp [Real.log_pow]
  · simp [hij]

/-- Norm-squared equality `‖log V‖² = ‖materialLogStrainSymm (E(F))‖²` for `0 < det F`. -/
theorem norm_sq_henckyLogStrain_eq_materialLogStrainSymm {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) :
    ‖henckyLogStrain F‖ ^ 2 =
      ‖materialLogStrainSymm (Matrix.SymmFrobenius.ofIsSymm (Matrix.greenStVenant F)
        (Matrix.isSymm_greenStVenant F))‖ ^ 2 := by
  obtain ⟨U, Uhat, lam, hU, hUhat, _, hMat, hSpat⟩ := green_log_spectral_match hF
  have htr_eq (Q : Mat3) (hQ : Q ∈ unitaryGroup (Fin 3) ℝ) (d : Fin 3 → ℝ) :
      ((Q * diagonal d * Qᵀ) * (Q * diagonal d * Qᵀ)).trace =
        (diagonal d * diagonal d).trace := by
    calc ((Q * diagonal d * Qᵀ) * (Q * diagonal d * Qᵀ)).trace
        = (Q * diagonal d * (Qᵀ * Q) * diagonal d * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (diagonal d * diagonal d) * Qᵀ).trace := by
          rw [unitary_transpose_mul_hk hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (diagonal d * diagonal d).trace := by
          rw [trace_mul_cycle, unitary_transpose_mul_hk hQ, Matrix.one_mul]
  rw [norm_sq_ofIsSymm_hk (isSymm_henckyLogStrain F), SymmFrobenius.norm_sq_eq_trace_sq,
    SymmFrobenius.toMatrix_ofIsSymm, SymmFrobenius.norm_sq_eq_trace_sq, hSpat, hMat,
    htr_eq Uhat hUhat, htr_eq U hU]

/-- Trace equality `tr(log V) = tr(materialLogStrainSymm (E(F)))` for `0 < det F`. -/
theorem trace_henckyLogStrain_eq_materialLogStrainSymm {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) :
    (henckyLogStrain F).trace =
      (materialLogStrainSymm (Matrix.SymmFrobenius.ofIsSymm (Matrix.greenStVenant F)
        (Matrix.isSymm_greenStVenant F))).toMatrix.trace := by
  obtain ⟨U, Uhat, lam, hU, hUhat, _, hMat, hSpat⟩ := green_log_spectral_match hF
  rw [hSpat, hMat, trace_mul_cycle, unitary_transpose_mul_hk hUhat, Matrix.one_mul,
    trace_mul_cycle, unitary_transpose_mul_hk hU, Matrix.one_mul]

end MaterialLogStrain

/-! ### 2. Classical Quadratic Hencky Model (`\eqref{eq4}`, L602–608, L2321) -/

section QuadraticHencky

/-- Classical quadratic Hencky energy `W_Hencky(F) = μ ‖log V‖² + (λ / 2) tr(log V)²` (`L604`). -/
noncomputable def henckyEnergy (mu lam : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  mu * ‖henckyLogStrain F‖ ^ 2 + (lam / 2) * (henckyLogStrain F).trace ^ 2

theorem henckyEnergy_def (mu lam : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : henckyEnergy mu lam F =
    mu * ‖henckyLogStrain F‖ ^ 2 + (lam / 2) * (henckyLogStrain F).trace ^ 2 := by rfl

/-- Logarithmic strain-space quadratic Hencky energy `\widehat W(H) = μ ‖H‖² + (λ / 2) tr(H)²`. -/
noncomputable def henckyLogEnergySymm (mu lam : ℝ) (H : Matrix.SymmFrobenius (Fin 3)) : ℝ :=
  mu * ‖H‖ ^ 2 + (lam / 2) * H.toMatrix.trace ^ 2

theorem henckyLogEnergySymm_def (mu lam : ℝ) (H : Matrix.SymmFrobenius (Fin 3)) :
    henckyLogEnergySymm mu lam H = mu * ‖H‖ ^ 2 + (lam / 2) * H.toMatrix.trace ^ 2 := by rfl

/-- Principal Green–Lagrange strain energy `\breve W(e)` of the quadratic Hencky model. -/
noncomputable def henckyStrainEnergyAux (mu lam : ℝ) (e : Fin 3 → ℝ) : ℝ :=
  mu * ∑ i : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) ^ 2 +
    (lam / 2) * (∑ i : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e i)) ^ 2

theorem henckyStrainEnergyAux_def (mu lam : ℝ) (e : Fin 3 → ℝ) : henckyStrainEnergyAux mu lam e =
    mu * ∑ i : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) ^ 2 +
      (lam / 2) * (∑ i : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e i)) ^ 2 := by rfl

/-- Green–Lagrange strain energy `W_Hencky(E) = \widehat W((1/2) log(I + 2 E))` on `Sym(3)`. -/
noncomputable def henckyStrainEnergySymm (mu lam : ℝ) (E : Matrix.SymmFrobenius (Fin 3)) : ℝ :=
  henckyLogEnergySymm mu lam (materialLogStrainSymm E)

theorem henckyStrainEnergySymm_def (mu lam : ℝ) (E : Matrix.SymmFrobenius (Fin 3)) :
    henckyStrainEnergySymm mu lam E = henckyLogEnergySymm mu lam (materialLogStrainSymm E) := by
  rfl

/-- Principal PK2 response `\breve s(e)` of the classical quadratic Hencky model. -/
noncomputable def henckyPK2Principal (mu lam : ℝ) (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (1 / (1 + 2 * e i)) * (2 * mu * ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) +
    lam * ∑ k : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e k))

theorem henckyPK2Principal_def (mu lam : ℝ) (e : Fin 3 → ℝ) : henckyPK2Principal mu lam e =
    fun i ↦ (1 / (1 + 2 * e i)) * (2 * mu * ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) +
      lam * ∑ k : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e k)) := by rfl

@[simp, grind =] theorem henckyPK2Principal_apply (mu lam : ℝ) (e : Fin 3 → ℝ) (i : Fin 3) :
    henckyPK2Principal mu lam e i = (1 / (1 + 2 * e i)) *
      (2 * mu * ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) +
        lam * ∑ k : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e k)) := by rfl

theorem isPermEquivariantOn_henckyPK2Principal (mu lam : ℝ) :
    Matrix.IsPermEquivariantOn (henckyPK2Principal mu lam) (Set.Ioi (-1 / 2 : ℝ)) :=
  fun σ e _ ↦ funext fun i ↦ by
    have hsum := Equiv.sum_comp σ fun k ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * e k)
    simp only [henckyPK2Principal_apply, Function.comp_apply, hsum]

theorem contDiffOn_henckyPK2Principal (mu lam : ℝ) :
    ContDiffOn ℝ 1 (henckyPK2Principal mu lam) {x | ∀ i, -1 / 2 < x i} := by
  have hlog (k : Fin 3) : ContDiffOn ℝ 1 (fun e : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * e k))
      {x | ∀ i, -1 / 2 < x i} :=
    contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_const.mul
      (projFin3 k).contDiff.contDiffOn)).log fun e he ↦ by
        have hk : -1 / 2 < e k := he k; dsimp [projFin3]; linarith)
  rw [contDiffOn_pi]; intro i
  refine (contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul
      (projFin3 i).contDiff.contDiffOn)) fun e he ↦ by
        have hi : -1 / 2 < e i := he i; dsimp [projFin3]; linarith).mul ?_
  exact (contDiffOn_const.mul (hlog i)).add (contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ hlog k))

/-- Spatial/logarithmic energy match `W_Hencky(F) = \widehat W(log V)`. -/
theorem henckyEnergy_eq_henckyLogEnergySymm (mu lam : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    henckyEnergy mu lam F = henckyLogEnergySymm mu lam
      (Matrix.SymmFrobenius.ofIsSymm (henckyLogStrain F) (isSymm_henckyLogStrain F)) := by
  rw [henckyEnergy_def, henckyLogEnergySymm_def, norm_sq_ofIsSymm_hk (isSymm_henckyLogStrain F),
    SymmFrobenius.toMatrix_ofIsSymm]

/-- Deformation-gradient to Green–Lagrange energy match `W_Hencky(F) = W_Hencky(E(F))`. -/
theorem henckyEnergy_eq_henckyStrainEnergySymm (mu lam : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : 0 < F.det) :
    henckyEnergy mu lam F = henckyStrainEnergySymm mu lam
      (Matrix.SymmFrobenius.ofIsSymm (Matrix.greenStVenant F) (Matrix.isSymm_greenStVenant F)) := by
  rw [henckyEnergy_def, henckyStrainEnergySymm_def, henckyLogEnergySymm_def,
    norm_sq_henckyLogStrain_eq_materialLogStrainSymm hF,
    trace_henckyLogStrain_eq_materialLogStrainSymm hF]

/-- Logarithmic principal energy match `\widehat W(z) = μ ∑ z_i² + (λ / 2) (∑ z_i)²`. -/
theorem logEnergyAux_henckyStrainEnergyAux (mu lam : ℝ) (z : Fin 3 → ℝ) :
    logEnergyAux (henckyStrainEnergyAux mu lam) z =
      mu * ∑ i : Fin 3, (z i) ^ 2 + (lam / 2) * (∑ i : Fin 3, z i) ^ 2 := by
  simp only [logEnergyAux_apply, henckyStrainEnergyAux_def, strainFromLog_apply]
  have hhalf (i : Fin 3) : (1 / 2 : ℝ) * Real.log (1 + 2 * ((1 / 2 : ℝ) *
      (Real.exp (2 * z i) - 1))) = z i := by
    rw [show 1 + 2 * ((1 / 2 : ℝ) * (Real.exp (2 * z i) - 1)) = Real.exp (2 * z i) by ring,
      Real.log_exp]; ring
  simp_rw [hhalf]

/-- Reduction of `henckyStrainEnergySymm` to principal Green–Lagrange strains `e > -1/2`. -/
theorem energyOfStrainEigenvalues_henckyStrainEnergySymm (mu lam : ℝ) {e : Fin 3 → ℝ}
    (he : ∀ i, -1 / 2 < e i) :
    energyOfStrainEigenvalues (henckyStrainEnergySymm mu lam) e =
      henckyStrainEnergyAux mu lam e := by
  simp only [energyOfStrainEigenvalues_def, henckyStrainEnergySymm_def, henckyLogEnergySymm_def]
  have hmat := materialLogStrainSymm_diagonal he
  have hnorm : ‖materialLogStrainSymm (SymmFrobenius.ofIsSymm (diagonal e) (isSymm_diagonal e))‖ ^
      2 = ∑ i : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) ^ 2 := by
    rw [SymmFrobenius.norm_sq_eq_sum_sq, hmat]
    simp [Finset.mem_univ, diagonal_apply]
  have htr : (materialLogStrainSymm (SymmFrobenius.ofIsSymm (diagonal e)
      (isSymm_diagonal e))).toMatrix.trace = ∑ i : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e i) := by
    rw [hmat, trace_diagonal]
  rw [hnorm, htr, henckyStrainEnergyAux_def]

/-- Logarithmic-strain energy pullback `logStrainEnergySymm (henckyStrainEnergySymm mu lam) =
`henckyLogEnergySymm mu lam`. -/
theorem logStrainEnergySymm_henckyStrainEnergySymm (mu lam : ℝ)
    (H : Matrix.SymmFrobenius (Fin 3)) :
    logStrainEnergySymm (henckyStrainEnergySymm mu lam) H = henckyLogEnergySymm mu lam H := by
  rw [logStrainEnergySymm_def, henckyStrainEnergySymm_def,
    materialLogStrainSymm_spectralLiftSymm_strainFromLog]

/-- Variational PK2 derivative `\partial \breve W / \partial e_i = \breve s_i` for quadratic
Hencky. -/
theorem fderiv_henckyStrainEnergyAux_single (mu lam : ℝ) {e : Fin 3 → ℝ}
    (he : ∀ k, -1 / 2 < e k) (i : Fin 3) :
    fderiv ℝ (henckyStrainEnergyAux mu lam) e (Pi.single i 1) =
      henckyPK2Principal mu lam e i := by
  let h : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x k ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * x k)
  let dh (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := (1 / (1 + 2 * e k)) • projFin3 k
  have hh (k : Fin 3) : HasFDerivAt (fun x ↦ h x k) (dh k) e := hasFDerivAt_halfLogCoord e he k
  have hterm1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ mu * ∑ k : Fin 3, (h x k) ^ 2)
      (mu • ∑ k : Fin 3, (2 * h e k) • dh k) e := by
    simpa [smul_eq_mul] using (HasFDerivAt.fun_sum fun k _ ↦ (hh k).pow 2).const_mul mu
  have hterm2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (lam / 2) * (∑ k : Fin 3, h x k) ^ 2)
      ((lam / 2) • ((2 * ∑ k : Fin 3, h e k) • ∑ k : Fin 3, dh k)) e := by
    simpa [smul_eq_mul] using
      ((HasFDerivAt.fun_sum fun k _ ↦ hh k).pow 2).const_mul (lam / 2)
  have hsum : HasFDerivAt (henckyStrainEnergyAux mu lam)
      (mu • ∑ k : Fin 3, (2 * h e k) • dh k +
        (lam / 2) • ((2 * ∑ k : Fin 3, h e k) • ∑ k : Fin 3, dh k)) e := by
    have hfun : ((fun x : Fin 3 → ℝ ↦ mu * ∑ k : Fin 3, (h x k) ^ 2) +
        fun x : Fin 3 → ℝ ↦ (lam / 2) * (∑ k : Fin 3, h x k) ^ 2) =
          henckyStrainEnergyAux mu lam :=
      funext fun x ↦ (henckyStrainEnergyAux_def mu lam x).symm
    exact hfun ▸ hterm1.add hterm2
  rw [hsum.fderiv]
  simp only [add_apply, smul_apply, sum_apply, dh, projFin3, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_ite,
    mul_one, mul_zero, henckyPK2Principal_apply]
  change mu * (2 * h e i * (1 / (1 + 2 * e i))) +
      (lam / 2) * (2 * (∑ k : Fin 3, h e k) * (1 / (1 + 2 * e i))) = _
  ring

/-- `SO(3)` invariance of `henckyStrainEnergySymm` on `E > -(1/2) I`. -/
theorem henckyStrainEnergySymm_isSpecialOrthogonalInvariantOn (mu lam : ℝ) :
    ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ Matrix.spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
        henckyStrainEnergySymm mu lam (Matrix.SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
          (A.isSymm_toMatrix.conjOrthogonal Q)) = henckyStrainEnergySymm mu lam A := by
  intro Q hQ A hA
  have hQu : Q ∈ unitaryGroup (Fin 3) ℝ := specialUnitaryGroup_le_unitaryGroup hQ
  simp only [henckyStrainEnergySymm_def, henckyLogEnergySymm_def]
  rw [materialLogStrainSymm_conj_unitary hQu hA]
  set H := materialLogStrainSymm A
  have htr : (SymmFrobenius.ofIsSymm (Q * H.toMatrix * Qᵀ)
      (H.isSymm_toMatrix.conjOrthogonal Q)).toMatrix.trace = H.toMatrix.trace := by
    rw [SymmFrobenius.toMatrix_ofIsSymm, trace_mul_cycle, unitary_transpose_mul_hk hQu,
      Matrix.one_mul]
  have hnorm : ‖SymmFrobenius.ofIsSymm (Q * H.toMatrix * Qᵀ)
      (H.isSymm_toMatrix.conjOrthogonal Q)‖ ^ 2 = ‖H‖ ^ 2 := by
    rw [SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm,
      SymmFrobenius.norm_sq_eq_trace_sq]
    calc ((Q * H.toMatrix * Qᵀ) * (Q * H.toMatrix * Qᵀ)).trace
        = (Q * H.toMatrix * (Qᵀ * Q) * H.toMatrix * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (H.toMatrix * H.toMatrix) * Qᵀ).trace := by
          rw [unitary_transpose_mul_hk hQu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (H.toMatrix * H.toMatrix).trace := by
          rw [trace_mul_cycle, unitary_transpose_mul_hk hQu, Matrix.one_mul]
  rw [hnorm, htr]

/-- Smoothness (`C²`) of `henckyStrainEnergySymm` on `E > -(1/2) I`. -/
theorem contDiffOn_henckyStrainEnergySymm (mu lam : ℝ) :
    ContDiffOn ℝ 2 (henckyStrainEnergySymm mu lam)
      (Matrix.spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))) := by
  let Isymm := SymmFrobenius.ofIsSymm (1 : Mat3) isSymm_one
  have htr : (fun X : Symm3 ↦ X.toMatrix.trace) = ⇑(innerSL ℝ Isymm) := funext fun X ↦ by
    rw [innerSL_apply_apply, SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      one_mul]
  have hlog_cd : ContDiff ℝ 2 (henckyLogEnergySymm mu lam) := by
    rw [show henckyLogEnergySymm mu lam =
        fun H : Symm3 ↦ mu * ‖H‖ ^ 2 + (lam / 2) * (innerSL ℝ Isymm H) ^ 2 from
      funext fun H ↦ by rw [henckyLogEnergySymm_def, ← htr]]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add
      (contDiff_const.mul ((innerSL ℝ Isymm).contDiff.pow 2))
  exact hlog_cd.comp_contDiffOn (contDiffOn_materialLogStrainSymm (k := 2))

/-- Variational stress identity: `hyperelasticPK2Stress (henckyStrainEnergySymm mu lam)` equals
`spectralLift (henckyPK2Principal mu lam)` on all Green–Lagrange strains `E(F)` (`0 < det F`). -/
theorem hyperelasticPK2Stress_henckyStrainEnergySymm (mu lam : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    hyperelasticPK2Stress (henckyStrainEnergySymm mu lam) (Matrix.greenStVenant F) =
      Matrix.spectralLift (henckyPK2Principal mu lam) (Matrix.greenStVenant F) := by
  have hEs := isSymm_greenStVenant F
  rw [hyperelasticPK2Stress_of_isSymm _ hEs]
  obtain ⟨U, z, hU, _, hE_sp⟩ := green_log_decomp_hk hF.ne'
  have hE_mem : SymmFrobenius.ofIsSymm (greenStVenant F) hEs ∈
      spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)) := by
    rw [mem_spectralDomain, SymmFrobenius.toMatrix_ofIsSymm, hE_sp]
    have hsp : spectrum ℝ (U * diagonal (strainFromLog z) * Uᵀ) =
        spectrum ℝ (diagonal (strainFromLog z)) := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩)
          (a := diagonal (strainFromLog z))
    rw [hsp, _root_.spectrum_diagonal]; rintro x ⟨i, rfl⟩; exact neg_half_lt_strainFromLog z i
  have hW_diff : ∀ A ∈ spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
      DifferentiableAt ℝ (henckyStrainEnergySymm mu lam) A := fun A hA ↦
    ((contDiffOn_henckyStrainEnergySymm mu lam).differentiableOn (by simp) A hA).differentiableAt
      ((isOpen_spectralDomain isOpen_Ioi).mem_nhds hA)
  rw [gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn
      (by decide : 3 ≤ Fintype.card (Fin 3)) isOpen_Ioi
      (henckyStrainEnergySymm_isSpecialOrthogonalInvariantOn mu lam) hW_diff hE_mem,
    SymmFrobenius.toMatrix_ofIsSymm]
  let s0 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun d i ↦
    fderiv ℝ (fun x ↦ henckyStrainEnergySymm mu lam
      (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x))) d (Pi.single i 1)
  change spectralLift s0 (greenStVenant F) =
    spectralLift (henckyPK2Principal mu lam) (greenStVenant F)
  have hz_lt := neg_half_lt_strainFromLog z
  have hfd_eq : ∀ d, (∀ k, -1 / 2 < d k) → ∀ i, s0 d i = henckyPK2Principal mu lam d i :=
    fun d hd i ↦ by
      have hev : (fun x ↦ henckyStrainEnergySymm mu lam
          (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x))) =ᶠ[𝓝 d]
          henckyStrainEnergyAux mu lam :=
        Filter.eventuallyEq_of_mem ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).mem_nhds
          fun k _ ↦ hd k) fun y hy ↦ by
            change energyOfStrainEigenvalues (henckyStrainEnergySymm mu lam) y = _
            exact energyOfStrainEigenvalues_henckyStrainEnergySymm mu lam
              fun k ↦ hy k (Set.mem_univ k)
      change fderiv ℝ _ d (Pi.single i 1) = _
      rw [hev.fderiv_eq, fderiv_henckyStrainEnergyAux_single mu lam hd i]
  have hs0_eq : IsPermEquivariantOn s0 (Set.Ioi (-1 / 2 : ℝ)) := by
    intro σ d hd; ext i; dsimp only [Function.comp_apply]
    rw [hfd_eq (d ∘ ⇑σ) (fun k ↦ hd (σ k)) i, hfd_eq d hd (σ i)]
    exact congrFun (isPermEquivariantOn_henckyPK2Principal mu lam σ d hd) i
  rw [spectralLift_eq_orthogonal_conj hs0_eq hU hE_sp hz_lt,
    spectralLift_eq_orthogonal_conj (isPermEquivariantOn_henckyPK2Principal mu lam) hU hE_sp hz_lt]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq]; exact hfd_eq (strainFromLog z) hz_lt i
  · simp [hij]

/-- Principal logarithmic Kirchhoff stress `\widehat\tau_i(z) = 2 μ z_i + λ ∑_k z_k`. -/
theorem logKirchhoffAux_henckyPK2Principal (mu lam : ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    logKirchhoffAux (henckyPK2Principal mu lam) z i = 2 * mu * z i + lam * ∑ k : Fin 3, z k := by
  rw [logKirchhoffAux_apply, henckyPK2Principal_apply]
  simp only [strainFromLog_apply]
  have hhalf (k : Fin 3) : (1 / 2 : ℝ) * Real.log (1 + 2 * ((1 / 2 : ℝ) *
      (Real.exp (2 * z k) - 1))) = z k := by
    rw [show 1 + 2 * ((1 / 2 : ℝ) * (Real.exp (2 * z k) - 1)) = Real.exp (2 * z k) by ring,
      Real.log_exp]; ring
  simp_rw [hhalf]
  rw [show 1 + 2 * ((1 / 2 : ℝ) * (Real.exp (2 * z i) - 1)) = Real.exp (2 * z i) by ring,
    ← mul_assoc, mul_one_div_cancel (Real.exp_pos _).ne', one_mul]

/-- Principal logarithmic Cauchy stress `\widehat\sigma_i(z)` of the quadratic Hencky model. -/
theorem logCauchyAux_henckyPK2Principal (mu lam : ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    logCauchyAux (henckyPK2Principal mu lam) z i =
      Real.exp (-∑ k : Fin 3, z k) * (2 * mu * z i + lam * ∑ k : Fin 3, z k) := by
  have hj := jacobianFromLog_mul_logCauchyAux (henckyPK2Principal mu lam) z i
  rw [logKirchhoffAux_henckyPK2Principal, jacobianFromLog_def] at hj
  calc logCauchyAux (henckyPK2Principal mu lam) z i
      = Real.exp (-∑ k : Fin 3, z k) * (Real.exp (∑ k : Fin 3, z k) *
          logCauchyAux (henckyPK2Principal mu lam) z i) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-∑ k : Fin 3, z k) * (2 * mu * z i + lam * ∑ k : Fin 3, z k) := by rw [hj]

private lemma spectralLift_henckyKirchhoff_eq (mu lam : ℝ) {H : Mat3} (hH : H.IsSymm) :
    spectralLift (logKirchhoffAux (henckyPK2Principal mu lam)) H =
      (2 * mu) • H + (lam * H.trace) • (1 : Mat3) := by
  let hHerm := isHermitian_iff_isSymm.mpr hH; let U : Mat3 := hHerm.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hHerm.eigenvectorUnitary.prop
  let d : Fin 3 → ℝ := hHerm.eigenvalues
  have hH_decomp : H = U * diagonal d * Uᵀ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hHerm.spectral_theorem
  have htr : H.trace = ∑ k : Fin 3, d k := by
    conv_lhs => rw [hH_decomp]
    rw [trace_mul_comm, ← Matrix.mul_assoc, unitary_transpose_mul_hk hU, Matrix.one_mul,
      trace_diagonal]
  calc spectralLift (logKirchhoffAux (henckyPK2Principal mu lam)) H
      = U * diagonal (logKirchhoffAux (henckyPK2Principal mu lam) d) * Uᵀ :=
        spectralLift_eq_orthogonal_conj
          (isPermEquivariantOn_logKirchhoffAux (isPermEquivariantOn_henckyPK2Principal mu lam))
          hU hH_decomp (fun _ ↦ Set.mem_univ _)
    _ = U * ((2 * mu) • diagonal d + (lam * H.trace) • 1) * Uᵀ := by
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; rw [diagonal_apply_eq, logKirchhoffAux_henckyPK2Principal]; simp [htr]
        · simp [hij]
    _ = (2 * mu) • (U * diagonal d * Uᵀ) + (lam * H.trace) • (U * 1 * Uᵀ) := by
        simp [Matrix.mul_add, Matrix.add_mul]
    _ = (2 * mu) • H + (lam * H.trace) • 1 := by
        rw [← hH_decomp, Matrix.mul_one, unitary_mul_transpose_hk hU]

/-- **Equation `\eqref{eq4}` (`log V` Kirchhoff stress, L605)**:
`τ = 2 μ log V + λ tr(log V) I`. -/
theorem kirchhoffFromPK2_hencky_eq_henckyLogStrain (mu lam : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    kirchhoffFromPK2 F (Matrix.spectralLift (henckyPK2Principal mu lam) (Matrix.greenStVenant F)) =
      (2 * mu) • henckyLogStrain F +
        (lam * (henckyLogStrain F).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [kirchhoffFromPK2_spectralLift_eq_henckyLogStrain
    (isPermEquivariantOn_henckyPK2Principal mu lam) hF,
    spectralLift_henckyKirchhoff_eq mu lam (isSymm_henckyLogStrain F)]

/-- **Equation `\eqref{eq4}` (`log B` Kirchhoff stress, L605)**. -/
theorem kirchhoffFromPK2_hencky_eq_cfc_log_leftCauchyGreen (mu lam : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    kirchhoffFromPK2 F (Matrix.spectralLift (henckyPK2Principal mu lam) (Matrix.greenStVenant F)) =
      mu • cfc Real.log (leftCauchyGreen F) +
        ((lam / 2) * (cfc Real.log (leftCauchyGreen F)).trace) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [kirchhoffFromPK2_hencky_eq_henckyLogStrain mu lam hF,
    cfc_log_leftCauchyGreen_eq_two_smul_henckyLogStrain hF.ne', trace_smul, smul_smul, smul_eq_mul]
  congr 1 <;> (congr 1; ring)

/-- **Equation `\eqref{eq4}` (gradient of `\widehat W` on `Sym(3)`, L605)**. -/
theorem toMatrix_gradient_henckyLogEnergySymm (mu lam : ℝ) (H : Matrix.SymmFrobenius (Fin 3)) :
    (gradient (henckyLogEnergySymm mu lam) H).toMatrix =
      (2 * mu) • H.toMatrix + (lam * H.toMatrix.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let Isymm := SymmFrobenius.ofIsSymm (1 : Mat3) isSymm_one
  have htr : (fun X : Symm3 ↦ X.toMatrix.trace) = ⇑(innerSL ℝ Isymm) := funext fun X ↦ by
    rw [innerSL_apply_apply, SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      one_mul]
  have htr_fd : HasFDerivAt (fun X : Symm3 ↦ X.toMatrix.trace) (innerSL ℝ Isymm) H :=
    htr ▸ (innerSL ℝ Isymm).hasFDerivAt
  have hfd : HasFDerivAt (henckyLogEnergySymm mu lam)
      (InnerProductSpace.toDual ℝ _ ((2 * mu) • H + (lam * H.toMatrix.trace) • Isymm)) H :=
    (((hasStrictFDerivAt_norm_sq H).hasFDerivAt.const_mul mu).add
      ((htr_fd.pow 2).const_mul (lam / 2))).congr_fderiv (by
        ext X; simp [InnerProductSpace.toDual_apply_apply]; ring)
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]; rfl

/-- Variational Kirchhoff gradient link:
`gradient (henckyLogEnergySymm mu lam)` equals
`spectralLiftSymm (logKirchhoffAux (henckyPK2Principal mu lam))`. -/
theorem gradient_henckyLogEnergySymm_eq_logKirchhoffAux (mu lam : ℝ)
    (H : Matrix.SymmFrobenius (Fin 3)) :
    gradient (henckyLogEnergySymm mu lam) H =
      Matrix.spectralLiftSymm (logKirchhoffAux (henckyPK2Principal mu lam)) H := by
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_gradient_henckyLogEnergySymm, toMatrix_spectralLiftSymm,
    spectralLift_henckyKirchhoff_eq mu lam H.isSymm_toMatrix]

/-- **Equation `\eqref{eq4}` (`τ = \nabla \widehat W(log V)` evaluated at `H = log V`)**. -/
theorem kirchhoffFromPK2_hencky_eq_gradient_logEnergySymm (mu lam : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    kirchhoffFromPK2 F (Matrix.spectralLift (henckyPK2Principal mu lam) (Matrix.greenStVenant F)) =
      (gradient (henckyLogEnergySymm mu lam) (Matrix.SymmFrobenius.ofIsSymm
        (henckyLogStrain F) (isSymm_henckyLogStrain F))).toMatrix := by
  rw [toMatrix_gradient_henckyLogEnergySymm, SymmFrobenius.toMatrix_ofIsSymm,
    kirchhoffFromPK2_hencky_eq_henckyLogStrain mu lam hF]

private def henckyKirchhoffCLM (mu lam : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (2 * mu) • projFin3 i + lam • ∑ k : Fin 3, projFin3 k

private lemma logKirchhoffAux_hencky_eq_clm (mu lam : ℝ) :
    logKirchhoffAux (henckyPK2Principal mu lam) = ⇑(henckyKirchhoffCLM mu lam) := by
  ext z i; rw [logKirchhoffAux_henckyPK2Principal]; simp [henckyKirchhoffCLM, projFin3]

private lemma lame_pos_of_hencky_quad_pos {mu lam : ℝ} (h : ∀ {v : Fin 3 → ℝ},
    v ≠ 0 → 0 < ∑ i : Fin 3, (2 * mu * v i + lam * ∑ k : Fin 3, v k) * v i) :
    0 < mu ∧ 0 < 2 * mu + 3 * lam := by
  have hp1 := h (v := ![(1 : ℝ), -1, 0]) (fun h0 ↦ by have := congrFun h0 0; norm_num at this)
  have hp2 := h (v := ![(1 : ℝ), 1, 1]) (fun h0 ↦ by have := congrFun h0 0; norm_num at this)
  simp only [Fin.sum_univ_three] at hp1 hp2
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at hp1 hp2; exact ⟨by linarith, by linarith⟩

/-- **Necessary and sufficient Lamé conditions for Kirchhoff `TSTS-M⁺⁺`** (`\eqref{eq4}` L605). -/
theorem hencky_kirchhoff_isTSTSMPlusPlus_iff (mu lam : ℝ) :
    IsTSTSMPlusPlus (Matrix.spectralLiftSymm (logKirchhoffAux (henckyPK2Principal mu lam))) ↔
      0 < mu ∧ 0 < 2 * mu + 3 * lam := by
  have heq := isPermEquivariantOn_logKirchhoffAux (isPermEquivariantOn_henckyPK2Principal mu lam)
  have hc1 : ContDiffOn ℝ 1 (logKirchhoffAux (henckyPK2Principal mu lam)) Set.univ := by
    rw [logKirchhoffAux_hencky_eq_clm]; exact (henckyKirchhoffCLM mu lam).contDiff.contDiffOn
  rw [isTSTSMPlusPlus_spectralLiftSymm_iff heq hc1, isStronglyVectorMonotoneOn_iff]
  have hfderiv (x v : Fin 3 → ℝ) (i : Fin 3) :
      fderiv ℝ (logKirchhoffAux (henckyPK2Principal mu lam)) x v i =
        2 * mu * v i + lam * ∑ k : Fin 3, v k := by
    rw [logKirchhoffAux_hencky_eq_clm, (henckyKirchhoffCLM mu lam).fderiv]
    simp [henckyKirchhoffCLM, projFin3]
  refine ⟨fun ⟨_, hpos⟩ ↦ lame_pos_of_hencky_quad_pos fun {v} hv ↦ ?_, fun ⟨hmu, hbulk⟩ ↦ ?_⟩
  · simpa only [hfderiv] using hpos 0 (fun _ ↦ Set.mem_univ _) v hv
  · refine ⟨fun x _ ↦ by
        rw [logKirchhoffAux_hencky_eq_clm]; exact (henckyKirchhoffCLM mu lam).differentiableAt,
      fun _ _ v hv ↦ ?_⟩
    rw [show (∑ i : Fin 3, fderiv ℝ (logKirchhoffAux (henckyPK2Principal mu lam)) _ v i * v i) =
        (2 * mu / 3) * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) +
          ((2 * mu + 3 * lam) / 3) * (v 0 + v 1 + v 2) ^ 2 by
      simp only [hfderiv, Fin.sum_univ_three]; ring]
    have hdev_nn : 0 ≤ (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 := by positivity
    have hvol_nn : 0 ≤ (v 0 + v 1 + v 2) ^ 2 := sq_nonneg _; by_contra hle; push Not at hle
    have hdev0 : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 = 0 := by nlinarith
    have hsum0 : v 0 + v 1 + v 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hsq1 := sq_nonneg (v 0 - v 1); have hsq2 := sq_nonneg (v 1 - v 2)
    have h01 : v 0 = v 1 := by nlinarith [sq_nonneg (v 2 - v 0)]
    have h12 : v 1 = v 2 := by nlinarith [sq_nonneg (v 2 - v 0)]
    exact hv (funext fun i ↦ by fin_cases i <;> simp <;> linarith)

/-- **Hill's inequality for the quadratic Hencky model** (`\eqref{eq3}`, `\eqref{eq4}`). -/
theorem hencky_hill_inequality_of_lame {mu lam : ℝ} (hmu : 0 < mu) (hbulk : 0 < 2 * mu + 3 * lam) :
    IsTSTSMPlus (Matrix.spectralLiftSymm (logKirchhoffAux (henckyPK2Principal mu lam))) :=
  ((hencky_kirchhoff_isTSTSMPlusPlus_iff mu lam).mpr ⟨hmu, hbulk⟩).isTSTSMPlus

/-- **Hill's Kirchhoff corotational stability (`\eqref{eq2}`) for the quadratic Hencky model**. -/
theorem hencky_satisfiesKirchhoffCSP_iff (mu lam : ℝ) :
    SatisfiesKirchhoffCSP (Matrix.spectralLift (henckyPK2Principal mu lam)) ↔
      0 < mu ∧ 0 < 2 * mu + 3 * lam :=
  (cauchyElastic_satisfiesKirchhoffCSP_spectralLift_iff
    (isPermEquivariantOn_henckyPK2Principal mu lam)
    (contDiffOn_henckyPK2Principal mu lam)).trans (hencky_kirchhoff_isTSTSMPlusPlus_iff mu lam)

/-- Hyperelastic Kirchhoff CSP characterization for `henckyStrainEnergySymm`. -/
theorem hencky_hyperelastic_satisfiesKirchhoffCSP_iff (mu lam : ℝ) :
    SatisfiesKirchhoffCSP (hyperelasticPK2Stress (henckyStrainEnergySymm mu lam)) ↔
      0 < mu ∧ 0 < 2 * mu + 3 * lam := by
  have heq : gradient (logStrainEnergySymm (henckyStrainEnergySymm mu lam)) =
      spectralLiftSymm (logKirchhoffAux (henckyPK2Principal mu lam)) := funext fun H ↦ by
    rw [show logStrainEnergySymm (henckyStrainEnergySymm mu lam) = henckyLogEnergySymm mu lam from
      funext (logStrainEnergySymm_henckyStrainEnergySymm mu lam)]
    exact gradient_henckyLogEnergySymm_eq_logKirchhoffAux mu lam H
  exact (hyperelastic_satisfiesKirchhoffCSP_iff
    (henckyStrainEnergySymm_isSpecialOrthogonalInvariantOn mu lam)
    (contDiffOn_henckyStrainEnergySymm mu lam)).2.trans
    (by rw [heq]; exact hencky_kirchhoff_isTSTSMPlusPlus_iff mu lam)

/-- **Strict convexity of `\widehat W(log V)` for the quadratic Hencky model (`L2317–2321`)**. -/
theorem hencky_logEnergySymm_strictConvexOn {mu lam : ℝ} (hmu : 0 < mu)
    (hbulk : 0 < 2 * mu + 3 * lam) :
    StrictConvexOn ℝ Set.univ (henckyLogEnergySymm mu lam) := by
  have hsc := (hyperelastic_strictConvexOn_and_hill_inequality_of_satisfiesKirchhoffCSP
    (henckyStrainEnergySymm_isSpecialOrthogonalInvariantOn mu lam)
    (contDiffOn_henckyStrainEnergySymm mu lam)
    ((hencky_hyperelastic_satisfiesKirchhoffCSP_iff mu lam).mpr ⟨hmu, hbulk⟩)).1
  simpa only [show logStrainEnergySymm (henckyStrainEnergySymm mu lam) = henckyLogEnergySymm mu lam
    from funext (logStrainEnergySymm_henckyStrainEnergySymm mu lam)] using hsc

/-- **Volumetric non-monotonicity of the classical quadratic Hencky model** (`L608`). -/
theorem hencky_volumetric_nonmonotone {mu lam : ℝ} (h2 : 0 < 2 * mu + 3 * lam) :
    ∃ V₁ V₂ : Matrix.SymmFrobenius (Fin 3), V₁.toMatrix.PosDef ∧ V₂.toMatrix.PosDef ∧ V₁ ≠ V₂ ∧
      let sigmaHat := Matrix.spectralLiftSymm (logCauchyAux (henckyPK2Principal mu lam))
      ⟪sigmaHat (cfcLogSymm V₂) - sigmaHat (cfcLogSymm V₁),
        cfcLogSymm V₂ - cfcLogSymm V₁⟫_ℝ < 0 := by
  let V (s : ℝ) : Symm3 := SymmFrobenius.ofIsSymm (diagonal fun _ ↦ Real.exp s) (isSymm_diagonal _)
  have hV_pd (s : ℝ) : (V s).toMatrix.PosDef := by
    rw [SymmFrobenius.toMatrix_ofIsSymm, posDef_diagonal_iff]; exact fun _ ↦ Real.exp_pos s
  have hlogV (s : ℝ) : (cfcLogSymm (V s)).toMatrix = diagonal (fun _ : Fin 3 ↦ s) := by
    rw [toMatrix_cfcLogSymm, SymmFrobenius.toMatrix_ofIsSymm,
      ← spectralLift_cfc_eq (f := fun x i ↦ Real.log (x i)) (fun _ _ ↦ rfl),
      spectralLift_diagonal (S := Set.univ) (fun _ _ _ ↦ rfl) (fun _ ↦ Set.mem_univ _)]
    simp [Real.log_exp]
  refine ⟨V 1, V 2, hV_pd 1, hV_pd 2, fun heq ↦ by
    have h0 := congrFun (congrFun (congrArg SymmFrobenius.toMatrix (congrArg cfcLogSymm heq)) 0) 0
    rw [hlogV 1, hlogV 2] at h0; simp at h0, ?_⟩
  intro sigmaHat
  have heq := isPermEquivariantOn_logCauchyAux (isPermEquivariantOn_henckyPK2Principal mu lam)
  have heval (s : ℝ) : (sigmaHat (cfcLogSymm (V s))).toMatrix =
      diagonal (fun _ : Fin 3 ↦ Real.exp (-3 * s) * (2 * mu + 3 * lam) * s) := by
    rw [toMatrix_spectralLiftSymm, hlogV s, spectralLift_diagonal heq (fun _ ↦ Set.mem_univ _)]
    ext i j; by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, diagonal_apply_eq, logCauchyAux_henckyPK2Principal]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show -(3 * s) = -3 * s by ring]; ring
    · simp [hij]
  rw [SymmFrobenius.inner_eq_sum]
  simp only [map_sub, heval 2, heval 1, hlogV 2, hlogV 1, Matrix.sub_apply, Fin.sum_univ_three,
    diagonal_apply]
  norm_num
  rw [show Real.exp (-3 : ℝ) = Real.exp (-6 : ℝ) * Real.exp 3 by rw [← Real.exp_add]; norm_num]
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  nlinarith [mul_pos (Real.exp_pos (-6 : ℝ)) h2]

/-- Weak monotonicity `IsTSTSM` fails for the Cauchy stress of the quadratic Hencky model. -/
theorem hencky_not_isTSTSM {mu lam : ℝ} (h2 : 0 < 2 * mu + 3 * lam) :
    ¬ IsTSTSM (Matrix.spectralLiftSymm (logCauchyAux (henckyPK2Principal mu lam))) := by
  rw [isTSTSM_def]; intro hmono
  obtain ⟨V₁, V₂, hV₁, hV₂, hne, hlt⟩ := hencky_volumetric_nonmonotone h2
  exact (not_le_of_gt hlt) (hmono hV₂ hV₁ hne.symm)

/-- **Failure of Cauchy `TSTS-M⁺⁺` for the classical quadratic Hencky model** (`L608`, `L2321`). -/
theorem hencky_not_isTSTSMPlusPlus {mu lam : ℝ} (h2 : 0 < 2 * mu + 3 * lam) :
    ¬ IsTSTSMPlusPlus (Matrix.spectralLiftSymm (logCauchyAux (henckyPK2Principal mu lam))) :=
  fun hstrong ↦ hencky_not_isTSTSM h2 hstrong.isTSTSMPlus.isTSTSM

/-- **Failure of Cauchy `CSP` for the classical quadratic Hencky model** (`L608`, `L2321`). -/
theorem hencky_not_satisfiesCSP {mu lam : ℝ} (h2 : 0 < 2 * mu + 3 * lam) :
    ¬ SatisfiesCSP (Matrix.spectralLift (henckyPK2Principal mu lam)) :=
  mt (cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus
    (isPermEquivariantOn_henckyPK2Principal mu lam)
    (contDiffOn_henckyPK2Principal mu lam)).mp (hencky_not_isTSTSMPlusPlus h2)

/-- Failure of Cauchy `CSP` for the hyperelastic stress operator of `henckyStrainEnergySymm`. -/
theorem hencky_hyperelastic_not_satisfiesCSP {mu lam : ℝ} (h2 : 0 < 2 * mu + 3 * lam) :
    ¬ SatisfiesCSP (hyperelasticPK2Stress (henckyStrainEnergySymm mu lam)) := by
  intro hCSP; apply hencky_not_satisfiesCSP h2
  rw [satisfiesCSP_def] at hCSP ⊢
  intro F t hF hdet hD_ne
  have hev : (fun s ↦ cauchyFromPK2 (F s) (hyperelasticPK2Stress (henckyStrainEnergySymm mu lam)
      (greenStVenant (F s)))) =ᶠ[𝓝 t] fun s ↦ cauchyFromPK2 (F s)
        (spectralLift (henckyPK2Principal mu lam) (greenStVenant (F s))) :=
    ((continuous_id.matrix_det.continuousAt.comp hF.continuousAt).eventually
      (isOpen_Ioi.mem_nhds hdet)).mono fun s hs ↦
        congrArg (cauchyFromPK2 (F s)) (hyperelasticPK2Stress_henckyStrainEnergySymm mu lam hs)
  have hderiv : deriv (fun s ↦ cauchyFromPK2 (F s)
      (hyperelasticPK2Stress (henckyStrainEnergySymm mu lam) (greenStVenant (F s)))) t =
      deriv (fun s ↦ cauchyFromPK2 (F s)
        (spectralLift (henckyPK2Principal mu lam) (greenStVenant (F s)))) t := hev.deriv_eq
  have hpos := hCSP F t hF hdet hD_ne
  dsimp only at hpos ⊢
  rw [hyperelasticPK2Stress_henckyStrainEnergySymm mu lam hdet] at hpos
  rw [hderiv] at hpos
  exact hpos

end QuadraticHencky

end Papers.arxiv_2409_01811
