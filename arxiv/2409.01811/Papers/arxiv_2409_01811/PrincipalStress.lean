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
public import Papers.arxiv_2409_01811.Eigenbasis
public import Papers.arxiv_2409_01811.Kinematics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Principal Stresses and Spatial Logarithmic Strain

Stretch, Green–Lagrange strain, and logarithmic stretch reparameterizations, the spatial left
stretch $V = \sqrt{F F^T}$ and Hencky logarithmic strain $\log V$, orthonormal spatial eigenframes,
and principal Cauchy/Kirchhoff stress representations (`\eqref{eqeigenvaluessigma}`,
`\eqref{eq:princ_stresses_sigmaa}`, `\eqref{eq:princ_stresses_sigma}`, `\eqref{eqtau2}`).

## Main declarations (in `Papers.arxiv_2409_01811`)

- **Principal stretch / strain / logarithmic reparameterizations**: `strainFromStretch`,
  `stretchFromLog`, `strainFromLog`, `jacobianFromStretch`, `jacobianFromLog`, `logEnergyAux`,
  `logPK2Aux`, `logKirchhoffAux`, `logCauchyAux`.
- **Spatial stretch, logarithmic strain, and principal stresses**: `leftStretch`,
  `henckyLogStrain`, `spatialEigenvector`, `spatialEigenframe`,
  `spatialEigenframe_mem_unitaryGroup`, `det_eq_jacobianFromStretch`,
  `leftCauchyGreen_eq_spatialEigenframe_conj`, `leftStretch_eq_spatialEigenframe_conj`,
  `henckyLogStrain_eq_spatialEigenframe_conj`, `kirchhoffFromPK2_eq_spatialEigenframe_conj`,
  `cauchyFromPK2_eq_spatialEigenframe_conj`, `cauchyFromPK2_mulVec_spatialEigenvector`,
  `kirchhoffFromPK2_mulVec_spatialEigenvector`, `cauchyFromPK2_eq_sum_unitSpatialEigenvector`,
  `cauchyFromPK2_eq_sum_spatialEigenvector`, `exists_unnormalized_spatialEigenvector_sum_ne`,
  `cauchyFromPK2_spectralLift_eq_henckyLogStrain`,
  `kirchhoffFromPK2_spectralLift_eq_henckyLogStrain`.

## Source correspondence

- `Leblond.tex`, Subsection 2.3 (lines 1669–1745), Subsection 3.3
  (lines 2932–3064), and Appendix `\label{appendixhill}` (lines 3886–3890).

## Formalization Notes

- In `Leblond.tex`, lines 1714 and 2976 write
  `\sigma = \sum_i \frac{1}{J} \lambda_i^2 s_i u^i \otimes u^i` with `u^i := F . U^i` (which has
  Euclidean norm `‖u^i‖ = \lambda_i`). Since `\frac{1}{J} F (U^i \otimes U^i) F^T = \frac{1}{J}
  u^i \otimes u^i = \frac{\lambda_i^2}{J} \hat u^i \otimes \hat u^i` for the unit spatial
  eigenvectors `\hat u^i = \lambda_i^{-1} u^i`, the identity holds either as
  `\sigma = \sum_i \frac{1}{J} s_i u^i \otimes u^i` (`cauchyFromPK2_eq_sum_spatialEigenvector`) or
  as `\sigma = \sum_i \sigma_i \hat u^i \otimes \hat u^i`
  (`cauchyFromPK2_eq_sum_unitSpatialEigenvector`), whereas `\sum_i \sigma_i u^i \otimes u^i`
  differs by `\lambda_i^2` when `\lambda_i \neq 1`
  (`exists_unnormalized_spatialEigenvector_sum_ne`).
-/

public section

namespace Papers.arxiv_2409_01811

open Matrix
open scoped Matrix MatrixOrder

section PrivateHelpers

private lemma unitary_mul_transpose_ps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul_ps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma spectrum_conj_orthogonal_ps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    spectrum ℝ (U * A * Uᵀ) = spectrum ℝ A := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨U, hU⟩) (a := A)

private lemma posSemidef_conj_diagonal_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ)
    {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (U * diagonal d * Uᵀ).PosSemidef := by
  have hD : (diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U

end PrivateHelpers

/-! ### 1. Stretch, Green–Lagrange Strain, and Logarithmic Stretch Reparameterizations -/

section Reparameterizations

/-- Principal Green–Lagrange strains `e_i = (1 / 2) * (λ_i^2 - 1)` from principal stretches `λ_i`
(`Leblond.tex` L1731, L3025). -/
noncomputable def strainFromStretch (lam : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * ((lam i) ^ 2 - 1)

theorem strainFromStretch_def (lam : Fin 3 → ℝ) :
    strainFromStretch lam = fun i ↦ (1 / 2 : ℝ) * ((lam i) ^ 2 - 1) := by rfl

@[simp, grind =] theorem strainFromStretch_apply (lam : Fin 3 → ℝ) (i : Fin 3) :
    strainFromStretch lam i = (1 / 2 : ℝ) * ((lam i) ^ 2 - 1) := by rfl

theorem one_add_two_mul_strainFromStretch (lam : Fin 3 → ℝ) (i : Fin 3) :
    1 + 2 * strainFromStretch lam i = (lam i) ^ 2 := by
  simp only [strainFromStretch_apply]; ring

theorem neg_half_lt_strainFromStretch_of_pos {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (i : Fin 3) : -1 / 2 < strainFromStretch lam i := by
  have hsq : 0 < (lam i) ^ 2 := sq_pos_of_pos (hlam i)
  simp only [strainFromStretch_apply]; linarith

/-- Principal stretches `λ_i = exp(z_i)` from logarithmic principal stretches `z_i = log λ_i`. -/
noncomputable def stretchFromLog (z : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦ Real.exp (z i)

theorem stretchFromLog_def (z : Fin 3 → ℝ) : stretchFromLog z = fun i ↦ Real.exp (z i) := by rfl

@[simp, grind =] theorem stretchFromLog_apply (z : Fin 3 → ℝ) (i : Fin 3) :
    stretchFromLog z i = Real.exp (z i) := by rfl

theorem stretchFromLog_pos (z : Fin 3 → ℝ) (i : Fin 3) : 0 < stretchFromLog z i := by
  rw [stretchFromLog_apply]; exact Real.exp_pos (z i)

@[simp] theorem stretchFromLog_log {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    stretchFromLog (fun i ↦ Real.log (lam i)) = lam :=
  funext fun i ↦ by rw [stretchFromLog_apply, Real.exp_log (hlam i)]

theorem log_stretchFromLog (z : Fin 3 → ℝ) :
    (fun i ↦ Real.log (stretchFromLog z i)) = z :=
  funext fun i ↦ by rw [stretchFromLog_apply, Real.log_exp (z i)]

/-- Principal Green–Lagrange strains `e_i = (1 / 2) * (exp(2 z_i) - 1)` from `z_i = log λ_i`. -/
noncomputable def strainFromLog (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * (Real.exp (2 * z i) - 1)

theorem strainFromLog_def (z : Fin 3 → ℝ) :
    strainFromLog z = fun i ↦ (1 / 2 : ℝ) * (Real.exp (2 * z i) - 1) := by rfl

@[simp, grind =] theorem strainFromLog_apply (z : Fin 3 → ℝ) (i : Fin 3) :
    strainFromLog z i = (1 / 2 : ℝ) * (Real.exp (2 * z i) - 1) := by rfl

theorem strainFromLog_eq_strainFromStretch (z : Fin 3 → ℝ) :
    strainFromLog z = strainFromStretch (stretchFromLog z) := by
  ext i
  simp only [strainFromLog_apply, strainFromStretch_apply, stretchFromLog_apply]
  rw [← Real.exp_nat_mul, Nat.cast_ofNat]

theorem strainFromLog_log {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    strainFromLog (fun i ↦ Real.log (lam i)) = strainFromStretch lam := by
  rw [strainFromLog_eq_strainFromStretch, stretchFromLog_log hlam]

theorem neg_half_lt_strainFromLog (z : Fin 3 → ℝ) (i : Fin 3) :
    -1 / 2 < strainFromLog z i := by
  rw [strainFromLog_eq_strainFromStretch]
  exact neg_half_lt_strainFromStretch_of_pos (stretchFromLog_pos z) i

theorem strainFromLog_comp_perm (z : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    strainFromLog (z ∘ ⇑σ) = strainFromLog z ∘ ⇑σ := by rfl

/-- Volume ratio `J = λ₁ λ₂ λ₃` from principal stretches (`Leblond.tex` L1807–1814, L3057–3064). -/
def jacobianFromStretch (lam : Fin 3 → ℝ) : ℝ := ∏ i : Fin 3, lam i

theorem jacobianFromStretch_def (lam : Fin 3 → ℝ) :
    jacobianFromStretch lam = ∏ i : Fin 3, lam i := by rfl

theorem jacobianFromStretch_pos {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < jacobianFromStretch lam := by
  rw [jacobianFromStretch_def]; exact Finset.prod_pos fun i _ ↦ hlam i

/-- Volume ratio `J = exp(z₁ + z₂ + z₃)` from logarithmic principal stretches
(`Leblond.tex` L1813, L3063). -/
noncomputable def jacobianFromLog (z : Fin 3 → ℝ) : ℝ := Real.exp (∑ i : Fin 3, z i)

theorem jacobianFromLog_def (z : Fin 3 → ℝ) :
    jacobianFromLog z = Real.exp (∑ i : Fin 3, z i) := by rfl

theorem jacobianFromLog_pos (z : Fin 3 → ℝ) : 0 < jacobianFromLog z := by
  rw [jacobianFromLog_def]; exact Real.exp_pos _

theorem jacobianFromStretch_stretchFromLog (z : Fin 3 → ℝ) :
    jacobianFromStretch (stretchFromLog z) = jacobianFromLog z := by
  rw [jacobianFromStretch_def, jacobianFromLog_def, Real.exp_sum]; rfl

theorem jacobianFromLog_log {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    jacobianFromLog (fun i ↦ Real.log (lam i)) = jacobianFromStretch lam := by
  rw [← jacobianFromStretch_stretchFromLog, stretchFromLog_log hlam]

/-- Auxiliary logarithmic strain energy `\widehat W(z) := \breve W(e(\exp z))`
(`\eqref{eq:lambda}`). -/
noncomputable def logEnergyAux (wBreve : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  wBreve (strainFromLog z)

theorem logEnergyAux_def (wBreve : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    logEnergyAux wBreve z = wBreve (strainFromLog z) := by rfl

@[simp] theorem logEnergyAux_apply (wBreve : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    logEnergyAux wBreve z = wBreve (strainFromLog z) := by rfl

/-- Auxiliary principal PK2 stress `\widehat s(z) := \breve s(e(\exp z))`
(`\eqref{eq:lambda_new_2}`). -/
noncomputable def logPK2Aux (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sBreve (strainFromLog z)

theorem logPK2Aux_def (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    logPK2Aux sBreve z = sBreve (strainFromLog z) := by rfl

@[simp, grind =] theorem logPK2Aux_apply (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ)
    (i : Fin 3) : logPK2Aux sBreve z i = sBreve (strainFromLog z) i := by rfl

/-- Auxiliary principal Kirchhoff stress `\widehat\tau_i(z) := \exp(2 z_i) \breve s_i(e(\exp z))`
(`\eqref{eqtau2}`, L4140–4144). -/
noncomputable def logKirchhoffAux (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun i ↦ Real.exp (2 * z i) * sBreve (strainFromLog z) i

theorem logKirchhoffAux_def (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    logKirchhoffAux sBreve z = fun i ↦ Real.exp (2 * z i) * sBreve (strainFromLog z) i := by rfl

@[simp, grind =] theorem logKirchhoffAux_apply (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (z : Fin 3 → ℝ) (i : Fin 3) :
    logKirchhoffAux sBreve z i = Real.exp (2 * z i) * sBreve (strainFromLog z) i := by rfl

/-- Auxiliary principal Cauchy stress
`\widehat\sigma_i(z) := \exp(2 z_i - \sum_k z_k) \breve s_i(e(\exp z))`
(`\eqref{eq:princ_stresses_sigma}`, `\eqref{eqrelationfortau}`). -/
noncomputable def logCauchyAux (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun i ↦ Real.exp (2 * z i - ∑ k : Fin 3, z k) * sBreve (strainFromLog z) i

theorem logCauchyAux_def (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    logCauchyAux sBreve z =
      fun i ↦ Real.exp (2 * z i - ∑ k : Fin 3, z k) * sBreve (strainFromLog z) i := by rfl

@[simp, grind =] theorem logCauchyAux_apply (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (z : Fin 3 → ℝ) (i : Fin 3) :
    logCauchyAux sBreve z i =
      Real.exp (2 * z i - ∑ k : Fin 3, z k) * sBreve (strainFromLog z) i := by rfl

/-- Equation `\eqref{eqrelationfortau}`: `J * \widehat\sigma_i(z) = \widehat\tau_i(z)`. -/
theorem jacobianFromLog_mul_logCauchyAux (sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (z : Fin 3 → ℝ) (i : Fin 3) :
    jacobianFromLog z * logCauchyAux sBreve z i = logKirchhoffAux sBreve z i := by
  rw [jacobianFromLog_def, logCauchyAux_apply, logKirchhoffAux_apply, ← mul_assoc, ← Real.exp_add]
  congr 1; congr 1; ring

theorem logCauchyAux_log_eq {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {lam : Fin 3 → ℝ}
    (hlam : ∀ i, 0 < lam i) (i : Fin 3) :
    logCauchyAux sBreve (fun k ↦ Real.log (lam k)) i =
      ((lam i) ^ 2 / jacobianFromStretch lam) * sBreve (strainFromStretch lam) i := by
  have hexp2 : Real.exp (2 * Real.log (lam i)) = (lam i) ^ 2 := by
    rw [show 2 * Real.log (lam i) = (2 : ℕ) * Real.log (lam i) by norm_num,
      Real.exp_nat_mul, Real.exp_log (hlam i)]
  rw [logCauchyAux_apply, strainFromLog_log hlam, Real.exp_sub, hexp2,
    ← jacobianFromLog_def, jacobianFromLog_log hlam]

theorem logKirchhoffAux_log_eq {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {lam : Fin 3 → ℝ}
    (hlam : ∀ i, 0 < lam i) (i : Fin 3) :
    logKirchhoffAux sBreve (fun k ↦ Real.log (lam k)) i =
      (lam i) ^ 2 * sBreve (strainFromStretch lam) i := by
  have hexp2 : Real.exp (2 * Real.log (lam i)) = (lam i) ^ 2 := by
    rw [show 2 * Real.log (lam i) = (2 : ℕ) * Real.log (lam i) by norm_num,
      Real.exp_nat_mul, Real.exp_log (hlam i)]
  rw [logKirchhoffAux_apply, strainFromLog_log hlam, hexp2]

theorem isPermInvariantOn_logEnergyAux {wBreve : (Fin 3 → ℝ) → ℝ}
    (hw : Matrix.IsPermInvariantOn wBreve (Set.Ioi (-1 / 2 : ℝ))) :
    Matrix.IsPermInvariantOn (logEnergyAux wBreve) Set.univ := fun σ z _ ↦ by
  simp only [logEnergyAux_apply, strainFromLog_comp_perm]
  exact hw σ (strainFromLog z) (neg_half_lt_strainFromLog z)

theorem isPermEquivariantOn_logPK2Aux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs : Matrix.IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ))) :
    Matrix.IsPermEquivariantOn (logPK2Aux sBreve) Set.univ := fun σ z _ ↦ by
  rw [logPK2Aux_def, strainFromLog_comp_perm, hs σ (strainFromLog z) (neg_half_lt_strainFromLog z)]
  rfl

theorem isPermEquivariantOn_logKirchhoffAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs : Matrix.IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ))) :
    Matrix.IsPermEquivariantOn (logKirchhoffAux sBreve) Set.univ := fun σ z _ ↦ by
  ext i
  simp only [logKirchhoffAux_apply, Function.comp_apply, strainFromLog_comp_perm,
    hs σ (strainFromLog z) (neg_half_lt_strainFromLog z)]

theorem isPermEquivariantOn_logCauchyAux {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs : Matrix.IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ))) :
    Matrix.IsPermEquivariantOn (logCauchyAux sBreve) Set.univ := fun σ z _ ↦ by
  ext i
  have hsum : (∑ k : Fin 3, z (σ k)) = ∑ k : Fin 3, z k := Equiv.sum_comp σ z
  simp only [logCauchyAux_apply, Function.comp_apply, hsum, strainFromLog_comp_perm,
    hs σ (strainFromLog z) (neg_half_lt_strainFromLog z)]

end Reparameterizations

/-! ### 2. Spatial Stretch, Logarithmic Strain, and Principal Stress Decompositions -/

section SpatialStretchAndPrincipalStress

/-- Left Biot stretch tensor `V = √(F Fᵀ)` on `Fin 3`. -/
noncomputable def leftStretch (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  CFC.sqrt (leftCauchyGreen F)

theorem leftStretch_def (F : Matrix (Fin 3) (Fin 3) ℝ) :
    leftStretch F = CFC.sqrt (leftCauchyGreen F) := by rfl

theorem isSymm_leftStretch (F : Matrix (Fin 3) (Fin 3) ℝ) : (leftStretch F).IsSymm := by
  rw [leftStretch_def]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (leftCauchyGreen F))).isHermitian

theorem leftStretch_mul_self (F : Matrix (Fin 3) (Fin 3) ℝ) :
    leftStretch F * leftStretch F = leftCauchyGreen F := by
  rw [leftStretch_def]
  exact CFC.sqrt_mul_sqrt_self (leftCauchyGreen F)
    (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_leftCauchyGreen F))

/-- Spatial Hencky logarithmic strain `log V = log √(F Fᵀ)` on `Fin 3`. -/
noncomputable def henckyLogStrain (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cfc Real.log (leftStretch F)

theorem henckyLogStrain_def (F : Matrix (Fin 3) (Fin 3) ℝ) :
    henckyLogStrain F = cfc Real.log (leftStretch F) := by rfl

theorem isSymm_henckyLogStrain (F : Matrix (Fin 3) (Fin 3) ℝ) : (henckyLogStrain F).IsSymm := by
  rw [henckyLogStrain_def]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (leftStretch F)))

theorem cfc_log_leftCauchyGreen_eq_two_smul_henckyLogStrain
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hdet : F.det ≠ 0) :
    cfc Real.log (leftCauchyGreen F) = (2 : ℝ) • henckyLogStrain F := by
  have hB : (leftCauchyGreen F).PosDef := posDef_leftCauchyGreen_iff_det_ne_zero.mpr hdet
  have h2 := hB.cfc_log_eq_two_smul_cfc_log_sqrt
  rw [← leftStretch_def, ← henckyLogStrain_def] at h2
  rw [h2, two_smul, ← two_smul ℝ]

/-- Unnormalized spatial eigenvector `u^j := F . U^j` (`Leblond.tex` L1678, L2942). -/
def spatialEigenvector (F U : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  F *ᵥ (fun r ↦ U r j)

theorem spatialEigenvector_def (F U : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    spatialEigenvector F U j = F *ᵥ (fun r ↦ U r j) := by rfl

/-- Orthonormal spatial eigenframe `\hat U := F * U * diag(λ⁻¹)` whose columns are the unit
spatial eigenvectors `\hat u^j = λ_j⁻¹ u^j`. -/
noncomputable def spatialEigenframe (F U : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  F * U * diagonal (fun i ↦ (lam i)⁻¹)

theorem spatialEigenframe_def (F U : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ) :
    spatialEigenframe F U lam = F * U * diagonal (fun i ↦ (lam i)⁻¹) := by rfl

theorem spatialEigenframe_col (F U : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ) (j : Fin 3) :
    (fun r ↦ spatialEigenframe F U lam r j) = (lam j)⁻¹ • spatialEigenvector F U j := by
  ext r
  simp only [spatialEigenframe_def, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    spatialEigenvector_def, mulVec, dotProduct]
  ring

/-- When `Fᵀ F = U * diag(λ²) * Uᵀ` with `U ∈ O(3)` and `λ_i > 0`, the spatial eigenframe
`\hat U = F * U * diag(λ⁻¹)` is orthogonal (`\hat U ∈ O(3)`). -/
theorem spatialEigenframe_mem_unitaryGroup
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hC : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ) :
    spatialEigenframe F U lam ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, spatialEigenframe_def,
    transpose_mul, diagonal_transpose]
  have hUTU := unitary_transpose_mul_ps hU
  have hFTF : Fᵀ * F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
    rwa [← Matrix.rightCauchyGreen_def]
  calc diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * Fᵀ) * (F * U * diagonal (fun i ↦ (lam i)⁻¹))
      = diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * (Fᵀ * F) * U) * diagonal (fun i ↦ (lam i)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (lam i)⁻¹) *
          ((Uᵀ * U) * diagonal (fun i ↦ (lam i) ^ 2) * (Uᵀ * U)) *
          diagonal (fun i ↦ (lam i)⁻¹) := by
          rw [hFTF]; simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (lam i)⁻¹) * diagonal (fun i ↦ (lam i) ^ 2) *
          diagonal (fun i ↦ (lam i)⁻¹) := by
          rw [hUTU, Matrix.one_mul, Matrix.mul_one]
    _ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hne : lam i ≠ 0 := (hlam i).ne'
            simp only [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq]
            field_simp [hne]
          · simp [hij]

/-- Singular-value decomposition link `F = \hat U * diag(λ) * Uᵀ`. -/
theorem eq_spatialEigenframe_mul_diagonal_mul_transpose
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    spatialEigenframe F U lam * diagonal lam * Uᵀ = F := by
  rw [spatialEigenframe_def, Matrix.mul_assoc (F * U), diagonal_mul_diagonal]
  have h1 : (diagonal fun i ↦ (lam i)⁻¹ * lam i) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hlam i).ne']
    · simp [hij]
  rw [h1, Matrix.mul_one, Matrix.mul_assoc, unitary_mul_transpose_ps hU, Matrix.mul_one]

/-- Volume identity `det F = ∏ i, λ_i` (`Leblond.tex` L1807–1812, L3057–3062). -/
theorem det_eq_jacobianFromStretch
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hC : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ) :
    F.det = jacobianFromStretch lam := by
  have hdet_sq : F.det ^ 2 = (jacobianFromStretch lam) ^ 2 := by
    have h1 := congrArg Matrix.det hC
    have hU_sq : U.det ^ 2 = 1 := by
      have hu := congrArg Matrix.det (unitary_transpose_mul_ps hU)
      rwa [det_mul, det_transpose, det_one, ← sq] at hu
    rw [Matrix.rightCauchyGreen_def, det_mul, det_transpose, ← sq, det_mul, det_mul,
      det_transpose, det_diagonal] at h1
    calc F.det ^ 2 = U.det * (∏ i, lam i ^ 2) * U.det := h1
      _ = U.det ^ 2 * (∏ i, lam i) ^ 2 := by rw [Finset.prod_pow]; ring
      _ = (jacobianFromStretch lam) ^ 2 := by rw [hU_sq, one_mul, jacobianFromStretch_def]
  have hJ_pos : 0 < jacobianFromStretch lam := jacobianFromStretch_pos hlam
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with h | h
  · exact h
  · linarith

/-- Spectral decomposition of `B = F Fᵀ = \hat U * diag(λ²) * \hat Uᵀ`. -/
theorem leftCauchyGreen_eq_spatialEigenframe_conj
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    leftCauchyGreen F =
      spatialEigenframe F U lam * diagonal (fun i ↦ (lam i) ^ 2) *
        (spatialEigenframe F U lam)ᵀ := by
  have hF_svd := eq_spatialEigenframe_mul_diagonal_mul_transpose (F := F) hU hlam
  rw [leftCauchyGreen_def]
  nth_rw 1 [← hF_svd]
  nth_rw 2 [← hF_svd]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose]
  calc spatialEigenframe F U lam * diagonal lam * Uᵀ *
        (U * (diagonal lam * (spatialEigenframe F U lam)ᵀ))
      = spatialEigenframe F U lam * diagonal lam * (Uᵀ * U) * diagonal lam *
          (spatialEigenframe F U lam)ᵀ := by simp only [Matrix.mul_assoc]
    _ = spatialEigenframe F U lam * (diagonal lam * diagonal lam) *
          (spatialEigenframe F U lam)ᵀ := by
          rw [unitary_transpose_mul_ps hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = spatialEigenframe F U lam * diagonal (fun i ↦ (lam i) ^ 2) *
          (spatialEigenframe F U lam)ᵀ := by
          rw [diagonal_mul_diagonal]; simp only [sq]

/-- Spectral decomposition of `V = √(F Fᵀ) = \hat U * diag(λ) * \hat Uᵀ`. -/
theorem leftStretch_eq_spatialEigenframe_conj
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hC : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ) :
    leftStretch F =
      spatialEigenframe F U lam * diagonal lam * (spatialEigenframe F U lam)ᵀ := by
  let Uhat := spatialEigenframe F U lam
  have hUhat : Uhat ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
    spatialEigenframe_mem_unitaryGroup hU hlam hC
  let M := Uhat * diagonal lam * Uhatᵀ
  have hB_psd : 0 ≤ leftCauchyGreen F :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_leftCauchyGreen F)
  have hM_psd : 0 ≤ M :=
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conj_diagonal_nonneg Uhat fun i ↦ (hlam i).le)
  rw [leftStretch_def, CFC.sqrt_eq_iff (leftCauchyGreen F) M hB_psd hM_psd]
  calc M * M = Uhat * diagonal lam * (Uhatᵀ * Uhat) * diagonal lam * Uhatᵀ := by
        simp only [M, Matrix.mul_assoc]
    _ = Uhat * diagonal (fun i ↦ (lam i) ^ 2) * Uhatᵀ := by
        rw [unitary_transpose_mul_ps hUhat, Matrix.mul_one, Matrix.mul_assoc Uhat,
          diagonal_mul_diagonal]
        simp only [sq]
    _ = leftCauchyGreen F := (leftCauchyGreen_eq_spatialEigenframe_conj hU hlam).symm

/-- Spectral decomposition of `log V = \hat U * diag(log λ) * \hat Uᵀ`. -/
theorem henckyLogStrain_eq_spatialEigenframe_conj
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hC : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ) :
    henckyLogStrain F =
      spatialEigenframe F U lam * diagonal (fun i ↦ Real.log (lam i)) *
        (spatialEigenframe F U lam)ᵀ := by
  let Uhat := spatialEigenframe F U lam
  have hUhat : Uhat ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
    spatialEigenframe_mem_unitaryGroup hU hlam hC
  have hV := leftStretch_eq_spatialEigenframe_conj hU hlam hC
  have hV_spec : spectrum ℝ (leftStretch F) ⊆ Set.Ioi (0 : ℝ) := by
    rw [hV, spectrum_conj_orthogonal_ps hUhat, _root_.spectrum_diagonal]
    rintro x ⟨i, rfl⟩; exact hlam i
  have hlog_eq : Matrix.IsPermEquivariantOn (fun x : Fin 3 → ℝ ↦ fun i ↦ Real.log (x i))
      (Set.Ioi (0 : ℝ)) := fun _ _ _ ↦ rfl
  rw [henckyLogStrain_def, ← Matrix.spectralLift_cfc_eq_on
    (f := fun x i ↦ Real.log (x i)) (fun _ _ _ ↦ rfl) (isSymm_leftStretch F) hV_spec,
    Matrix.spectralLift_eq_orthogonal_conj hlog_eq hUhat hV hlam]

/-- Orthonormal spectral decomposition of Kirchhoff stress `τ = \hat U * diag(λ² s) * \hat Uᵀ`
(`\eqref{eqtau2}`). -/
theorem kirchhoffFromPK2_eq_spatialEigenframe_conj
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) (s : Fin 3 → ℝ) :
    kirchhoffFromPK2 F (U * diagonal s * Uᵀ) =
      spatialEigenframe F U lam * diagonal (fun i ↦ (lam i) ^ 2 * s i) *
        (spatialEigenframe F U lam)ᵀ := by
  have hF_svd := eq_spatialEigenframe_mul_diagonal_mul_transpose (F := F) hU hlam
  have hUTU := unitary_transpose_mul_ps hU
  rw [kirchhoffFromPK2_def]
  nth_rw 1 [← hF_svd]
  nth_rw 2 [← hF_svd]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose]
  calc spatialEigenframe F U lam * diagonal lam * Uᵀ * (U * diagonal s * Uᵀ) *
        (U * (diagonal lam * (spatialEigenframe F U lam)ᵀ))
      = spatialEigenframe F U lam * diagonal lam * (Uᵀ * U) * diagonal s * (Uᵀ * U) *
          diagonal lam * (spatialEigenframe F U lam)ᵀ := by simp only [Matrix.mul_assoc]
    _ = spatialEigenframe F U lam * (diagonal lam * diagonal s * diagonal lam) *
          (spatialEigenframe F U lam)ᵀ := by
          rw [hUTU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = spatialEigenframe F U lam * diagonal (fun i ↦ (lam i) ^ 2 * s i) *
          (spatialEigenframe F U lam)ᵀ := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [diagonal_apply_eq]; ring
          · simp [hij]

/-- Orthonormal spectral decomposition of Cauchy stress
`σ = \hat U * diag((λ² / det F) s) * \hat Uᵀ`
(`\eqref{eq:princ_stresses_sigmaa}`, `\eqref{eq:princ_stresses_sigma}`). -/
theorem cauchyFromPK2_eq_spatialEigenframe_conj
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) (s : Fin 3 → ℝ) :
    cauchyFromPK2 F (U * diagonal s * Uᵀ) =
      spatialEigenframe F U lam * diagonal (fun i ↦ ((lam i) ^ 2 / F.det) * s i) *
        (spatialEigenframe F U lam)ᵀ := by
  rw [cauchyFromPK2_eq_inv_det_smul_kirchhoffFromPK2,
    kirchhoffFromPK2_eq_spatialEigenframe_conj hU hlam s,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [div_eq_mul_inv]; ring
  · simp [hij]

/-- **Equation `\eqref{eqeigenvaluessigma}` & L2944–2965**: `u^j := F . U^j` is an eigenvector of
`σ = (det F)⁻¹ F S₂ Fᵀ` with principal Cauchy stress eigenvalue `((λ_j² / det F) * s_j)`. -/
theorem cauchyFromPK2_mulVec_spatialEigenvector
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hC : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ)
    (s : Fin 3 → ℝ) (j : Fin 3) :
    cauchyFromPK2 F (U * diagonal s * Uᵀ) *ᵥ spatialEigenvector F U j =
      (((lam j) ^ 2 / F.det) * s j) • spatialEigenvector F U j := by
  have hcol : (spatialEigenframe F U lam)ᵀ *ᵥ spatialEigenvector F U j =
      lam j • Pi.single j 1 := by
    have hUhat := spatialEigenframe_mem_unitaryGroup hU hlam hC
    have hUTU := unitary_transpose_mul_ps hUhat
    have hu : spatialEigenvector F U j = lam j • (fun r ↦ spatialEigenframe F U lam r j) := by
      rw [spatialEigenframe_col, smul_smul, mul_inv_cancel₀ (hlam j).ne', one_smul]
    rw [hu, mulVec_smul]
    congr 1
    ext i
    have hentry := congrFun (congrFun hUTU i) j
    simpa only [Matrix.mul_apply, Matrix.one_apply, mulVec, dotProduct, Pi.single_apply,
      eq_comm] using hentry
  rw [cauchyFromPK2_eq_spatialEigenframe_conj hU hlam s, ← mulVec_mulVec, ← mulVec_mulVec, hcol,
    mulVec_smul, mulVec_smul]
  have hdiag_single :
      diagonal (fun i ↦ ((lam i) ^ 2 / F.det) * s i) *ᵥ Pi.single j (1 : ℝ) =
        (((lam j) ^ 2 / F.det) * s j) • Pi.single j 1 := by
    ext i; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_single, mulVec_smul]
  have hframe_single : spatialEigenframe F U lam *ᵥ Pi.single j 1 =
      fun r ↦ spatialEigenframe F U lam r j := by
    ext r; simp [mulVec, dotProduct, Pi.single_apply]
  rw [hframe_single, spatialEigenframe_col, smul_smul, smul_smul]
  congr 1
  have hne : lam j ≠ 0 := (hlam j).ne'
  field_simp [hne]

/-- **Equation `\eqref{eqtau2}`**: `u^j := F . U^j` is an eigenvector of `τ = F S₂ Fᵀ` with
principal Kirchhoff stress eigenvalue `λ_j² * s_j`. -/
theorem kirchhoffFromPK2_mulVec_spatialEigenvector
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hC : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ)
    (s : Fin 3 → ℝ) (j : Fin 3) :
    kirchhoffFromPK2 F (U * diagonal s * Uᵀ) *ᵥ spatialEigenvector F U j =
      ((lam j) ^ 2 * s j) • spatialEigenvector F U j := by
  rw [kirchhoffFromPK2_eq_det_smul_cauchyFromPK2 hF, smul_mulVec,
    cauchyFromPK2_mulVec_spatialEigenvector hU hlam hC s j, smul_smul]
  congr 1; field_simp [hF]

/-- Each spatial eigenvector `u^j = F . U^j` is nonzero and distinct indices yield distinct
vectors (`Leblond.tex` L1731, L2993). -/
theorem spatialEigenvector_ne_zero
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) (j : Fin 3) :
    spatialEigenvector F U j ≠ 0 := by
  intro h0
  have hcol0 : ∀ r, U r j = 0 := fun r ↦ by
    have hvec : (fun r ↦ U r j) = 0 := by
      calc (fun r ↦ U r j) = (F⁻¹ * F) *ᵥ (fun r ↦ U r j) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF), one_mulVec]
        _ = F⁻¹ *ᵥ spatialEigenvector F U j := by rw [spatialEigenvector_def, mulVec_mulVec]
        _ = 0 := by rw [h0, mulVec_zero]
    exact congrFun hvec r
  have h1 := congrFun (congrFun (unitary_transpose_mul_ps hU) j) j
  simp [Matrix.mul_apply, hcol0] at h1

theorem spatialEigenvector_injective
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) :
    Function.Injective (spatialEigenvector F U) := by
  intro i j hij
  by_contra hne
  have hcol_eq : (fun r ↦ U r i) = (fun r ↦ U r j) := by
    calc (fun r ↦ U r i) = (F⁻¹ * F) *ᵥ (fun r ↦ U r i) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF), one_mulVec]
      _ = F⁻¹ *ᵥ spatialEigenvector F U i := by rw [spatialEigenvector_def, mulVec_mulVec]
      _ = F⁻¹ *ᵥ spatialEigenvector F U j := by rw [hij]
      _ = (F⁻¹ * F) *ᵥ (fun r ↦ U r j) := by rw [spatialEigenvector_def, mulVec_mulVec]
      _ = (fun r ↦ U r j) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF), one_mulVec]
  have hdiag := congrFun (congrFun (unitary_transpose_mul_ps hU) i) i
  have hoff := congrFun (congrFun (unitary_transpose_mul_ps hU) i) j
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq, one_apply_ne hne] at hdiag hoff
  have hsame : (∑ x, U x i * U x j) = ∑ x, U x i * U x i :=
    Finset.sum_congr rfl fun x _ ↦ by rw [congrFun hcol_eq x]
  linarith

/-- Orthonormal outer-product decomposition `σ = ∑ i, σ_i (\hat u^i ⊗ \hat u^i)`. -/
theorem cauchyFromPK2_eq_sum_unitSpatialEigenvector
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) (s : Fin 3 → ℝ) :
    cauchyFromPK2 F (U * diagonal s * Uᵀ) =
      ∑ i : Fin 3, (((lam i) ^ 2 / F.det) * s i) •
        rankOneOuter (fun r ↦ spatialEigenframe F U lam r i)
          (fun r ↦ spatialEigenframe F U lam r i) := by
  rw [cauchyFromPK2_eq_spatialEigenframe_conj hU hlam s, sum_rankOneOuter_eigenvectors_eq]

/-- Unnormalized outer-product pushforward `σ = ∑ i, (s_i / det F) • (u^i ⊗ u^i)` in terms of
`u^i = F . U^i` (repairing the extra `λ_i²` factor in `Leblond.tex` L1714 & L2976). -/
theorem cauchyFromPK2_eq_sum_spatialEigenvector
    {F U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ)
    {lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) (s : Fin 3 → ℝ) :
    cauchyFromPK2 F (U * diagonal s * Uᵀ) =
      ∑ i : Fin 3, (s i / F.det) •
        rankOneOuter (spatialEigenvector F U i) (spatialEigenvector F U i) := by
  rw [cauchyFromPK2_eq_sum_unitSpatialEigenvector hU hlam s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r c
  have hcol := spatialEigenframe_col F U lam i
  have hr := congrFun hcol r
  have hc := congrFun hcol c
  have hne : lam i ≠ 0 := (hlam i).ne'
  simp only [Matrix.smul_apply, smul_eq_mul, rankOneOuter_apply, hr, hc, Pi.smul_apply]
  field_simp [hne]

/-- Discrepancy witness for `Leblond.tex` L1714 and L2976: at `F = 2 • 1`, `U = 1`, `λ = (2,2,2)`,
`s = (1,1,1)` (`S₂ = 1`, derived from `W(E) = tr E`), `σ = (1/2) • 1`, whereas the unnormalized sum
`∑ i, ((λ_i² / det F) * s_i) • (u^i ⊗ u^i)` equals `2 • 1 ≠ σ`. -/
theorem exists_unnormalized_spatialEigenvector_sum_ne :
    ∃ (F U : Matrix (Fin 3) (Fin 3) ℝ) (lam s : Fin 3 → ℝ),
      0 < F.det ∧ U ∈ Matrix.unitaryGroup (Fin 3) ℝ ∧ (∀ i, 0 < lam i) ∧
      Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ ∧
      cauchyFromPK2 F (U * diagonal s * Uᵀ) ≠
        ∑ i : Fin 3, (((lam i) ^ 2 / F.det) * s i) •
          rankOneOuter (spatialEigenvector F U i) (spatialEigenvector F U i) := by
  let F : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let U : Matrix (Fin 3) (Fin 3) ℝ := 1
  let lam : Fin 3 → ℝ := fun _ ↦ 2
  let s : Fin 3 → ℝ := fun _ ↦ 1
  have hF_det : F.det = 8 := by simp [F, Fintype.card_fin]; norm_num
  refine ⟨F, U, lam, s, by linarith, Submonoid.one_mem _, fun _ ↦ by norm_num, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, U, lam, Matrix.rightCauchyGreen_apply, Fin.sum_univ_three] <;> norm_num
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [cauchyFromPK2_def, hF_det, U, s, F, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, rankOneOuter_apply, spatialEigenvector_def, mulVec, dotProduct,
      Fin.sum_univ_three, diagonal_one, Matrix.mul_one, transpose_one, lam] at h00
    norm_num at h00

/-- **Global Cauchy spectral-lift bridge**: for any `S₃`-equivariant PK2 principal response `sBreve`
on `(-1/2, ∞)` and any `F` with `0 < F.det`, pushing forward `S₂(E) = spectralLift sBreve E` gives
`σ(F) = spectralLift (logCauchyAux sBreve) (henckyLogStrain F)`. -/
theorem cauchyFromPK2_spectralLift_eq_henckyLogStrain
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs : Matrix.IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    cauchyFromPK2 F (Matrix.spectralLift sBreve (Matrix.greenStVenant F)) =
      Matrix.spectralLift (logCauchyAux sBreve) (henckyLogStrain F) := by
  have hC_pd : (Matrix.rightCauchyGreen F).PosDef :=
    Matrix.posDef_rightCauchyGreen_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr hF.ne'.isUnit)
  have hH_C := hC_pd.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℝ := hH_C.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ := hH_C.eigenvectorUnitary.prop
  let d : Fin 3 → ℝ := hH_C.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hC_pd.eigenvalues_pos
  let lam : Fin 3 → ℝ := fun i ↦ Real.sqrt (d i)
  have hlam : ∀ i, 0 < lam i := fun i ↦ Real.sqrt_pos.mpr (hd_pos i)
  have hlam_sq : (fun i ↦ (lam i) ^ 2) = d := funext fun i ↦ Real.sq_sqrt (hd_pos i).le
  have hC_decomp : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
    rw [hlam_sq]
    simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH_C.spectral_theorem
  have hE_decomp : Matrix.greenStVenant F = U * diagonal (strainFromStretch lam) * Uᵀ := by
    rw [Matrix.greenStVenant_def, ← Matrix.rightCauchyGreen_def, hC_decomp]
    have h1U : (1 : Matrix (Fin 3) (Fin 3) ℝ) = U * 1 * Uᵀ := by
      rw [Matrix.mul_one, unitary_mul_transpose_ps hU]
    have hsub : U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ - 1 =
        U * (diagonal (fun i ↦ (lam i) ^ 2) - 1) * Uᵀ := by
      nth_rw 1 [h1U]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, strainFromStretch_apply]
  have hS₂ : Matrix.spectralLift sBreve (Matrix.greenStVenant F) =
      U * diagonal (sBreve (strainFromStretch lam)) * Uᵀ :=
    Matrix.spectralLift_eq_orthogonal_conj hs hU hE_decomp
      (neg_half_lt_strainFromStretch_of_pos hlam)
  have hUhat : spatialEigenframe F U lam ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
    spatialEigenframe_mem_unitaryGroup hU hlam hC_decomp
  have hlogV := henckyLogStrain_eq_spatialEigenframe_conj hU hlam hC_decomp
  have hdet_eq := det_eq_jacobianFromStretch hF hU hlam hC_decomp
  rw [hS₂, cauchyFromPK2_eq_spatialEigenframe_conj hU hlam,
    Matrix.spectralLift_eq_orthogonal_conj (isPermEquivariantOn_logCauchyAux hs) hUhat hlogV
      (fun _ ↦ Set.mem_univ _)]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, logCauchyAux_log_eq hlam i, hdet_eq]
  · simp [hij]

/-- **Global Kirchhoff spectral-lift bridge**: for any `S₃`-equivariant PK2 principal response
`sBreve` on `(-1/2, ∞)` and any `F` with `0 < F.det`, pushing forward
`S₂(E) = spectralLift sBreve E` gives
`τ(F) = spectralLift (logKirchhoffAux sBreve) (henckyLogStrain F)`. -/
theorem kirchhoffFromPK2_spectralLift_eq_henckyLogStrain
    {sBreve : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hs : Matrix.IsPermEquivariantOn sBreve (Set.Ioi (-1 / 2 : ℝ)))
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    kirchhoffFromPK2 F (Matrix.spectralLift sBreve (Matrix.greenStVenant F)) =
      Matrix.spectralLift (logKirchhoffAux sBreve) (henckyLogStrain F) := by
  have hC_pd : (Matrix.rightCauchyGreen F).PosDef :=
    Matrix.posDef_rightCauchyGreen_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr hF.ne'.isUnit)
  have hH_C := hC_pd.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℝ := hH_C.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ := hH_C.eigenvectorUnitary.prop
  let d : Fin 3 → ℝ := hH_C.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hC_pd.eigenvalues_pos
  let lam : Fin 3 → ℝ := fun i ↦ Real.sqrt (d i)
  have hlam : ∀ i, 0 < lam i := fun i ↦ Real.sqrt_pos.mpr (hd_pos i)
  have hlam_sq : (fun i ↦ (lam i) ^ 2) = d := funext fun i ↦ Real.sq_sqrt (hd_pos i).le
  have hC_decomp : Matrix.rightCauchyGreen F = U * diagonal (fun i ↦ (lam i) ^ 2) * Uᵀ := by
    rw [hlam_sq]
    simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH_C.spectral_theorem
  have hUhat : spatialEigenframe F U lam ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
    spatialEigenframe_mem_unitaryGroup hU hlam hC_decomp
  have hlogV := henckyLogStrain_eq_spatialEigenframe_conj hU hlam hC_decomp
  have hdet_eq := det_eq_jacobianFromStretch hF hU hlam hC_decomp
  rw [kirchhoffFromPK2_eq_det_smul_cauchyFromPK2 hF.ne',
    cauchyFromPK2_spectralLift_eq_henckyLogStrain hs hF,
    Matrix.spectralLift_eq_orthogonal_conj (isPermEquivariantOn_logCauchyAux hs) hUhat hlogV
      (fun _ ↦ Set.mem_univ _),
    Matrix.spectralLift_eq_orthogonal_conj (isPermEquivariantOn_logKirchhoffAux hs) hUhat hlogV
      (fun _ ↦ Set.mem_univ _),
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, hdet_eq,
      ← jacobianFromLog_log hlam, jacobianFromLog_mul_logCauchyAux]
  · simp [hij]

end SpatialStretchAndPrincipalStress

end Papers.arxiv_2409_01811
