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

public import Papers.arxiv_2409_01811.Hencky

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponentiated Hencky Model (Section 4, Item 6)

Constitutive analysis of the exponentiated Hencky model (`Leblond.tex`, Section 4, Item 6,
lines 3573–3577), linking the spatial energy `expHenckyEnergy` to `expHenckyLogEnergySymm`,
the symmetric Green–Lagrange strain energy `expHenckyStrainEnergySymm`, its principal-strain
reduction `expHenckyStrainEnergyAux`, and the PK2 response `expHenckyPK2Principal`.

Section 4, Item 6 states `CSP` under only `0 < μ` and `0 < 2 μ + 3 λ` with exponent parameters
`k, \hat k` left implicit. We establish the sharp sufficient conditions
`0 < μ`, `0 ≤ λ`, `3 / 8 < k`, and `1 / 8 < \hat k` (`expHencky_isTSTSMPlusPlus`,
`expHencky_satisfiesCSP`, `expHencky_hyperelastic_satisfiesCSP`,
`expHencky_satisfiesBakerEricksen`), and prove three explicit counterexamples showing necessity of
`0 ≤ λ`, `3 / 8 < k`, and `1 / 8 < \hat k`: `expHencky_counterexample_negative_lambda`,
`expHencky_counterexample_small_k`, and `expHencky_counterexample_small_khat`.

## Main declarations (in `Papers.arxiv_2409_01811`)

- **Energies & principal PK2 response**: `expHenckyEnergy`, `expHenckyLogEnergySymm`,
  `expHenckyStrainEnergyAux`, `expHenckyStrainEnergySymm`, `expHenckyPK2Principal`,
  `isPermEquivariantOn_expHenckyPK2Principal`, `contDiffOn_expHenckyPK2Principal`.
- **Variational energy & stress linkage**: `expHenckyEnergy_eq_expHenckyLogEnergySymm`,
  `expHenckyEnergy_eq_expHenckyStrainEnergySymm`, `logEnergyAux_expHenckyStrainEnergyAux`,
  `energyOfStrainEigenvalues_expHenckyStrainEnergySymm`,
  `logStrainEnergySymm_expHenckyStrainEnergySymm`, `fderiv_expHenckyStrainEnergyAux_single`,
  `hyperelasticPK2Stress_expHenckyStrainEnergySymm`, `logKirchhoffAux_expHenckyPK2Principal`,
  `logCauchyAux_expHenckyPK2Principal`, `toMatrix_gradient_expHenckyLogEnergySymm`,
  `gradient_expHenckyLogEnergySymm_eq_logKirchhoffAux`,
  `kirchhoffFromPK2_expHencky_eq_gradient_logEnergySymm`.
- **Repaired global `TSTS-M⁺⁺` / `CSP` / `BE⁺` theorems**: `expHencky_isTSTSMPlusPlus`,
  `expHencky_satisfiesCSP`, `expHencky_hyperelastic_satisfiesCSP`,
  `expHencky_satisfiesBakerEricksen`.
- **Sharpness & errata counterexamples**: `expHencky_counterexample_negative_lambda`,
  `expHencky_counterexample_small_k`, `expHencky_counterexample_small_khat`.

## Source correspondence

- `Leblond.tex`, Section 4 (`Conclusion and open questions`),
  Item 6 (lines 3573–3577).

## Formalization Notes

- In `Leblond.tex` (Section 4, Item 6, lines 3573–3577), the
  exponentiated Hencky energy is claimed to satisfy `CSP` throughout assuming only `0 < μ` and
  `0 < 2 μ + 3 λ` with `k, \hat k` unspecified. Without `0 ≤ λ`, `3 / 8 < k`, and
  `1 / 8 < \hat k`, `TSTS-M⁺⁺` and `CSP` fail (`expHencky_counterexample_negative_lambda`,
  `expHencky_counterexample_small_k`, `expHencky_counterexample_small_khat`), whereas `CSP` holds
  globally under `0 < μ`, `0 ≤ λ`, `3 / 8 < k`, `1 / 8 < \hat k`.
-/

public section

namespace Papers.arxiv_2409_01811

open Filter Matrix NormedSpace Topology
open scoped ContDiff Matrix InnerProductSpace Matrix.Norms.Frobenius

section PrivateHelpers

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Symm3 := Matrix.SymmFrobenius (Fin 3)
private abbrev projFin3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma unitary_mul_transpose_ehk {Q : Mat3} (hQ : Q ∈ unitaryGroup (Fin 3) ℝ) :
    Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul_ehk {Q : Mat3} (hQ : Q ∈ unitaryGroup (Fin 3) ℝ) :
    Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma norm_sq_ofIsSymm_ehk {A : Mat3} (hA : A.IsSymm) :
    ‖A‖ ^ 2 = ‖SymmFrobenius.ofIsSymm A hA‖ ^ 2 := by
  have h1 : ‖A‖ ^ 2 = (A * A).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [h1, SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm]

private lemma hasFDerivAt_halfLogCoord_ehk (e : Fin 3 → ℝ) (he : ∀ k, -1 / 2 < e k) (k : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * x k))
      ((1 / (1 + 2 * e k)) • projFin3 k) e := by
  have hpos : 0 < 1 + 2 * e k := by linarith [he k]
  have hinner : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 + 2 * x k) ((2 : ℝ) • projFin3 k) e :=
    (((projFin3 k).hasFDerivAt.const_mul 2).const_add 1).congr_fderiv (by
      ext v; simp [projFin3, smul_eq_mul])
  exact (((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt e hinner).const_mul
    (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [projFin3]; field_simp [hpos.ne'])

private lemma green_log_decomp_ehk {G : Mat3} (hG : G.det ≠ 0) :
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
  nth_rw 1 [show (1 : Mat3) = U * 1 * Uᵀ by rw [Matrix.mul_one, unitary_mul_transpose_ehk hU]]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, strainFromLog_apply]

end PrivateHelpers

/-! ### 1. Exponentiated Hencky Energies and Variational Stress Linkage -/

section ExponentiatedHencky

/-- Exponentiated Hencky energy
`W(F) = (μ / k) exp(k ‖log V‖²) + (λ / (2 \hat k)) exp(\hat k tr(log V)²)` (`L3575`). -/
noncomputable def expHenckyEnergy (mu lam k khat : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (mu / k) * Real.exp (k * ‖henckyLogStrain F‖ ^ 2) +
    (lam / (2 * khat)) * Real.exp (khat * (henckyLogStrain F).trace ^ 2)

theorem expHenckyEnergy_def (mu lam k khat : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    expHenckyEnergy mu lam k khat F =
      (mu / k) * Real.exp (k * ‖henckyLogStrain F‖ ^ 2) +
        (lam / (2 * khat)) * Real.exp (khat * (henckyLogStrain F).trace ^ 2) := by rfl

/-- Logarithmic strain-space exponentiated Hencky energy `\widehat W(H)` on `Sym(3)`. -/
noncomputable def expHenckyLogEnergySymm (mu lam k khat : ℝ) (H : Matrix.SymmFrobenius (Fin 3)) :
    ℝ :=
  (mu / k) * Real.exp (k * ‖H‖ ^ 2) +
    (lam / (2 * khat)) * Real.exp (khat * H.toMatrix.trace ^ 2)

theorem expHenckyLogEnergySymm_def (mu lam k khat : ℝ) (H : Matrix.SymmFrobenius (Fin 3)) :
    expHenckyLogEnergySymm mu lam k khat H =
      (mu / k) * Real.exp (k * ‖H‖ ^ 2) +
        (lam / (2 * khat)) * Real.exp (khat * H.toMatrix.trace ^ 2) := by rfl

/-- Principal Green–Lagrange strain energy `\breve W(e)` of the exponentiated Hencky model. -/
noncomputable def expHenckyStrainEnergyAux (mu lam k khat : ℝ) (e : Fin 3 → ℝ) : ℝ :=
  (mu / k) * Real.exp (k * ∑ m : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) +
    (lam / (2 * khat)) *
      Real.exp (khat * (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2)

theorem expHenckyStrainEnergyAux_def (mu lam k khat : ℝ) (e : Fin 3 → ℝ) :
    expHenckyStrainEnergyAux mu lam k khat e =
      (mu / k) * Real.exp (k * ∑ m : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) +
        (lam / (2 * khat)) *
          Real.exp (khat * (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) := by rfl

/-- Green–Lagrange strain energy `W(E) = \widehat W((1/2) log(I + 2 E))` on `Sym(3)`. -/
noncomputable def expHenckyStrainEnergySymm (mu lam k khat : ℝ)
    (E : Matrix.SymmFrobenius (Fin 3)) : ℝ :=
  expHenckyLogEnergySymm mu lam k khat (materialLogStrainSymm E)

theorem expHenckyStrainEnergySymm_def (mu lam k khat : ℝ)
    (E : Matrix.SymmFrobenius (Fin 3)) :
    expHenckyStrainEnergySymm mu lam k khat E =
      expHenckyLogEnergySymm mu lam k khat (materialLogStrainSymm E) := by rfl

/-- Principal PK2 response `\breve s(e)` of the exponentiated Hencky model. -/
noncomputable def expHenckyPK2Principal (mu lam k khat : ℝ) (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (1 / (1 + 2 * e i)) *
    (2 * mu * Real.exp (k * ∑ m : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) *
        ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) +
      lam * Real.exp (khat * (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) *
        (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m)))

theorem expHenckyPK2Principal_def (mu lam k khat : ℝ) (e : Fin 3 → ℝ) :
    expHenckyPK2Principal mu lam k khat e = fun i ↦ (1 / (1 + 2 * e i)) *
      (2 * mu * Real.exp (k * ∑ m : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) *
          ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) +
        lam * Real.exp (khat * (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) *
          (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m))) := by rfl

@[simp, grind =] theorem expHenckyPK2Principal_apply (mu lam k khat : ℝ) (e : Fin 3 → ℝ)
    (i : Fin 3) :
    expHenckyPK2Principal mu lam k khat e i = (1 / (1 + 2 * e i)) *
      (2 * mu * Real.exp (k * ∑ m : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) *
          ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) +
        lam * Real.exp (khat * (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2) *
          (∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m))) := by rfl

theorem isPermEquivariantOn_expHenckyPK2Principal (mu lam k khat : ℝ) :
    Matrix.IsPermEquivariantOn (expHenckyPK2Principal mu lam k khat) (Set.Ioi (-1 / 2 : ℝ)) :=
  fun σ e _ ↦ funext fun i ↦ by
    have hs1 := Equiv.sum_comp σ fun m ↦ ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2
    have hs2 := Equiv.sum_comp σ fun m ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * e m)
    simp only [expHenckyPK2Principal_apply, Function.comp_apply, hs1, hs2]

theorem contDiffOn_expHenckyPK2Principal (mu lam k khat : ℝ) :
    ContDiffOn ℝ 1 (expHenckyPK2Principal mu lam k khat) {x | ∀ i, -1 / 2 < x i} := by
  have hlog (m : Fin 3) :
      ContDiffOn ℝ 1 (fun e : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * e m))
        {x | ∀ i, -1 / 2 < x i} :=
    contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_const.mul
      (projFin3 m).contDiff.contDiffOn)).log fun e he ↦ by
        have hm : -1 / 2 < e m := he m; dsimp [projFin3]; linarith)
  have hsum : ContDiffOn ℝ 1
      (fun e : Fin 3 → ℝ ↦ ∑ m : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e m))
      {x | ∀ i, -1 / 2 < x i} := ContDiffOn.sum fun m _ ↦ hlog m
  have hsq : ContDiffOn ℝ 1
      (fun e : Fin 3 → ℝ ↦ ∑ m : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e m)) ^ 2)
      {x | ∀ i, -1 / 2 < x i} := ContDiffOn.sum fun m _ ↦ (hlog m).pow 2
  rw [contDiffOn_pi]; intro i
  refine (contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul
      (projFin3 i).contDiff.contDiffOn)) fun e he ↦ by
        have hi : -1 / 2 < e i := he i; dsimp [projFin3]; linarith).mul ?_
  exact ((contDiffOn_const.mul (contDiffOn_const.mul hsq).exp).mul (hlog i)).add
    ((contDiffOn_const.mul (contDiffOn_const.mul (hsum.pow 2)).exp).mul hsum)

/-- Spatial/logarithmic energy match `expHenckyEnergy(F) = expHenckyLogEnergySymm(log V)`. -/
theorem expHenckyEnergy_eq_expHenckyLogEnergySymm (mu lam k khat : ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    expHenckyEnergy mu lam k khat F = expHenckyLogEnergySymm mu lam k khat
      (Matrix.SymmFrobenius.ofIsSymm (henckyLogStrain F) (isSymm_henckyLogStrain F)) := by
  rw [expHenckyEnergy_def, expHenckyLogEnergySymm_def,
    norm_sq_ofIsSymm_ehk (isSymm_henckyLogStrain F), SymmFrobenius.toMatrix_ofIsSymm]

/-- Deformation-gradient to Green–Lagrange energy match `W(F) = W(E(F))`. -/
theorem expHenckyEnergy_eq_expHenckyStrainEnergySymm (mu lam k khat : ℝ)
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    expHenckyEnergy mu lam k khat F = expHenckyStrainEnergySymm mu lam k khat
      (Matrix.SymmFrobenius.ofIsSymm (Matrix.greenStVenant F) (Matrix.isSymm_greenStVenant F)) := by
  rw [expHenckyEnergy_def, expHenckyStrainEnergySymm_def, expHenckyLogEnergySymm_def,
    norm_sq_henckyLogStrain_eq_materialLogStrainSymm hF,
    trace_henckyLogStrain_eq_materialLogStrainSymm hF]

/-- Logarithmic principal energy match `\widehat W(z)`. -/
theorem logEnergyAux_expHenckyStrainEnergyAux (mu lam k khat : ℝ) (z : Fin 3 → ℝ) :
    logEnergyAux (expHenckyStrainEnergyAux mu lam k khat) z =
      (mu / k) * Real.exp (k * ∑ m : Fin 3, (z m) ^ 2) +
        (lam / (2 * khat)) * Real.exp (khat * (∑ m : Fin 3, z m) ^ 2) := by
  simp only [logEnergyAux_apply, expHenckyStrainEnergyAux_def, strainFromLog_apply]
  have hhalf (m : Fin 3) : (1 / 2 : ℝ) * Real.log (1 + 2 * ((1 / 2 : ℝ) *
      (Real.exp (2 * z m) - 1))) = z m := by
    rw [show 1 + 2 * ((1 / 2 : ℝ) * (Real.exp (2 * z m) - 1)) = Real.exp (2 * z m) by ring,
      Real.log_exp]; ring
  simp_rw [hhalf]

/-- Reduction of `expHenckyStrainEnergySymm` to principal Green–Lagrange strains `e > -1/2`. -/
theorem energyOfStrainEigenvalues_expHenckyStrainEnergySymm (mu lam k khat : ℝ)
    {e : Fin 3 → ℝ} (he : ∀ i, -1 / 2 < e i) :
    energyOfStrainEigenvalues (expHenckyStrainEnergySymm mu lam k khat) e =
      expHenckyStrainEnergyAux mu lam k khat e := by
  simp only [energyOfStrainEigenvalues_def, expHenckyStrainEnergySymm_def,
    expHenckyLogEnergySymm_def]
  have hmat := materialLogStrainSymm_diagonal he
  have hnorm : ‖materialLogStrainSymm (SymmFrobenius.ofIsSymm (diagonal e) (isSymm_diagonal e))‖ ^
      2 = ∑ i : Fin 3, ((1 / 2 : ℝ) * Real.log (1 + 2 * e i)) ^ 2 := by
    rw [SymmFrobenius.norm_sq_eq_sum_sq, hmat]; simp [Finset.mem_univ, diagonal_apply]
  have htr : (materialLogStrainSymm (SymmFrobenius.ofIsSymm (diagonal e)
      (isSymm_diagonal e))).toMatrix.trace = ∑ i : Fin 3, (1 / 2 : ℝ) * Real.log (1 + 2 * e i) := by
    rw [hmat, trace_diagonal]
  rw [hnorm, htr, expHenckyStrainEnergyAux_def]

/-- Logarithmic-strain energy pullback for the exponentiated Hencky model. -/
theorem logStrainEnergySymm_expHenckyStrainEnergySymm (mu lam k khat : ℝ)
    (H : Matrix.SymmFrobenius (Fin 3)) :
    logStrainEnergySymm (expHenckyStrainEnergySymm mu lam k khat) H =
      expHenckyLogEnergySymm mu lam k khat H := by
  rw [logStrainEnergySymm_def, expHenckyStrainEnergySymm_def,
    materialLogStrainSymm_spectralLiftSymm_strainFromLog]

/-- Variational PK2 derivative `\partial \breve W / \partial e_i = \breve s_i` for the
exponentiated Hencky model (`k ≠ 0`, `\hat k ≠ 0`). -/
theorem fderiv_expHenckyStrainEnergyAux_single (mu lam : ℝ) {k khat : ℝ}
    (hk : k ≠ 0) (hkhat : khat ≠ 0) {e : Fin 3 → ℝ} (he : ∀ m, -1 / 2 < e m) (i : Fin 3) :
    fderiv ℝ (expHenckyStrainEnergyAux mu lam k khat) e (Pi.single i 1) =
      expHenckyPK2Principal mu lam k khat e i := by
  let h : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x m ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * x m)
  let dh (m : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := (1 / (1 + 2 * e m)) • projFin3 m
  have hh (m : Fin 3) : HasFDerivAt (fun x ↦ h x m) (dh m) e := hasFDerivAt_halfLogCoord_ehk e he m
  have hN : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ∑ m : Fin 3, (h x m) ^ 2)
      (∑ m : Fin 3, (2 * h e m) • dh m) e :=
    HasFDerivAt.fun_sum fun m _ ↦
      ((hh m).pow 2).congr_fderiv (by ext v; simp [smul_eq_mul])
  have hS : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ∑ m : Fin 3, h x m) (∑ m : Fin 3, dh m) e :=
    HasFDerivAt.fun_sum fun m _ ↦ hh m
  have hterm1 : HasFDerivAt
      (fun x : Fin 3 → ℝ ↦ (mu / k) * Real.exp (k * ∑ m : Fin 3, (h x m) ^ 2))
      ((mu / k) • (Real.exp (k * ∑ m : Fin 3, (h e m) ^ 2) •
        (k • ∑ m : Fin 3, (2 * h e m) • dh m))) e :=
    (((hN.const_mul k).exp).const_mul (mu / k))
  have hterm2 : HasFDerivAt
      (fun x : Fin 3 → ℝ ↦ (lam / (2 * khat)) * Real.exp (khat * (∑ m : Fin 3, h x m) ^ 2))
      ((lam / (2 * khat)) • (Real.exp (khat * (∑ m : Fin 3, h e m) ^ 2) •
        (khat • ((2 * ∑ m : Fin 3, h e m) • ∑ m : Fin 3, dh m)))) e :=
    ((((((hS.pow 2).congr_fderiv
      (by ext v; simp [smul_eq_mul])).const_mul khat).exp).const_mul (lam / (2 * khat))))
  have hsum : HasFDerivAt (expHenckyStrainEnergyAux mu lam k khat)
      ((mu / k) • (Real.exp (k * ∑ m : Fin 3, (h e m) ^ 2) •
          (k • ∑ m : Fin 3, (2 * h e m) • dh m)) +
        (lam / (2 * khat)) • (Real.exp (khat * (∑ m : Fin 3, h e m) ^ 2) •
          (khat • ((2 * ∑ m : Fin 3, h e m) • ∑ m : Fin 3, dh m)))) e := by
    have hfun : ((fun x : Fin 3 → ℝ ↦ (mu / k) * Real.exp (k * ∑ m : Fin 3, (h x m) ^ 2)) +
        fun x : Fin 3 → ℝ ↦
          (lam / (2 * khat)) * Real.exp (khat * (∑ m : Fin 3, h x m) ^ 2)) =
          expHenckyStrainEnergyAux mu lam k khat :=
      funext fun x ↦ (expHenckyStrainEnergyAux_def mu lam k khat x).symm
    exact hfun ▸ hterm1.add hterm2
  rw [hsum.fderiv]
  simp only [add_apply, smul_apply, sum_apply, dh, projFin3, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_ite,
    mul_one, mul_zero, expHenckyPK2Principal_apply]
  dsimp only [h]
  field_simp [hk, hkhat]

/-- `SO(3)` invariance of `expHenckyStrainEnergySymm` on `E > -(1/2) I`. -/
theorem expHenckyStrainEnergySymm_isSpecialOrthogonalInvariantOn (mu lam k khat : ℝ) :
    ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A ∈ Matrix.spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ)),
        expHenckyStrainEnergySymm mu lam k khat
            (Matrix.SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
              (A.isSymm_toMatrix.conjOrthogonal Q)) =
          expHenckyStrainEnergySymm mu lam k khat A := by
  intro Q hQ A hA
  have hQu : Q ∈ unitaryGroup (Fin 3) ℝ := specialUnitaryGroup_le_unitaryGroup hQ
  simp only [expHenckyStrainEnergySymm_def, expHenckyLogEnergySymm_def]
  rw [materialLogStrainSymm_conj_unitary hQu hA]
  set H := materialLogStrainSymm A
  have htr : (SymmFrobenius.ofIsSymm (Q * H.toMatrix * Qᵀ)
      (H.isSymm_toMatrix.conjOrthogonal Q)).toMatrix.trace = H.toMatrix.trace := by
    rw [SymmFrobenius.toMatrix_ofIsSymm, trace_mul_cycle, unitary_transpose_mul_ehk hQu,
      Matrix.one_mul]
  have hnorm : ‖SymmFrobenius.ofIsSymm (Q * H.toMatrix * Qᵀ)
      (H.isSymm_toMatrix.conjOrthogonal Q)‖ ^ 2 = ‖H‖ ^ 2 := by
    rw [SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm,
      SymmFrobenius.norm_sq_eq_trace_sq]
    calc ((Q * H.toMatrix * Qᵀ) * (Q * H.toMatrix * Qᵀ)).trace
        = (Q * H.toMatrix * (Qᵀ * Q) * H.toMatrix * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (H.toMatrix * H.toMatrix) * Qᵀ).trace := by
          rw [unitary_transpose_mul_ehk hQu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (H.toMatrix * H.toMatrix).trace := by
          rw [trace_mul_cycle, unitary_transpose_mul_ehk hQu, Matrix.one_mul]
  rw [hnorm, htr]

/-- Smoothness (`C²`) of `expHenckyStrainEnergySymm` on `E > -(1/2) I`. -/
theorem contDiffOn_expHenckyStrainEnergySymm (mu lam k khat : ℝ) :
    ContDiffOn ℝ 2 (expHenckyStrainEnergySymm mu lam k khat)
      (Matrix.spectralDomain (Fin 3) (Set.Ioi (-1 / 2 : ℝ))) := by
  let Isymm := SymmFrobenius.ofIsSymm (1 : Mat3) isSymm_one
  have htr : (fun X : Symm3 ↦ X.toMatrix.trace) = ⇑(innerSL ℝ Isymm) := funext fun X ↦ by
    rw [innerSL_apply_apply, SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      one_mul]
  have hlog_cd : ContDiff ℝ 2 (expHenckyLogEnergySymm mu lam k khat) := by
    rw [show expHenckyLogEnergySymm mu lam k khat = fun H : Symm3 ↦
        (mu / k) * Real.exp (k * ‖H‖ ^ 2) +
          (lam / (2 * khat)) * Real.exp (khat * (innerSL ℝ Isymm H) ^ 2) from
      funext fun H ↦ by rw [expHenckyLogEnergySymm_def, ← htr]]
    exact (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_norm_sq ℝ)))).add
      (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul ((innerSL ℝ Isymm).contDiff.pow 2))))
  exact hlog_cd.comp_contDiffOn (contDiffOn_materialLogStrainSymm (k := 2))

/-- Variational stress identity: `hyperelasticPK2Stress (expHenckyStrainEnergySymm mu lam k khat)`
equals `spectralLift (expHenckyPK2Principal mu lam k khat)` on Green–Lagrange strains `E(F)`
(`0 < det F`, `k ≠ 0`, `\hat k ≠ 0`). -/
theorem hyperelasticPK2Stress_expHenckyStrainEnergySymm (mu lam : ℝ) {k khat : ℝ}
    (hk : k ≠ 0) (hkhat : khat ≠ 0) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    hyperelasticPK2Stress (expHenckyStrainEnergySymm mu lam k khat) (Matrix.greenStVenant F) =
      Matrix.spectralLift (expHenckyPK2Principal mu lam k khat) (Matrix.greenStVenant F) := by
  have hEs := isSymm_greenStVenant F
  rw [hyperelasticPK2Stress_of_isSymm _ hEs]
  obtain ⟨U, z, hU, _, hE_sp⟩ := green_log_decomp_ehk hF.ne'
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
      DifferentiableAt ℝ (expHenckyStrainEnergySymm mu lam k khat) A := fun A hA ↦
    ((contDiffOn_expHenckyStrainEnergySymm mu lam k khat).differentiableOn
      (by simp) A hA).differentiableAt ((isOpen_spectralDomain isOpen_Ioi).mem_nhds hA)
  rw [gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn
      (by decide : 3 ≤ Fintype.card (Fin 3)) isOpen_Ioi
      (expHenckyStrainEnergySymm_isSpecialOrthogonalInvariantOn mu lam k khat) hW_diff hE_mem,
    SymmFrobenius.toMatrix_ofIsSymm]
  let s0 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun d i ↦
    fderiv ℝ (fun x ↦ expHenckyStrainEnergySymm mu lam k khat
      (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x))) d (Pi.single i 1)
  change spectralLift s0 (greenStVenant F) =
    spectralLift (expHenckyPK2Principal mu lam k khat) (greenStVenant F)
  have hz_lt := neg_half_lt_strainFromLog z
  have hfd_eq : ∀ d, (∀ m, -1 / 2 < d m) → ∀ i,
      s0 d i = expHenckyPK2Principal mu lam k khat d i := fun d hd i ↦ by
    have hev : (fun x ↦ expHenckyStrainEnergySymm mu lam k khat
        (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x))) =ᶠ[𝓝 d]
        expHenckyStrainEnergyAux mu lam k khat :=
      Filter.eventuallyEq_of_mem ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).mem_nhds
        fun m _ ↦ hd m) fun y hy ↦ by
          change energyOfStrainEigenvalues (expHenckyStrainEnergySymm mu lam k khat) y = _
          exact energyOfStrainEigenvalues_expHenckyStrainEnergySymm mu lam k khat
            fun m ↦ hy m (Set.mem_univ m)
    change fderiv ℝ _ d (Pi.single i 1) = _
    rw [hev.fderiv_eq, fderiv_expHenckyStrainEnergyAux_single mu lam hk hkhat hd i]
  have hs0_eq : IsPermEquivariantOn s0 (Set.Ioi (-1 / 2 : ℝ)) := by
    intro σ d hd; ext i; dsimp only [Function.comp_apply]
    rw [hfd_eq (d ∘ ⇑σ) (fun m ↦ hd (σ m)) i, hfd_eq d hd (σ i)]
    exact congrFun (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat σ d hd) i
  rw [spectralLift_eq_orthogonal_conj hs0_eq hU hE_sp hz_lt,
    spectralLift_eq_orthogonal_conj (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat)
      hU hE_sp hz_lt]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq]; exact hfd_eq (strainFromLog z) hz_lt i
  · simp [hij]

/-- Principal logarithmic Kirchhoff stress `\widehat\tau_i(z)` of the exponentiated Hencky model.
-/
theorem logKirchhoffAux_expHenckyPK2Principal (mu lam k khat : ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    logKirchhoffAux (expHenckyPK2Principal mu lam k khat) z i =
      2 * mu * Real.exp (k * ∑ m : Fin 3, (z m) ^ 2) * z i +
        lam * Real.exp (khat * (∑ m : Fin 3, z m) ^ 2) * (∑ m : Fin 3, z m) := by
  rw [logKirchhoffAux_apply, expHenckyPK2Principal_apply]
  simp only [strainFromLog_apply]
  have hhalf (m : Fin 3) : (1 / 2 : ℝ) * Real.log (1 + 2 * ((1 / 2 : ℝ) *
      (Real.exp (2 * z m) - 1))) = z m := by
    rw [show 1 + 2 * ((1 / 2 : ℝ) * (Real.exp (2 * z m) - 1)) = Real.exp (2 * z m) by ring,
      Real.log_exp]; ring
  simp_rw [hhalf]
  rw [show 1 + 2 * ((1 / 2 : ℝ) * (Real.exp (2 * z i) - 1)) = Real.exp (2 * z i) by ring,
    ← mul_assoc, mul_one_div_cancel (Real.exp_pos _).ne', one_mul]

/-- Principal logarithmic Cauchy stress `\widehat\sigma_i(z)` of the exponentiated Hencky model. -/
theorem logCauchyAux_expHenckyPK2Principal (mu lam k khat : ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    logCauchyAux (expHenckyPK2Principal mu lam k khat) z i =
      Real.exp (-∑ m : Fin 3, z m) *
        (2 * mu * Real.exp (k * ∑ m : Fin 3, (z m) ^ 2) * z i +
          lam * Real.exp (khat * (∑ m : Fin 3, z m) ^ 2) * (∑ m : Fin 3, z m)) := by
  have hj := jacobianFromLog_mul_logCauchyAux (expHenckyPK2Principal mu lam k khat) z i
  rw [logKirchhoffAux_expHenckyPK2Principal, jacobianFromLog_def] at hj
  calc logCauchyAux (expHenckyPK2Principal mu lam k khat) z i
      = Real.exp (-∑ m : Fin 3, z m) * (Real.exp (∑ m : Fin 3, z m) *
          logCauchyAux (expHenckyPK2Principal mu lam k khat) z i) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = _ := by rw [hj]

private lemma spectralLift_expHenckyKirchhoff_eq (mu lam k khat : ℝ) {H : Mat3} (hH : H.IsSymm)
    (hH' : ‖SymmFrobenius.ofIsSymm H hH‖ ^ 2 = (H * H).trace) :
    spectralLift (logKirchhoffAux (expHenckyPK2Principal mu lam k khat)) H =
      (2 * mu * Real.exp (k * ‖SymmFrobenius.ofIsSymm H hH‖ ^ 2)) • H +
        (lam * Real.exp (khat * H.trace ^ 2) * H.trace) • (1 : Mat3) := by
  let hHerm := isHermitian_iff_isSymm.mpr hH; let U : Mat3 := hHerm.eigenvectorUnitary
  have hU : U ∈ unitaryGroup (Fin 3) ℝ := hHerm.eigenvectorUnitary.prop
  let d : Fin 3 → ℝ := hHerm.eigenvalues
  have hH_decomp : H = U * diagonal d * Uᵀ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hHerm.spectral_theorem
  have htr : H.trace = ∑ m : Fin 3, d m := by
    conv_lhs => rw [hH_decomp]
    rw [trace_mul_comm, ← Matrix.mul_assoc, unitary_transpose_mul_ehk hU, Matrix.one_mul,
      trace_diagonal]
  have hnorm : ‖SymmFrobenius.ofIsSymm H hH‖ ^ 2 = ∑ m : Fin 3, (d m) ^ 2 := by
    rw [hH', show H * H = U * (diagonal d * diagonal d) * Uᵀ by
        nth_rw 1 [hH_decomp]; rw [hH_decomp]
        calc (U * diagonal d * Uᵀ) * (U * diagonal d * Uᵀ)
            = U * diagonal d * (Uᵀ * U) * diagonal d * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (diagonal d * diagonal d) * Uᵀ := by
              rw [unitary_transpose_mul_ehk hU, Matrix.mul_one]; simp only [Matrix.mul_assoc],
      trace_mul_cycle, unitary_transpose_mul_ehk hU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  calc spectralLift (logKirchhoffAux (expHenckyPK2Principal mu lam k khat)) H
      = U * diagonal (logKirchhoffAux (expHenckyPK2Principal mu lam k khat) d) * Uᵀ :=
        spectralLift_eq_orthogonal_conj
          (isPermEquivariantOn_logKirchhoffAux
            (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat))
          hU hH_decomp (fun _ ↦ Set.mem_univ _)
    _ = U * ((2 * mu * Real.exp (k * ‖SymmFrobenius.ofIsSymm H hH‖ ^ 2)) • diagonal d +
          (lam * Real.exp (khat * H.trace ^ 2) * H.trace) • 1) * Uᵀ := by
        congr 2; ext i j; by_cases hij : i = j
        · subst hij
          rw [diagonal_apply_eq, logKirchhoffAux_expHenckyPK2Principal]
          simp [htr, hnorm]
        · simp [hij]
    _ = (2 * mu * Real.exp (k * ‖SymmFrobenius.ofIsSymm H hH‖ ^ 2)) • (U * diagonal d * Uᵀ) +
          (lam * Real.exp (khat * H.trace ^ 2) * H.trace) • (U * 1 * Uᵀ) := by
        simp [Matrix.mul_add, Matrix.add_mul]
    _ = _ := by rw [← hH_decomp, Matrix.mul_one, unitary_mul_transpose_ehk hU]

/-- Gradient of `expHenckyLogEnergySymm` on `Sym(3)` (`k ≠ 0`, `\hat k ≠ 0`). -/
theorem toMatrix_gradient_expHenckyLogEnergySymm (mu lam : ℝ) {k khat : ℝ}
    (hk : k ≠ 0) (hkhat : khat ≠ 0) (H : Matrix.SymmFrobenius (Fin 3)) :
    (gradient (expHenckyLogEnergySymm mu lam k khat) H).toMatrix =
      (2 * mu * Real.exp (k * ‖H‖ ^ 2)) • H.toMatrix +
        (lam * Real.exp (khat * H.toMatrix.trace ^ 2) * H.toMatrix.trace) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let Isymm := SymmFrobenius.ofIsSymm (1 : Mat3) isSymm_one
  have htr : (fun X : Symm3 ↦ X.toMatrix.trace) = ⇑(innerSL ℝ Isymm) := funext fun X ↦ by
    rw [innerSL_apply_apply, SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      one_mul]
  have htr_fd : HasFDerivAt (fun X : Symm3 ↦ X.toMatrix.trace) (innerSL ℝ Isymm) H :=
    htr ▸ (innerSL ℝ Isymm).hasFDerivAt
  have ht1 := (((hasStrictFDerivAt_norm_sq H).hasFDerivAt.const_mul k).exp).const_mul (mu / k)
  have ht2 := (((htr_fd.pow 2).const_mul khat).exp).const_mul (lam / (2 * khat))
  have hfd : HasFDerivAt (expHenckyLogEnergySymm mu lam k khat)
      (InnerProductSpace.toDual ℝ _
        ((2 * mu * Real.exp (k * ‖H‖ ^ 2)) • H +
          (lam * Real.exp (khat * H.toMatrix.trace ^ 2) * H.toMatrix.trace) • Isymm)) H := by
    have hfun : ((fun X : Symm3 ↦ (mu / k) * Real.exp (k * ‖X‖ ^ 2)) +
        fun X : Symm3 ↦ (lam / (2 * khat)) * Real.exp (khat * X.toMatrix.trace ^ 2)) =
          expHenckyLogEnergySymm mu lam k khat :=
      funext fun X ↦ (expHenckyLogEnergySymm_def mu lam k khat X).symm
    refine (hfun ▸ ht1.add ht2).congr_fderiv (by
      ext X
      simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, add_apply, smul_apply,
        coe_innerSL_apply, smul_eq_mul, map_add, map_smul, InnerProductSpace.toDual_apply_apply]
      have htr_in : ⟪Isymm, X⟫_ℝ = X.toMatrix.trace := by rw [← innerSL_apply_apply, ← htr]
      rw [htr_in]; field_simp [hk, hkhat])
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]; rfl

/-- Variational Kirchhoff gradient link for the exponentiated Hencky model. -/
theorem gradient_expHenckyLogEnergySymm_eq_logKirchhoffAux (mu lam : ℝ) {k khat : ℝ}
    (hk : k ≠ 0) (hkhat : khat ≠ 0) (H : Matrix.SymmFrobenius (Fin 3)) :
    gradient (expHenckyLogEnergySymm mu lam k khat) H =
      Matrix.spectralLiftSymm (logKirchhoffAux (expHenckyPK2Principal mu lam k khat)) H := by
  apply SymmFrobenius.toMatrix_injective
  have hH' : ‖SymmFrobenius.ofIsSymm H.toMatrix H.isSymm_toMatrix‖ ^ 2 =
      (H.toMatrix * H.toMatrix).trace := by
    rw [← SymmFrobenius.norm_sq_eq_trace_sq]; rfl
  rw [toMatrix_gradient_expHenckyLogEnergySymm mu lam hk hkhat, toMatrix_spectralLiftSymm,
    spectralLift_expHenckyKirchhoff_eq mu lam k khat H.isSymm_toMatrix hH']
  rfl

/-- Kirchhoff stress equals the gradient of `expHenckyLogEnergySymm` evaluated at `log V`. -/
theorem kirchhoffFromPK2_expHencky_eq_gradient_logEnergySymm (mu lam : ℝ) {k khat : ℝ}
    (hk : k ≠ 0) (hkhat : khat ≠ 0) {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : 0 < F.det) :
    kirchhoffFromPK2 F (Matrix.spectralLift (expHenckyPK2Principal mu lam k khat)
        (Matrix.greenStVenant F)) =
      (gradient (expHenckyLogEnergySymm mu lam k khat) (Matrix.SymmFrobenius.ofIsSymm
        (henckyLogStrain F) (isSymm_henckyLogStrain F))).toMatrix := by
  have hH' : ‖SymmFrobenius.ofIsSymm (henckyLogStrain F) (isSymm_henckyLogStrain F)‖ ^ 2 =
      (henckyLogStrain F * henckyLogStrain F).trace := by
    rw [SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm]
  rw [kirchhoffFromPK2_spectralLift_eq_henckyLogStrain
      (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat) hF,
    spectralLift_expHenckyKirchhoff_eq mu lam k khat (isSymm_henckyLogStrain F) hH',
    toMatrix_gradient_expHenckyLogEnergySymm mu lam hk hkhat, SymmFrobenius.toMatrix_ofIsSymm]

/-! ### 2. Repaired `TSTS-M⁺⁺` / `CSP` / `BE⁺` Theorems and Sharpness Counterexamples -/

private noncomputable def expCauchyVec (mu lam k khat : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ Real.exp (-∑ m : Fin 3, z m) *
    (2 * mu * Real.exp (k * ∑ m : Fin 3, (z m) ^ 2) * z i +
      lam * Real.exp (khat * (∑ m : Fin 3, z m) ^ 2) * (∑ m : Fin 3, z m))

private lemma logCauchyAux_expHencky_eq (mu lam k khat : ℝ) :
    logCauchyAux (expHenckyPK2Principal mu lam k khat) = expCauchyVec mu lam k khat :=
  funext fun z ↦ funext fun i ↦ logCauchyAux_expHenckyPK2Principal mu lam k khat z i

private lemma hasFDerivAt_logCauchyAux_expHencky (mu lam k khat : ℝ) (z : Fin 3 → ℝ) :
    let S := ∑ m : Fin 3, z m; let N := ∑ m : Fin 3, (z m) ^ 2
    let sumL : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ m : Fin 3, projFin3 m
    let dotZ : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ m : Fin 3, z m • projFin3 m
    HasFDerivAt (logCauchyAux (expHenckyPK2Principal mu lam k khat))
      (ContinuousLinearMap.pi fun i ↦ Real.exp (-S) •
        ((2 * mu * Real.exp (k * N)) • (projFin3 i + (2 * k * z i) • dotZ - z i • sumL) +
          (lam * Real.exp (khat * S ^ 2) * (1 + 2 * khat * S ^ 2 - S)) • sumL)) z := by
  intro S N sumL dotZ; rw [logCauchyAux_expHencky_eq, hasFDerivAt_pi]; intro i
  dsimp only [expCauchyVec]
  have hS : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ∑ m : Fin 3, x m) sumL z :=
    HasFDerivAt.fun_sum fun m _ ↦ (projFin3 m).hasFDerivAt
  have hN : HasFDerivAt (fun x : Fin 3 → ℝ ↦ ∑ m : Fin 3, (x m) ^ 2) ((2 : ℝ) • dotZ) z :=
    (HasFDerivAt.fun_sum fun m _ ↦ (projFin3 m).hasFDerivAt.pow 2).congr_fderiv
      (by ext v; simp [dotZ, projFin3, Fin.sum_univ_three]; ring)
  have hB := (((hN.const_mul k).exp.const_mul (2 * mu)).mul (projFin3 i).hasFDerivAt).add
    ((((hS.pow 2).const_mul khat).exp.const_mul lam).mul hS)
  exact (hS.neg.exp.mul hB).congr_fderiv
    (by ext v; simp [sumL, dotZ, projFin3, S, N, Fin.sum_univ_three]; ring)

private lemma contDiffOn_logCauchyAux_expHencky (mu lam k khat : ℝ) :
    ContDiffOn ℝ 1 (logCauchyAux (expHenckyPK2Principal mu lam k khat)) Set.univ := by
  rw [logCauchyAux_expHencky_eq, contDiffOn_pi]; intro i; dsimp only [expCauchyVec]
  have hsum : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ ∑ m : Fin 3, z m) Set.univ :=
    ContDiffOn.sum fun m _ ↦ (projFin3 m).contDiff.contDiffOn
  have hsq : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ ∑ m : Fin 3, (z m) ^ 2) Set.univ :=
    ContDiffOn.sum fun m _ ↦ (projFin3 m).contDiff.contDiffOn.pow 2
  exact hsum.neg.exp.mul (((contDiffOn_const.mul (contDiffOn_const.mul hsq).exp).mul
    (projFin3 i).contDiff.contDiffOn).add
    ((contDiffOn_const.mul (contDiffOn_const.mul (hsum.pow 2)).exp).mul hsum))

private lemma expHencky_fderiv_quadForm (mu lam k khat : ℝ) (z v : Fin 3 → ℝ) :
    let S := ∑ m : Fin 3, z m; let N := ∑ m : Fin 3, (z m) ^ 2
    let V := ∑ m : Fin 3, v m
    let ZdotV := ∑ m : Fin 3, z m * v m; let Vsq := ∑ m : Fin 3, (v m) ^ 2
    (∑ i : Fin 3,
      fderiv ℝ (logCauchyAux (expHenckyPK2Principal mu lam k khat)) z v i * v i) =
    Real.exp (-S) * (2 * mu * Real.exp (k * N) * (Vsq + 2 * k * ZdotV ^ 2 - ZdotV * V) +
      lam * Real.exp (khat * S ^ 2) * (1 + 2 * khat * S ^ 2 - S) * V ^ 2) := by
  intro S N V ZdotV Vsq
  rw [(hasFDerivAt_logCauchyAux_expHencky mu lam k khat z).fderiv]
  simp [projFin3, S, N, V, ZdotV, Vsq, Fin.sum_univ_three]; ring

/-- **Sharp repaired `TSTS-M⁺⁺` theorem for the exponentiated Hencky model** (`L3574–3577`;
cf. Neff–Ghiba–Lankeit 2015): holds globally for `0 < μ`, `0 ≤ λ`, `3 / 8 < k`, `1 / 8 < \hat k`.
-/
theorem expHencky_isTSTSMPlusPlus {mu lam k khat : ℝ}
    (hmu : 0 < mu) (hlam : 0 ≤ lam) (hk : 3 / 8 < k) (hkhat : 1 / 8 < khat) :
    IsTSTSMPlusPlus
      (Matrix.spectralLiftSymm (logCauchyAux (expHenckyPK2Principal mu lam k khat))) := by
  have heq := isPermEquivariantOn_logCauchyAux
    (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat)
  rw [isTSTSMPlusPlus_spectralLiftSymm_iff heq (contDiffOn_logCauchyAux_expHencky mu lam k khat),
    isStronglyVectorMonotoneOn_iff]
  refine ⟨fun z _ ↦ (hasFDerivAt_logCauchyAux_expHencky mu lam k khat z).differentiableAt,
    fun z _ v hv ↦ ?_⟩
  rw [expHencky_fderiv_quadForm]
  set S := ∑ m : Fin 3, z m; set V := ∑ m : Fin 3, v m
  set ZdotV := ∑ m : Fin 3, z m * v m; set Vsq := ∑ m : Fin 3, (v m) ^ 2
  have ⟨hkne, hkhne⟩ : k ≠ 0 ∧ khat ≠ 0 := ⟨by linarith, by linarith⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hVsq_pos : 0 < Vsq :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hV_le : V ^ 2 ≤ 3 * Vsq := by
    have hsos : 3 * Vsq - V ^ 2 = (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 := by
      simp only [V, Vsq, Fin.sum_univ_three]; ring
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
  have hterm1_pos : 0 < Vsq + 2 * k * ZdotV ^ 2 - ZdotV * V := by
    rw [show Vsq + 2 * k * ZdotV ^ 2 - ZdotV * V =
      2 * k * (ZdotV - V / (4 * k)) ^ 2 + (Vsq - V ^ 2 / (8 * k)) by field_simp [hkne]; ring]
    have hdiv : V ^ 2 / (8 * k) ≤ (3 * Vsq) / (8 * k) :=
      div_le_div_of_nonneg_right hV_le (by linarith)
    have hgap : 0 < Vsq - (3 * Vsq) / (8 * k) := by
      rw [show Vsq - (3 * Vsq) / (8 * k) = ((8 * k - 3) / (8 * k)) * Vsq by field_simp [hkne]]
      exact mul_pos (div_pos (by linarith) (by linarith)) hVsq_pos
    nlinarith [sq_nonneg (ZdotV - V / (4 * k))]
  have hp2 : 0 < 1 + 2 * khat * S ^ 2 - S := by
    rw [show 1 + 2 * khat * S ^ 2 - S =
      2 * khat * (S - 1 / (4 * khat)) ^ 2 + (8 * khat - 1) / (8 * khat) by field_simp [hkhne]; ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg _))
      (div_pos (by linarith) (by linarith))
  exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (by linarith) (Real.exp_pos _)) hterm1_pos)
    (mul_nonneg (mul_nonneg (mul_nonneg hlam (Real.exp_pos _).le) hp2.le) (sq_nonneg _)))

/-- **Sharp repaired Cauchy `CSP` theorem for the exponentiated Hencky model** (`L3574–3577`). -/
theorem expHencky_satisfiesCSP {mu lam k khat : ℝ}
    (hmu : 0 < mu) (hlam : 0 ≤ lam) (hk : 3 / 8 < k) (hkhat : 1 / 8 < khat) :
    SatisfiesCSP (Matrix.spectralLift (expHenckyPK2Principal mu lam k khat)) :=
  (cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus
    (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat)
    (contDiffOn_expHenckyPK2Principal mu lam k khat)).mpr
    (expHencky_isTSTSMPlusPlus hmu hlam hk hkhat)

/-- **Sharp repaired hyperelastic `CSP` theorem for `expHenckyStrainEnergySymm`**. -/
theorem expHencky_hyperelastic_satisfiesCSP {mu lam k khat : ℝ}
    (hmu : 0 < mu) (hlam : 0 ≤ lam) (hk : 3 / 8 < k) (hkhat : 1 / 8 < khat) :
    SatisfiesCSP (hyperelasticPK2Stress (expHenckyStrainEnergySymm mu lam k khat)) := by
  have hk0 : k ≠ 0 := by linarith
  have hkhat0 : khat ≠ 0 := by linarith
  have hCSP := expHencky_satisfiesCSP hmu hlam hk hkhat
  rw [satisfiesCSP_def] at hCSP ⊢
  intro F t hF hdet hD_ne
  have hev : (fun s ↦ cauchyFromPK2 (F s) (hyperelasticPK2Stress
      (expHenckyStrainEnergySymm mu lam k khat) (greenStVenant (F s)))) =ᶠ[𝓝 t]
      fun s ↦ cauchyFromPK2 (F s)
        (spectralLift (expHenckyPK2Principal mu lam k khat) (greenStVenant (F s))) :=
    ((continuous_id.matrix_det.continuousAt.comp hF.continuousAt).eventually
      (isOpen_Ioi.mem_nhds hdet)).mono fun s hs ↦ congrArg (cauchyFromPK2 (F s))
        (hyperelasticPK2Stress_expHenckyStrainEnergySymm mu lam hk0 hkhat0 hs)
  have hderiv : deriv (fun s ↦ cauchyFromPK2 (F s) (hyperelasticPK2Stress
      (expHenckyStrainEnergySymm mu lam k khat) (greenStVenant (F s)))) t =
      deriv (fun s ↦ cauchyFromPK2 (F s)
        (spectralLift (expHenckyPK2Principal mu lam k khat) (greenStVenant (F s)))) t :=
    hev.deriv_eq
  have hpos := hCSP F t hF hdet hD_ne
  dsimp only at hpos ⊢
  rw [hyperelasticPK2Stress_expHenckyStrainEnergySymm mu lam hk0 hkhat0 hdet, hderiv]
  exact hpos

/-- Baker–Ericksen inequalities `BE⁺` for the exponentiated Hencky model. -/
theorem expHencky_satisfiesBakerEricksen {mu lam k khat : ℝ}
    (hmu : 0 < mu) (hlam : 0 ≤ lam) (hk : 3 / 8 < k) (hkhat : 1 / 8 < khat) :
    SatisfiesBakerEricksen (fun l ↦
      logCauchyAux (expHenckyPK2Principal mu lam k khat) (fun m ↦ Real.log (l m))) :=
  (expHencky_isTSTSMPlusPlus hmu hlam hk hkhat).satisfiesBakerEricksen
    (isPermEquivariantOn_logCauchyAux (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat))

private lemma expHencky_not_tstsm_and_not_csp {mu lam k khat : ℝ}
    (hk0 : k ≠ 0) (hkhat0 : khat ≠ 0) (z v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hneg : Real.exp (-∑ m : Fin 3, z m) *
      (2 * mu * Real.exp (k * ∑ m : Fin 3, (z m) ^ 2) *
          ((∑ m : Fin 3, (v m) ^ 2) + 2 * k * (∑ m : Fin 3, z m * v m) ^ 2 -
            (∑ m : Fin 3, z m * v m) * (∑ m : Fin 3, v m)) +
        lam * Real.exp (khat * (∑ m : Fin 3, z m) ^ 2) *
          (1 + 2 * khat * (∑ m : Fin 3, z m) ^ 2 - ∑ m : Fin 3, z m) *
          (∑ m : Fin 3, v m) ^ 2) ≤ 0) :
    ¬ IsTSTSMPlusPlus (spectralLiftSymm (logCauchyAux (expHenckyPK2Principal mu lam k khat))) ∧
      ¬ SatisfiesCSP (spectralLift (expHenckyPK2Principal mu lam k khat)) ∧
      ¬ SatisfiesCSP (hyperelasticPK2Stress (expHenckyStrainEnergySymm mu lam k khat)) := by
  have heq := isPermEquivariantOn_logCauchyAux
    (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat)
  have hnt : ¬ IsTSTSMPlusPlus
      (spectralLiftSymm (logCauchyAux (expHenckyPK2Principal mu lam k khat))) := by
    rw [isTSTSMPlusPlus_spectralLiftSymm_iff heq (contDiffOn_logCauchyAux_expHencky mu lam k khat),
      isStronglyVectorMonotoneOn_iff]
    rintro ⟨_, hpos⟩
    have hlt := hpos z (fun _ ↦ Set.mem_univ _) v hv
    rw [expHencky_fderiv_quadForm] at hlt
    linarith
  have hnc : ¬ SatisfiesCSP (spectralLift (expHenckyPK2Principal mu lam k khat)) :=
    mt (cauchyElastic_satisfiesCSP_spectralLift_iff_isTSTSMPlusPlus
      (isPermEquivariantOn_expHenckyPK2Principal mu lam k khat)
      (contDiffOn_expHenckyPK2Principal mu lam k khat)).mp hnt
  have hnh : ¬ SatisfiesCSP (hyperelasticPK2Stress (expHenckyStrainEnergySymm mu lam k khat)) := by
    intro hCSP; apply hnc
    rw [satisfiesCSP_def] at hCSP ⊢
    intro F t hF hdet hD_ne
    have hev : (fun s ↦ cauchyFromPK2 (F s) (hyperelasticPK2Stress
        (expHenckyStrainEnergySymm mu lam k khat) (greenStVenant (F s)))) =ᶠ[𝓝 t]
        fun s ↦ cauchyFromPK2 (F s)
          (spectralLift (expHenckyPK2Principal mu lam k khat) (greenStVenant (F s))) :=
      ((continuous_id.matrix_det.continuousAt.comp hF.continuousAt).eventually
        (isOpen_Ioi.mem_nhds hdet)).mono fun s hs ↦ congrArg (cauchyFromPK2 (F s))
          (hyperelasticPK2Stress_expHenckyStrainEnergySymm mu lam hk0 hkhat0 hs)
    have hderiv : deriv (fun s ↦ cauchyFromPK2 (F s) (hyperelasticPK2Stress
        (expHenckyStrainEnergySymm mu lam k khat) (greenStVenant (F s)))) t =
        deriv (fun s ↦ cauchyFromPK2 (F s)
          (spectralLift (expHenckyPK2Principal mu lam k khat) (greenStVenant (F s)))) t :=
      hev.deriv_eq
    have hpos := hCSP F t hF hdet hD_ne
    dsimp only at hpos ⊢
    rw [hyperelasticPK2Stress_expHenckyStrainEnergySymm mu lam hk0 hkhat0 hdet] at hpos
    rw [hderiv] at hpos
    exact hpos
  exact ⟨hnt, hnc, hnh⟩

/-- **Errata Counterexample 1 (`λ < 0` with `0 < μ`, `0 < 2 μ + 3 λ`, `3/8 < k`, `1/8 < \hat k`,
`L3575`)**. -/
theorem expHencky_counterexample_negative_lambda :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 * (1 : ℝ) + 3 * (-1 / 2 : ℝ) ∧ (3 / 8 : ℝ) < 1 ∧ (1 / 8 : ℝ) < 1 ∧
    ¬ IsTSTSMPlusPlus (spectralLiftSymm (logCauchyAux (expHenckyPK2Principal 1 (-1 / 2) 1 1))) ∧
    ¬ SatisfiesCSP (Matrix.spectralLift (expHenckyPK2Principal 1 (-1 / 2) 1 1)) ∧
    ¬ SatisfiesCSP (hyperelasticPK2Stress (expHenckyStrainEnergySymm 1 (-1 / 2) 1 1)) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    expHencky_not_tstsm_and_not_csp (k := 1) (khat := 1) one_ne_zero one_ne_zero
      (fun _ ↦ 1) (fun _ ↦ 1) (fun h0 ↦ by simpa using congrFun h0 0) (by
        have hexp_lt : Real.exp 3 < Real.exp 9 := Real.exp_lt_exp.mpr (by norm_num)
        simp only [Fin.sum_univ_three]
        norm_num; nlinarith [Real.exp_pos 3, Real.exp_pos (-3 : ℝ)])⟩

/-- **Errata Counterexample 2 (`0 < k ≤ 3 / 8` with `0 < μ`, `0 ≤ λ`, `0 < 2 μ + 3 λ`,
`1/8 < \hat k`, `L3575`)**. -/
theorem expHencky_counterexample_small_k :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 2 * (1 : ℝ) + 3 * (0 : ℝ) ∧
    (0 : ℝ) < (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) < 1 ∧
    ¬ IsTSTSMPlusPlus (spectralLiftSymm (logCauchyAux (expHenckyPK2Principal 1 0 (1 / 8) 1))) ∧
    ¬ SatisfiesCSP (Matrix.spectralLift (expHenckyPK2Principal 1 0 (1 / 8) 1)) ∧
    ¬ SatisfiesCSP (hyperelasticPK2Stress (expHenckyStrainEnergySymm 1 0 (1 / 8) 1)) :=
  ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    expHencky_not_tstsm_and_not_csp (k := 1 / 8) (khat := 1) (by norm_num) one_ne_zero
      (fun _ ↦ 2) (fun _ ↦ 1) (fun h0 ↦ by simpa using congrFun h0 0) (by
        simp only [Fin.sum_univ_three]
        norm_num; nlinarith [Real.exp_pos (-6 : ℝ), Real.exp_pos (3 / 2 : ℝ)])⟩

/-- **Errata Counterexample 3 (`0 < \hat k ≤ 1 / 8` with `0 < μ`, `0 ≤ λ`, `0 < 2 μ + 3 λ`,
`3/8 < k`, `L3575`)**. -/
theorem expHencky_counterexample_small_khat :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 100 ∧ (0 : ℝ) < 2 * (1 : ℝ) + 3 * (100 : ℝ) ∧
    (3 / 8 : ℝ) < (1 / 2 : ℝ) ∧ (0 : ℝ) < (1 / 16 : ℝ) ∧
    ¬ IsTSTSMPlusPlus
      (spectralLiftSymm (logCauchyAux (expHenckyPK2Principal 1 100 (1 / 2) (1 / 16)))) ∧
    ¬ SatisfiesCSP (Matrix.spectralLift (expHenckyPK2Principal 1 100 (1 / 2) (1 / 16))) ∧
    ¬ SatisfiesCSP (hyperelasticPK2Stress (expHenckyStrainEnergySymm 1 100 (1 / 2) (1 / 16))) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    expHencky_not_tstsm_and_not_csp (k := 1 / 2) (khat := 1 / 16) (by norm_num) (by norm_num)
      (fun _ ↦ 4 / 3) ![0, 1, 1] (fun h0 ↦ by have := congrFun h0 1; norm_num at this) (by
        have hexp_1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_3 : Real.exp (8 / 3 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
        have hexp_neg : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        have hexp_e3 : Real.exp (3 : ℝ) < 27 := by
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          have h1 : Real.exp 1 < 3 := by
            have hb := Real.exp_bound (x := 1) (n := 4) (by norm_num) (by norm_num)
            simp [Finset.sum_range_succ, Nat.factorial] at hb
            linarith [(abs_sub_le_iff.mp hb).1]
          have h3 : (Real.exp 1) ^ 3 < 3 ^ 3 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          linarith
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        have hpos_m4 : 0 < Real.exp (-4 : ℝ) := Real.exp_pos _
        nlinarith [Real.exp_pos (8 / 3 : ℝ), Real.exp_pos 1])⟩

end ExponentiatedHencky

end Papers.arxiv_2409_01811
