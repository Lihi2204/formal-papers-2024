module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmela Scalone, Lukas Einkemmer, Jonas
   Kusch, Ryan G. McClarren, "A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization
   Algorithm for Fission Criticality Problems", arXiv:2409.14938,
   https://arxiv.org/abs/2409.14938, DOI: https://doi.org/10.1007/s10915-025-02907-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple
public import PaperLib.NumericalAnalysis.LinearAlgebra.MultitermSylvester

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multigroup Neutron Diffusion Criticality, Finite-Volume Stencils, and Power Iteration

Formalization of the continuous multigroup neutron diffusion criticality model, material
homogenization, 1D spherical finite-volume discretization, full-rank Kronecker/M-matrix linear
solvability, and Perron–Frobenius normalized inverse-power convergence from Scalone,
Einkemmer, Kusch, and McClarren (2025), *A Multi-fidelity Adaptive Dynamical Low-Rank Based
Optimization Algorithm for Fission Criticality Problems* (`arXiv:2409.14938`,
`template.tex`).

## Main declarations

- **Continuous PDE & criticality (`§1`)**: `multigroupDivFlux`,
  `continuousLossOp`, `continuousFissionOp`, `IsMultigroupDiffusionSol`, `IsCritical`,
  `IsSupercritical`, `IsSubcritical`, `criticality_trichotomy`,
  `exists_isMultigroupDiffusionSol_witness`.
- **Material expansion & Erratum 1 (`\eqref{eq:expansionD}`, `\eqref{eq:approxD}`)**:
  `materialCoeffExpansion`, `interfaceHarmonicCoeff`, `paperBilinearInterfaceCoeff`,
  `IsPureCellIndicator`, `erratum1_mixed_cell_counterexample`,
  `erratum1_nonunit_density_counterexample`,
  `interfaceHarmonicCoeff_materialCoeffExpansion_eq_paperBilinear`.
- **1D FV discretization & Erratum 2 (`§1`)**: `sphereShellVolume`, `sphereSurfaceArea`,
  `fvDiffusionMatrixRaw`, `fvDiffusionMatrix`, `fvInterfaceHarmonicDS`, `fvMaterialPairMatrix`,
  `erratum2_raw_diffusion_counterexample`, `isStieltjes_neg_diagonal_mul_fvDiffusionMatrix`,
  `isNonsingularMMatrix_neg_fvDiffusionMatrix`, `isMonotone_neg_fvDiffusionMatrix`,
  `fvDiffusionMatrix_eq_sum_fvMaterialPairMatrix`.
- **Multigroup matrix system, Erratum 3a & power convergence (`\eqref{eq_powerit}`)**:
  `fissionProdMatPaper`, `fissionProdMat`, `erratum3a_fissionProdMat_counterexample`,
  `multigroupLossOp`, `multigroupFissionOp`, `fullRankKronecker`, `fullRankStepEq`,
  `existsUnique_fullRankStep_of_posSemidef`, `existsUnique_fullRankStep_of_frobenius_pos`,
  `normInvPowerVec`, `normInvPowerIter`, `tendsto_invPower_of_isPrimitive`,
  `exists_fissile_twoByTwo_witness`.

## Source correspondence

Corresponds to `template.tex`, Section 1 (`Framework`):
`\label{problem}` (ll. 272–275), `\label{eq:expansionD}` & `\label{eq:approxD}` (ll. 282–293),
spherical FV stencils (ll. 295–313), and `\label{eq_powerit}` + power method Steps 1–5
(ll. 326–354).

## Formalization Notes

1. **Eq. `\eqref{eq:approxD}` (ll. 288–293)**: bilinear-cubic sum disagrees with `harmonicMean` on
   general unit-sum densities (`erratum1_mixed_cell_counterexample`,
   `erratum1_nonunit_density_counterexample`), holding only under `IsPureCellIndicator`.
2. **FV subdiagonal sign (ll. 300, 311)**: `\pm` puts `-` on `D_{j, j-1}`, breaking Z- and
   M-matrix structure and interior constant kernel (`erratum2_raw_diffusion_counterexample`).
3. **Fission matrix transposition (l. 326, Erratum 3a)**: `\widetilde{\Sigma}_f` is transposed
   (`erratum3a_fissionProdMat_counterexample`, repaired `fissionProdMat`).
-/

@[expose] public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2409_14938

/-! ### 1. Continuous multigroup diffusion PDE and criticality regimes -/

section ContinuousPDE
variable {G d : ℕ}

section DivFlux
variable (D φ : Fin G → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Divergence-gradient flux term `\nabla \cdot (D_g \nabla \phi_g)(r)`. -/
noncomputable def multigroupDivFlux (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r
      (EuclideanSpace.single i 1)
theorem multigroupDivFlux_def (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    multigroupDivFlux D φ g r = ∑ i : Fin d,
      fderiv ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r
        (EuclideanSpace.single i 1) := rfl
@[simp, grind =] theorem multigroupDivFlux_apply (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    multigroupDivFlux D φ g r = ∑ i : Fin d,
      fderiv ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r
        (EuclideanSpace.single i 1) := rfl

/-- Scalar homogeneity of `multigroupDivFlux` in `φ`. -/
theorem multigroupDivFlux_smul (c : ℝ) (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    multigroupDivFlux D (fun g' x ↦ c * φ g' x) g r = c * multigroupDivFlux D φ g r := by
  simp only [multigroupDivFlux_apply]
  have hinner (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fun y ↦ c * φ g y) x =
      c • fderiv ℝ (φ g) x := by
    rw [show (fun y ↦ c * φ g y) = c • φ g from rfl, fderiv_const_smul_field, Pi.smul_apply]
  have houter (i : Fin d) : fderiv ℝ (fun x ↦ D g x * (c • fderiv ℝ (φ g) x)
      (EuclideanSpace.single i 1)) r =
      c • fderiv ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r := by
    rw [show (fun x ↦ D g x * (c • fderiv ℝ (φ g) x) (EuclideanSpace.single i 1)) =
        c • (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) by
      ext x; simp [smul_apply, smul_eq_mul]; ring, fderiv_const_smul_field, Pi.smul_apply]
  simp_rw [hinner, houter, smul_apply, smul_eq_mul, Finset.mul_sum]
end DivFlux

/-- Additivity of `multigroupDivFlux` on an open domain `Ω`. -/
theorem multigroupDivFlux_add {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (D φ₁ φ₂ : Fin G → EuclideanSpace ℝ (Fin d) → ℝ) {g : Fin G} {r : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ Ω) (hφ₁ : ∀ x ∈ Ω, DifferentiableAt ℝ (φ₁ g) x)
    (hφ₂ : ∀ x ∈ Ω, DifferentiableAt ℝ (φ₂ g) x)
    (hJ₁ : ∀ i : Fin d,
      DifferentiableAt ℝ (fun x ↦ D g x * fderiv ℝ (φ₁ g) x (EuclideanSpace.single i 1)) r)
    (hJ₂ : ∀ i : Fin d,
      DifferentiableAt ℝ (fun x ↦ D g x * fderiv ℝ (φ₂ g) x (EuclideanSpace.single i 1)) r) :
    multigroupDivFlux D (fun g' x ↦ φ₁ g' x + φ₂ g' x) g r =
      multigroupDivFlux D φ₁ g r + multigroupDivFlux D φ₂ g r := by
  simp only [multigroupDivFlux_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun x ↦ D g x * fderiv ℝ (fun y ↦ φ₁ g y + φ₂ g y) x (EuclideanSpace.single i 1))
      =ᶠ[𝓝 r] (fun x ↦ D g x * fderiv ℝ (φ₁ g) x (EuclideanSpace.single i 1) +
        D g x * fderiv ℝ (φ₂ g) x (EuclideanSpace.single i 1)) := by
    filter_upwards [hΩ.mem_nhds hr] with x hx
    rw [show (fun y ↦ φ₁ g y + φ₂ g y) = φ₁ g + φ₂ g from rfl,
      fderiv_add (hφ₁ x hx) (hφ₂ x hx), add_apply, mul_add]
  have hfn : (fun x ↦ D g x * fderiv ℝ (φ₁ g) x (EuclideanSpace.single i 1) +
        D g x * fderiv ℝ (φ₂ g) x (EuclideanSpace.single i 1)) =
      (fun x ↦ D g x * fderiv ℝ (φ₁ g) x (EuclideanSpace.single i 1)) +
        (fun x ↦ D g x * fderiv ℝ (φ₂ g) x (EuclideanSpace.single i 1)) := rfl
  rw [hev.fderiv_eq, hfn, fderiv_add (hJ₁ i) (hJ₂ i), add_apply]

section LossFissionOps
variable (D sigmaT sigmaF : Fin G → EuclideanSpace ℝ (Fin d) → ℝ)
variable (sigmaS : Fin G → Fin G → EuclideanSpace ℝ (Fin d) → ℝ)
variable (χ : Fin G → ℝ) (ν : ℝ) (φ : Fin G → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Continuous multigroup loss-minus-scattering operator. -/
noncomputable def continuousLossOp (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -multigroupDivFlux D φ g r + sigmaT g r * φ g r - ∑ g' : Fin G, sigmaS g' g r * φ g' r
theorem continuousLossOp_def (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    continuousLossOp D sigmaT sigmaS φ g r = -multigroupDivFlux D φ g r + sigmaT g r * φ g r -
      ∑ g' : Fin G, sigmaS g' g r * φ g' r := rfl
@[simp, grind =] theorem continuousLossOp_apply (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    continuousLossOp D sigmaT sigmaS φ g r = -multigroupDivFlux D φ g r + sigmaT g r * φ g r -
      ∑ g' : Fin G, sigmaS g' g r * φ g' r := rfl

/-- Scalar homogeneity of `continuousLossOp` in `φ`. -/
theorem continuousLossOp_smul (c : ℝ) (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    continuousLossOp D sigmaT sigmaS (fun g' x ↦ c * φ g' x) g r =
      c * continuousLossOp D sigmaT sigmaS φ g r := by
  simp only [continuousLossOp_apply, multigroupDivFlux_smul]
  rw [show ∑ g', sigmaS g' g r * (c * φ g' r) = c * ∑ g', sigmaS g' g r * φ g' r by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Continuous multigroup fission operator `\chi_g \sum_{g'} \nu \Sigma_{f,g'}(r) \phi_{g'}(r)`. -/
def continuousFissionOp (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  χ g * ∑ g' : Fin G, ν * sigmaF g' r * φ g' r
theorem continuousFissionOp_def (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    continuousFissionOp sigmaF χ ν φ g r = χ g * ∑ g' : Fin G, ν * sigmaF g' r * φ g' r := rfl
@[simp, grind =] theorem continuousFissionOp_apply (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    continuousFissionOp sigmaF χ ν φ g r = χ g * ∑ g' : Fin G, ν * sigmaF g' r * φ g' r := rfl

/-- Scalar homogeneity of `continuousFissionOp` in `φ`. -/
theorem continuousFissionOp_smul (c : ℝ) (g : Fin G) (r : EuclideanSpace ℝ (Fin d)) :
    continuousFissionOp sigmaF χ ν (fun g' x ↦ c * φ g' x) g r =
      c * continuousFissionOp sigmaF χ ν φ g r := by
  simp only [continuousFissionOp_apply]
  rw [show ∑ g', ν * sigmaF g' r * (c * φ g' r) = c * ∑ g', ν * sigmaF g' r * φ g' r by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
end LossFissionOps

section SolPred
variable (Ω : Set (EuclideanSpace ℝ (Fin d)))
variable (D sigmaT sigmaF : Fin G → EuclideanSpace ℝ (Fin d) → ℝ)
variable (sigmaS : Fin G → Fin G → EuclideanSpace ℝ (Fin d) → ℝ)
variable (χ : Fin G → ℝ) (ν kEff : ℝ) (φ : Fin G → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Classical solution predicate on `Ω` for the continuous multigroup diffusion criticality PDE. -/
def IsMultigroupDiffusionSol : Prop :=
  0 < kEff ∧ (∀ g, ∀ r ∈ Ω, DifferentiableAt ℝ (φ g) r) ∧
  (∀ g, ∀ i : Fin d, ∀ r ∈ Ω,
    DifferentiableAt ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r) ∧
  (∀ g, ∀ r ∈ Ω, -multigroupDivFlux D φ g r + sigmaT g r * φ g r =
    (χ g / kEff) * ∑ g', ν * sigmaF g' r * φ g' r + ∑ g', sigmaS g' g r * φ g' r)
theorem isMultigroupDiffusionSol_def :
    IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ ↔
      0 < kEff ∧ (∀ g, ∀ r ∈ Ω, DifferentiableAt ℝ (φ g) r) ∧
      (∀ g, ∀ i : Fin d, ∀ r ∈ Ω,
        DifferentiableAt ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r) ∧
      (∀ g, ∀ r ∈ Ω, -multigroupDivFlux D φ g r + sigmaT g r * φ g r =
        (χ g / kEff) * ∑ g', ν * sigmaF g' r * φ g' r + ∑ g', sigmaS g' g r * φ g' r) := Iff.rfl
end SolPred

section SolProps
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {D sigmaT sigmaF : Fin G → EuclideanSpace ℝ (Fin d) → ℝ}
variable {sigmaS : Fin G → Fin G → EuclideanSpace ℝ (Fin d) → ℝ}
variable {χ : Fin G → ℝ} {ν kEff : ℝ} {φ : Fin G → EuclideanSpace ℝ (Fin d) → ℝ}
@[simp, grind =] theorem isMultigroupDiffusionSol_iff :
    IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ ↔
      0 < kEff ∧ (∀ g, ∀ r ∈ Ω, DifferentiableAt ℝ (φ g) r) ∧
      (∀ g, ∀ i : Fin d, ∀ r ∈ Ω,
        DifferentiableAt ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r) ∧
      (∀ g, ∀ r ∈ Ω, -multigroupDivFlux D φ g r + sigmaT g r * φ g r =
        (χ g / kEff) * ∑ g', ν * sigmaF g' r * φ g' r + ∑ g', sigmaS g' g r * φ g' r) := Iff.rfl

/-- Operator-eigenvalue reformulation of `IsMultigroupDiffusionSol`. -/
theorem isMultigroupDiffusionSol_iff_loss_eq_inv_mul_fission :
    IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ ↔
      0 < kEff ∧ (∀ g, ∀ r ∈ Ω, DifferentiableAt ℝ (φ g) r) ∧
      (∀ g, ∀ i : Fin d, ∀ r ∈ Ω,
        DifferentiableAt ℝ (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) r) ∧
      (∀ g, ∀ r ∈ Ω, continuousLossOp D sigmaT sigmaS φ g r =
        (1 / kEff) * continuousFissionOp sigmaF χ ν φ g r) := by
  simp only [isMultigroupDiffusionSol_iff, continuousLossOp_apply, continuousFissionOp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun g r ↦ forall_congr' fun _ ↦ ?_
  constructor <;> intro h <;> linarith [show (χ g / kEff) * ∑ g', ν * sigmaF g' r * φ g' r =
    (1 / kEff) * (χ g * ∑ g', ν * sigmaF g' r * φ g' r) by ring]

/-- Scalar multiples of a continuous multigroup diffusion solution remain solutions. -/
theorem IsMultigroupDiffusionSol.smul
    (hsol : IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ) (c : ℝ) :
    IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff (fun g x ↦ c * φ g x) := by
  rw [isMultigroupDiffusionSol_iff_loss_eq_inv_mul_fission] at hsol ⊢
  rcases hsol with ⟨hk, hφ, hJ, heq⟩
  refine ⟨hk, fun g r hr ↦ (hφ g r hr).const_mul c, fun g i r hr ↦ ?_, fun g r hr ↦ ?_⟩
  · have hfun : (fun x ↦ D g x * fderiv ℝ (fun y ↦ c * φ g y) x (EuclideanSpace.single i 1)) =
        (fun x ↦ c * (D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1))) := by
      ext x
      rw [show fderiv ℝ (fun y ↦ c * φ g y) x = c • fderiv ℝ (φ g) x by
        rw [show (fun y ↦ c * φ g y) = c • φ g from rfl, fderiv_const_smul_field, Pi.smul_apply]]
      simp [smul_apply, smul_eq_mul]; ring
    rw [hfun]; exact (hJ g i r hr).const_mul c
  · rw [continuousLossOp_smul, continuousFissionOp_smul, heq g r hr]; ring

/-- Scaling `ν` and `kEff` by `s > 0` leaves `IsMultigroupDiffusionSol` invariant. -/
theorem isMultigroupDiffusionSol_scale_nu {s : ℝ} (hs : 0 < s) :
    IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ (s * ν) (s * kEff) φ ↔
      IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ := by
  simp only [isMultigroupDiffusionSol_iff_loss_eq_inv_mul_fission, mul_pos_iff_of_pos_left hs]
  refine and_congr_right fun hk ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun g r ↦ forall_congr' fun _ ↦ ?_
  have hfac : (1 / (s * kEff)) * continuousFissionOp sigmaF χ (s * ν) φ g r =
      (1 / kEff) * continuousFissionOp sigmaF χ ν φ g r := by
    simp only [continuousFissionOp_apply]
    rw [show ∑ g', (s * ν) * sigmaF g' r * φ g' r = s * ∑ g', ν * sigmaF g' r * φ g' r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    field_simp [hs.ne', hk.ne']
  rw [hfac]

/-- Critical-normalization equivalence: `φ` solves with `kEff` iff `0 < kEff` and solves
critical (`1`) with yield `ν / kEff`. -/
theorem isMultigroupDiffusionSol_critical_rescale :
    IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ ↔
      0 < kEff ∧ IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ (ν / kEff) 1 φ := by
  constructor
  · intro hsol
    exact ⟨hsol.1, (isMultigroupDiffusionSol_scale_nu hsol.1).mp
      (by simpa [mul_div_cancel₀ _ hsol.1.ne', mul_one] using hsol)⟩
  · rintro ⟨hk, hcrit⟩
    simpa [mul_div_cancel₀ _ hk.ne', mul_one] using (isMultigroupDiffusionSol_scale_nu hk).mpr hcrit
end SolProps

/-- Criticality predicate (`kEff = 1`). -/
def IsCritical (kEff : ℝ) : Prop := kEff = 1
theorem isCritical_def (kEff : ℝ) : IsCritical kEff ↔ kEff = 1 := Iff.rfl
@[simp, grind =] theorem isCritical_iff {kEff : ℝ} : IsCritical kEff ↔ kEff = 1 := Iff.rfl

/-- Supercriticality predicate (`1 < kEff`). -/
def IsSupercritical (kEff : ℝ) : Prop := 1 < kEff
theorem isSupercritical_def (kEff : ℝ) : IsSupercritical kEff ↔ 1 < kEff := Iff.rfl
@[simp, grind =] theorem isSupercritical_iff {kEff : ℝ} : IsSupercritical kEff ↔ 1 < kEff := Iff.rfl

/-- Subcriticality predicate (`kEff < 1`). -/
def IsSubcritical (kEff : ℝ) : Prop := kEff < 1
theorem isSubcritical_def (kEff : ℝ) : IsSubcritical kEff ↔ kEff < 1 := Iff.rfl
@[simp, grind =] theorem isSubcritical_iff {kEff : ℝ} : IsSubcritical kEff ↔ kEff < 1 := Iff.rfl

/-- Trichotomy of subcritical, critical, and supercritical regimes. -/
theorem criticality_trichotomy (kEff : ℝ) :
    (IsSubcritical kEff ∧ ¬ IsCritical kEff ∧ ¬ IsSupercritical kEff) ∨
      (IsCritical kEff ∧ ¬ IsSubcritical kEff ∧ ¬ IsSupercritical kEff) ∨
      (IsSupercritical kEff ∧ ¬ IsSubcritical kEff ∧ ¬ IsCritical kEff) := by
  rcases lt_trichotomy kEff 1 with h | rfl | h
  · exact Or.inl ⟨h, h.ne, h.not_gt⟩
  · exact Or.inr (Or.inl ⟨rfl, lt_irrefl 1, lt_irrefl 1⟩)
  · exact Or.inr (Or.inr ⟨h, h.not_gt, h.ne'⟩)

section CriticalityRegimes
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {D sigmaT sigmaF : Fin G → EuclideanSpace ℝ (Fin d) → ℝ}
variable {sigmaS : Fin G → Fin G → EuclideanSpace ℝ (Fin d) → ℝ}
variable {χ : Fin G → ℝ} {ν kEff : ℝ} {φ : Fin G → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Local loss equals fission iff critical (`kEff = 1`) when local fission is positive. -/
theorem isCritical_iff_loss_eq_fission
    (hsol : IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ)
    {g : Fin G} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ Ω)
    (hF : 0 < continuousFissionOp sigmaF χ ν φ g r) :
    IsCritical kEff ↔
      continuousLossOp D sigmaT sigmaS φ g r = continuousFissionOp sigmaF χ ν φ g r := by
  rcases (isMultigroupDiffusionSol_iff_loss_eq_inv_mul_fission.mp hsol) with ⟨_, _, _, heq⟩
  rw [isCritical_iff, heq g r hr, one_div]
  exact ⟨fun hk ↦ by subst hk; simp, fun hb ↦ inv_eq_one.mp
    (mul_right_cancel₀ hF.ne' (by simpa [one_mul] using hb))⟩

/-- Local loss is strictly less than fission iff supercritical (`1 < kEff`). -/
theorem isSupercritical_iff_loss_lt_fission
    (hsol : IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ)
    {g : Fin G} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ Ω)
    (hF : 0 < continuousFissionOp sigmaF χ ν φ g r) :
    IsSupercritical kEff ↔
      continuousLossOp D sigmaT sigmaS φ g r < continuousFissionOp sigmaF χ ν φ g r := by
  rcases (isMultigroupDiffusionSol_iff_loss_eq_inv_mul_fission.mp hsol) with ⟨hk, _, _, heq⟩
  rw [isSupercritical_iff, heq g r hr, one_div]
  refine ⟨fun h ↦ by simpa using mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ h) hF, fun h ↦ ?_⟩
  exact (inv_lt_one_iff₀.mp (lt_of_mul_lt_mul_right (by simpa using h) hF.le)).resolve_left
    (not_le.mpr hk)

/-- Local fission is strictly less than loss iff subcritical (`kEff < 1`). -/
theorem isSubcritical_iff_fission_lt_loss
    (hsol : IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ)
    {g : Fin G} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ Ω)
    (hF : 0 < continuousFissionOp sigmaF χ ν φ g r) :
    IsSubcritical kEff ↔
      continuousFissionOp sigmaF χ ν φ g r < continuousLossOp D sigmaT sigmaS φ g r := by
  rcases (isMultigroupDiffusionSol_iff_loss_eq_inv_mul_fission.mp hsol) with ⟨hk, _, _, heq⟩
  rw [isSubcritical_iff, heq g r hr, one_div]
  refine ⟨fun h ↦ by simpa using mul_lt_mul_of_pos_right ((one_lt_inv₀ hk).mpr h) hF, fun h ↦ ?_⟩
  exact (one_lt_inv₀ hk).mp (lt_of_mul_lt_mul_right (by simpa using h) hF.le)
end CriticalityRegimes

/-- Non-vacuity witness for `IsMultigroupDiffusionSol` (`kEff = 2`, supercritical). -/
theorem exists_isMultigroupDiffusionSol_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (D sigmaT sigmaF : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (sigmaS : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (χ : Fin 1 → ℝ) (ν kEff : ℝ) (φ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ),
      Ω.Nonempty ∧ IsMultigroupDiffusionSol Ω D sigmaT sigmaF sigmaS χ ν kEff φ ∧
        IsSupercritical kEff := by
  let D : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let φ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  refine ⟨Set.univ, D, D, D, fun _ _ _ ↦ 0, fun _ ↦ 1, 2, 2, φ, Set.univ_nonempty, ?_, by norm_num⟩
  rw [isMultigroupDiffusionSol_iff]
  refine ⟨by norm_num, fun _ _ _ ↦ differentiableAt_const 1, fun g i r _ ↦ ?_, fun g r _ ↦ ?_⟩
  · rw [show (fun x ↦ D g x * fderiv ℝ (φ g) x (EuclideanSpace.single i 1)) = fun _ ↦ 0 by
      ext x; simp [φ]]
    exact differentiableAt_const 0
  · rw [show multigroupDivFlux D φ g r = 0 by simp [multigroupDivFlux_apply, φ]]
    norm_num [D, φ]
end ContinuousPDE

/-! ### 2. Material expansion, harmonic interface approximation, and Erratum 1 -/

section MaterialExpansion
variable {Nx Nm : ℕ}

section MatDefs
variable (ρ : Fin Nx → Fin Nm → ℝ) (coeff : Fin Nm → ℝ) (Dcell : Fin Nx → ℝ)

/-- Spatial material-mixture expansion `\sum_\ell \rho_j^{(\ell)} c^{(\ell)}`. -/
def materialCoeffExpansion (j : Fin Nx) : ℝ := ∑ ℓ : Fin Nm, ρ j ℓ * coeff ℓ
theorem materialCoeffExpansion_def (j : Fin Nx) :
    materialCoeffExpansion ρ coeff j = ∑ ℓ : Fin Nm, ρ j ℓ * coeff ℓ := rfl
@[simp, grind =] theorem materialCoeffExpansion_apply (j : Fin Nx) :
    materialCoeffExpansion ρ coeff j = ∑ ℓ : Fin Nm, ρ j ℓ * coeff ℓ := rfl

/-- Harmonic-mean interface diffusion coefficient between cells `j` and `k`. -/
noncomputable def interfaceHarmonicCoeff (j k : Fin Nx) : ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.harmonicMean (Dcell j) (Dcell k)
theorem interfaceHarmonicCoeff_def (j k : Fin Nx) : interfaceHarmonicCoeff Dcell j k =
    NumericalAnalysis.DiscontinuousGalerkin.harmonicMean (Dcell j) (Dcell k) := rfl
@[simp, grind =] theorem interfaceHarmonicCoeff_apply (j k : Fin Nx) :
    interfaceHarmonicCoeff Dcell j k =
      NumericalAnalysis.DiscontinuousGalerkin.harmonicMean (Dcell j) (Dcell k) := rfl

/-- Symmetry of `interfaceHarmonicCoeff`. -/
theorem interfaceHarmonicCoeff_comm (j k : Fin Nx) :
    interfaceHarmonicCoeff Dcell j k = interfaceHarmonicCoeff Dcell k j :=
  NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_comm (Dcell j) (Dcell k)

/-- Source Eq. `\eqref{eq:approxD}` interface expansion. -/
noncomputable def paperBilinearInterfaceCoeff (j k : Fin Nx) : ℝ := ∑ ℓ : Fin Nm, ∑ m : Fin Nm,
  ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * (coeff ℓ * coeff m / (coeff ℓ + coeff m))
theorem paperBilinearInterfaceCoeff_def (j k : Fin Nx) : paperBilinearInterfaceCoeff ρ coeff j k =
    ∑ ℓ : Fin Nm, ∑ m : Fin Nm, ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) *
      (coeff ℓ * coeff m / (coeff ℓ + coeff m)) := rfl
@[simp, grind =] theorem paperBilinearInterfaceCoeff_apply (j k : Fin Nx) :
    paperBilinearInterfaceCoeff ρ coeff j k = ∑ ℓ : Fin Nm, ∑ m : Fin Nm,
      ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * (coeff ℓ * coeff m / (coeff ℓ + coeff m)) := rfl

/-- Pure cell indicator predicate: each cell contains a single material with density `1`. -/
def IsPureCellIndicator : Prop := ∀ j, ∃ ℓ, ρ j ℓ = 1 ∧ ∀ ℓ', ℓ' ≠ ℓ → ρ j ℓ' = 0
theorem isPureCellIndicator_def :
    IsPureCellIndicator ρ ↔ ∀ j, ∃ ℓ, ρ j ℓ = 1 ∧ ∀ ℓ', ℓ' ≠ ℓ → ρ j ℓ' = 0 := Iff.rfl
end MatDefs
@[simp, grind =] theorem isPureCellIndicator_iff {ρ : Fin Nx → Fin Nm → ℝ} :
    IsPureCellIndicator ρ ↔ ∀ j, ∃ ℓ, ρ j ℓ = 1 ∧ ∀ ℓ', ℓ' ≠ ℓ → ρ j ℓ' = 0 := Iff.rfl

/-- Idempotence of `interfaceHarmonicCoeff` on nonzero diagonal entries. -/
theorem interfaceHarmonicCoeff_self {Dcell : Fin Nx → ℝ} {j : Fin Nx} (hDj : Dcell j ≠ 0) :
    interfaceHarmonicCoeff Dcell j j = Dcell j :=
  NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_self hDj

/-- Positivity of `interfaceHarmonicCoeff` on positive adjacent coefficients. -/
theorem interfaceHarmonicCoeff_pos {Dcell : Fin Nx → ℝ} {j k : Fin Nx}
    (hj : 0 < Dcell j) (hk : 0 < Dcell k) : 0 < interfaceHarmonicCoeff Dcell j k :=
  NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_pos hj hk

/-- Pure cell indicators have unit density sum in every cell. -/
theorem IsPureCellIndicator.sum_eq_one {ρ : Fin Nx → Fin Nm → ℝ} (hρ : IsPureCellIndicator ρ)
    (j : Fin Nx) : ∑ ℓ : Fin Nm, ρ j ℓ = 1 := by
  obtain ⟨ℓ₀, h1, h0⟩ := hρ j
  rw [Finset.sum_eq_single ℓ₀ (fun ℓ' _ h ↦ h0 ℓ' h) (fun hm ↦ (hm (Finset.mem_univ _)).elim), h1]

/-- Pure cell indicators are entrywise nonnegative. -/
theorem IsPureCellIndicator.nonneg {ρ : Fin Nx → Fin Nm → ℝ} (hρ : IsPureCellIndicator ρ)
    (j : Fin Nx) (ℓ : Fin Nm) : 0 ≤ ρ j ℓ := by
  obtain ⟨ℓ₀, h1, h0⟩ := hρ j
  by_cases h : ℓ = ℓ₀ <;> [subst h; skip]
  · rw [h1]; exact zero_le_one
  · rw [h0 ℓ h]

/-- Pure cell indicators produce positive cell coefficients from positive material coefficients. -/
theorem IsPureCellIndicator.materialCoeffExpansion_pos {ρ : Fin Nx → Fin Nm → ℝ}
    (hρ : IsPureCellIndicator ρ) {coeff : Fin Nm → ℝ} (hcoeff : ∀ ℓ, 0 < coeff ℓ) (j : Fin Nx) :
    0 < materialCoeffExpansion ρ coeff j := by
  obtain ⟨ℓ₀, h1, h0⟩ := hρ j
  rw [materialCoeffExpansion_apply, Finset.sum_eq_single ℓ₀ (fun ℓ' _ h ↦ by rw [h0 ℓ' h, zero_mul])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim), h1, one_mul]
  exact hcoeff ℓ₀

/-- **Erratum 1 counterexample (mixed cell densities)**: on `Nx = 2, Nm = 2` with `D = ![1, 1]`
and `ρ = 1/2`, true harmonic value is `1` while `\eqref{eq:approxD}` gives `1/2`. -/
theorem erratum1_mixed_cell_counterexample :
    let D : Fin 2 → ℝ := ![1, 1]
    let ρ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    (∀ j, ∑ ℓ, ρ j ℓ = 1) ∧ (∀ j ℓ, 0 ≤ ρ j ℓ) ∧
    interfaceHarmonicCoeff (materialCoeffExpansion ρ D) 0 1 = 1 ∧
    paperBilinearInterfaceCoeff ρ D 0 1 = 1 / 2 ∧
    interfaceHarmonicCoeff (materialCoeffExpansion ρ D) 0 1 ≠
      paperBilinearInterfaceCoeff ρ D 0 1 := by
  intro D ρ
  have hD (j : Fin 2) : materialCoeffExpansion ρ D j = 1 := by
    simp [materialCoeffExpansion_apply, ρ, D]; norm_num
  have hharm : interfaceHarmonicCoeff (materialCoeffExpansion ρ D) 0 1 = 1 := by
    rw [interfaceHarmonicCoeff_apply, hD 0, hD 1,
      NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_self one_ne_zero]
  have hbilin : paperBilinearInterfaceCoeff ρ D 0 1 = 1 / 2 := by
    simp [paperBilinearInterfaceCoeff_apply, ρ, D]; norm_num
  exact ⟨fun _ ↦ by simp [ρ], fun _ _ ↦ by norm_num, hharm, hbilin, by rw [hharm, hbilin]; norm_num⟩

/-- **Erratum 1 counterexample (non-unit density)**: on `Nx = 1, Nm = 1` with `D = ![1]` and
`ρ = 2`, harmonic value is `2` while `\eqref{eq:approxD}` gives `8`. -/
theorem erratum1_nonunit_density_counterexample :
    let D : Fin 1 → ℝ := ![1]
    let ρ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (2 : ℝ)
    interfaceHarmonicCoeff (materialCoeffExpansion ρ D) 0 0 = 2 ∧
    paperBilinearInterfaceCoeff ρ D 0 0 = 8 ∧
    interfaceHarmonicCoeff (materialCoeffExpansion ρ D) 0 0 ≠
      paperBilinearInterfaceCoeff ρ D 0 0 := by
  intro D ρ
  have hD0 : materialCoeffExpansion ρ D 0 = 2 := by simp [materialCoeffExpansion_apply, ρ, D]
  have hharm : interfaceHarmonicCoeff (materialCoeffExpansion ρ D) 0 0 = 2 := by
    rw [interfaceHarmonicCoeff_apply, hD0,
      NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_self two_ne_zero]
  have hbilin : paperBilinearInterfaceCoeff ρ D 0 0 = 8 := by
    simp [paperBilinearInterfaceCoeff_apply, ρ, D]; norm_num
  exact ⟨hharm, hbilin, by rw [hharm, hbilin]; norm_num⟩

/-- **Erratum 1 repaired theorem**: under `IsPureCellIndicator ρ` and positive `coeff`,
`interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff)` matches `paperBilinearInterfaceCoeff`. -/
theorem interfaceHarmonicCoeff_materialCoeffExpansion_eq_paperBilinear
    {ρ : Fin Nx → Fin Nm → ℝ} (hρ : IsPureCellIndicator ρ)
    {coeff : Fin Nm → ℝ} (hcoeff : ∀ ℓ, 0 < coeff ℓ) (j k : Fin Nx) :
    interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff) j k =
      paperBilinearInterfaceCoeff ρ coeff j k ∧
      0 < interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff) j k := by
  obtain ⟨ℓ₀, hj1, hj0⟩ := hρ j; obtain ⟨m₀, hk1, hk0⟩ := hρ k
  have hDj : materialCoeffExpansion ρ coeff j = coeff ℓ₀ := by
    rw [materialCoeffExpansion_apply, Finset.sum_eq_single ℓ₀
      (fun ℓ _ h ↦ by rw [hj0 ℓ h, zero_mul]) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      hj1, one_mul]
  have hDk : materialCoeffExpansion ρ coeff k = coeff m₀ := by
    rw [materialCoeffExpansion_apply, Finset.sum_eq_single m₀
      (fun m _ h ↦ by rw [hk0 m h, zero_mul]) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      hk1, one_mul]
  refine ⟨?_, by rw [interfaceHarmonicCoeff_apply, hDj, hDk]; exact
    NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_pos (hcoeff ℓ₀) (hcoeff m₀)⟩
  rw [interfaceHarmonicCoeff_apply, hDj, hDk,
    NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_def, paperBilinearInterfaceCoeff_apply,
    Finset.sum_eq_single ℓ₀ (fun ℓ _ h ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj0 ℓ h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim),
    Finset.sum_eq_single m₀ (fun m _ h ↦ by simp [hk0 m h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim), hj1, hk1]
  ring
end MaterialExpansion

/-! ### 3. 1D spherical finite-volume discretization and Erratum 2 -/

section FiniteVolume

/-- Spherical shell volume `(4π / 3) * (rOuter ^ 3 - rInner ^ 3)`. -/
noncomputable def sphereShellVolume (rInner rOuter : ℝ) : ℝ :=
  (4 * Real.pi / 3) * (rOuter ^ 3 - rInner ^ 3)
theorem sphereShellVolume_def (rInner rOuter : ℝ) : sphereShellVolume rInner rOuter =
    (4 * Real.pi / 3) * (rOuter ^ 3 - rInner ^ 3) := rfl
@[simp, grind =] theorem sphereShellVolume_apply (rInner rOuter : ℝ) :
    sphereShellVolume rInner rOuter = (4 * Real.pi / 3) * (rOuter ^ 3 - rInner ^ 3) := rfl

/-- Sphere surface area `4π * r ^ 2`. -/
noncomputable def sphereSurfaceArea (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2
theorem sphereSurfaceArea_def (r : ℝ) : sphereSurfaceArea r = 4 * Real.pi * r ^ 2 := rfl
@[simp, grind =] theorem sphereSurfaceArea_apply (r : ℝ) :
    sphereSurfaceArea r = 4 * Real.pi * r ^ 2 := rfl

/-- Spherical surface area is nonnegative. -/
theorem sphereSurfaceArea_nonneg (r : ℝ) : 0 ≤ sphereSurfaceArea r :=
  mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg r)

/-- Spherical surface area is strictly positive for `r ≠ 0`. -/
theorem sphereSurfaceArea_pos {r : ℝ} (hr : r ≠ 0) : 0 < sphereSurfaceArea r :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hr)

/-- Frustum identity linking `sphereShellVolume` and `sphereSurfaceArea`. -/
theorem sphereShellVolume_eq_frustum (rInner rOuter : ℝ) :
    sphereShellVolume rInner rOuter = ((rOuter - rInner) / 3) *
      (sphereSurfaceArea rInner + 4 * Real.pi * rInner * rOuter + sphereSurfaceArea rOuter) := by
  simp only [sphereShellVolume_apply, sphereSurfaceArea_apply]; ring

/-- Strict positivity of `sphereShellVolume` for `rInner < rOuter`. -/
theorem sphereShellVolume_pos {rInner rOuter : ℝ} (hlt : rInner < rOuter) :
    0 < sphereShellVolume rInner rOuter := by
  rw [sphereShellVolume_apply]
  have hpi : 0 < 4 * Real.pi / 3 := by positivity [Real.pi_pos]
  have hquad : 0 < rOuter ^ 2 + rOuter * rInner + rInner ^ 2 := by
    rw [show rOuter ^ 2 + rOuter * rInner + rInner ^ 2 =
        (rOuter + rInner / 2) ^ 2 + (3 / 4 : ℝ) * rInner ^ 2 by ring]
    by_cases hr : rInner = 0
    · subst hr; linarith [sq_pos_of_pos hlt]
    · linarith [sq_nonneg (rOuter + rInner / 2),
        mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (sq_pos_of_ne_zero hr)]
  rw [show rOuter ^ 3 - rInner ^ 3 = (rOuter - rInner) * (rOuter ^ 2 + rOuter * rInner + rInner ^ 2)
    by ring]
  exact mul_pos hpi (mul_pos (sub_pos.mpr hlt) hquad)

/-- Telescoping sum of spherical shell volumes across `r : Fin (Nx + 1) → ℝ`. -/
theorem sum_sphereShellVolume {Nx : ℕ} (r : Fin (Nx + 1) → ℝ) :
    ∑ j : Fin Nx, sphereShellVolume (r j.castSucc) (r j.succ) =
      sphereShellVolume (r 0) (r ⟨Nx, Nat.lt_succ_self Nx⟩) := by
  simp only [sphereShellVolume_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]; congr 1
  have hsucc := Fin.sum_univ_succ (fun e : Fin (Nx + 1) ↦ r e ^ 3)
  have hcast := Fin.sum_univ_castSucc (fun e : Fin (Nx + 1) ↦ r e ^ 3)
  rw [show (⟨Nx, Nat.lt_succ_self Nx⟩ : Fin (Nx + 1)) = Fin.last Nx from rfl]; linarith

section FVStencils
variable {Nx : ℕ} (dr : ℝ) (V : Fin Nx → ℝ) (edgeDS : Fin (Nx + 1) → ℝ)

/-- Raw 1D FV diffusion matrix matching `template.tex` (l. 300) with `-` on the subdiagonal. -/
noncomputable def fvDiffusionMatrixRaw : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun j k ↦
    if k.val = j.val + 1 then edgeDS j.succ / (dr * V j)
    else if j.val = k.val + 1 then -(edgeDS j.castSucc / (dr * V j))
    else if j = k then -(edgeDS j.succ + edgeDS j.castSucc) / (dr * V j)
    else 0
theorem fvDiffusionMatrixRaw_def : fvDiffusionMatrixRaw dr V edgeDS = Matrix.of fun j k ↦
    if k.val = j.val + 1 then edgeDS j.succ / (dr * V j)
    else if j.val = k.val + 1 then -(edgeDS j.castSucc / (dr * V j))
    else if j = k then -(edgeDS j.succ + edgeDS j.castSucc) / (dr * V j)
    else 0 := rfl
@[simp, grind =] theorem fvDiffusionMatrixRaw_apply (j k : Fin Nx) :
    fvDiffusionMatrixRaw dr V edgeDS j k =
      if k.val = j.val + 1 then edgeDS j.succ / (dr * V j)
      else if j.val = k.val + 1 then -(edgeDS j.castSucc / (dr * V j))
      else if j = k then -(edgeDS j.succ + edgeDS j.castSucc) / (dr * V j)
      else 0 := rfl

/-- Repaired 1D FV diffusion matrix with `+` on both subdiagonal and superdiagonal. -/
noncomputable def fvDiffusionMatrix : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun j k ↦
    if k.val = j.val + 1 then edgeDS j.succ / (dr * V j)
    else if j.val = k.val + 1 then edgeDS j.castSucc / (dr * V j)
    else if j = k then -(edgeDS j.succ + edgeDS j.castSucc) / (dr * V j)
    else 0
theorem fvDiffusionMatrix_def : fvDiffusionMatrix dr V edgeDS = Matrix.of fun j k ↦
    if k.val = j.val + 1 then edgeDS j.succ / (dr * V j)
    else if j.val = k.val + 1 then edgeDS j.castSucc / (dr * V j)
    else if j = k then -(edgeDS j.succ + edgeDS j.castSucc) / (dr * V j)
    else 0 := rfl
@[simp, grind =] theorem fvDiffusionMatrix_apply (j k : Fin Nx) :
    fvDiffusionMatrix dr V edgeDS j k =
      if k.val = j.val + 1 then edgeDS j.succ / (dr * V j)
      else if j.val = k.val + 1 then edgeDS j.castSucc / (dr * V j)
      else if j = k then -(edgeDS j.succ + edgeDS j.castSucc) / (dr * V j)
      else 0 := rfl
end FVStencils

/-- **Erratum 2 counterexample**: on `Fin 3`, `-fvDiffusionMatrixRaw` has positive off-diagonal
entry `1`, violating `IsZMatrix` and the interior constant kernel. -/
theorem erratum2_raw_diffusion_counterexample :
    let dr : ℝ := 1
    let V : Fin 3 → ℝ := fun _ ↦ 1
    let edgeDS : Fin 4 → ℝ := fun _ ↦ 1
    (-fvDiffusionMatrixRaw dr V edgeDS) 1 0 = 1 ∧ 0 < (-fvDiffusionMatrixRaw dr V edgeDS) 1 0 ∧
    ¬ (-fvDiffusionMatrixRaw dr V edgeDS).IsZMatrix ∧
    (fvDiffusionMatrixRaw dr V edgeDS *ᵥ (fun _ ↦ 1)) 1 ≠ 0 := by
  intro dr V edgeDS
  have h10 : (-fvDiffusionMatrixRaw dr V edgeDS) 1 0 = 1 := by
    simp [fvDiffusionMatrixRaw_apply, dr, V, edgeDS]
  have hnotZ : ¬ (-fvDiffusionMatrixRaw dr V edgeDS).IsZMatrix := fun hZ ↦
    by linarith [hZ.offDiag_nonpos (show (1 : Fin 3) ≠ 0 by decide), h10]
  have hmv : (fvDiffusionMatrixRaw dr V edgeDS *ᵥ (fun _ ↦ 1)) 1 = -2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, fvDiffusionMatrixRaw_apply, dr, V, edgeDS]
    norm_num
  exact ⟨h10, by linarith, hnotZ, by rw [hmv]; norm_num⟩

private noncomputable def edgeLeftPhi {Nx : ℕ} (φ : Fin Nx → ℝ) (e : Fin (Nx + 1)) : ℝ :=
  if h : 0 < e.val then φ ⟨e.val - 1, by omega⟩ else 0
private noncomputable def edgeRightPhi {Nx : ℕ} (φ : Fin Nx → ℝ) (e : Fin (Nx + 1)) : ℝ :=
  if h : e.val < Nx then φ ⟨e.val, h⟩ else 0
private lemma edgeLeftPhi_succ {Nx : ℕ} (φ : Fin Nx → ℝ) (j : Fin Nx) :
    edgeLeftPhi φ j.succ = φ j := by simp [edgeLeftPhi]
private lemma edgeRightPhi_castSucc {Nx : ℕ} (φ : Fin Nx → ℝ) (j : Fin Nx) :
    edgeRightPhi φ j.castSucc = φ j := by simp [edgeRightPhi, j.isLt]
private lemma edgeLeftPhi_zero {Nx : ℕ} (φ : Fin Nx → ℝ) :
    edgeLeftPhi φ 0 = 0 := by simp [edgeLeftPhi]
private lemma edgeRightPhi_last {Nx : ℕ} (φ : Fin Nx → ℝ) :
    edgeRightPhi φ (Fin.last Nx) = 0 := by simp [edgeRightPhi]

private lemma fvDiffusionMatrix_mulVec_eq_edgeFlux_diff {Nx : ℕ} (dr : ℝ) (V : Fin Nx → ℝ)
    (edgeDS : Fin (Nx + 1) → ℝ) (φ : Fin Nx → ℝ) (j : Fin Nx) :
    (fvDiffusionMatrix dr V edgeDS *ᵥ φ) j =
      (edgeDS j.succ * (edgeRightPhi φ j.succ - edgeLeftPhi φ j.succ) -
        edgeDS j.castSucc * (edgeRightPhi φ j.castSucc - edgeLeftPhi φ j.castSucc)) /
        (dr * V j) := by
  have hterm (k : Fin Nx) : fvDiffusionMatrix dr V edgeDS j k * φ k =
      (if k.val = j.val + 1 then edgeDS j.succ * φ k / (dr * V j) else 0) +
      (if j.val = k.val + 1 then edgeDS j.castSucc * φ k / (dr * V j) else 0) +
      (if k = j then -(edgeDS j.succ + edgeDS j.castSucc) * φ j / (dr * V j) else 0) := by
    rw [fvDiffusionMatrix_apply]
    by_cases h1 : k.val = j.val + 1
    · have h2 : j.val ≠ k.val + 1 := by omega
      have h3 : j ≠ k := fun e ↦ by subst e; omega
      simp only [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
        ite_eq_right_of_eq_false _ _ (eq_false h3.symm)]; ring
    · by_cases h2 : j.val = k.val + 1
      · have h3 : j ≠ k := fun e ↦ by subst e; omega
        simp only [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
          ite_eq_right_of_eq_false _ _ (eq_false h3.symm)]; ring
      · by_cases h3 : j = k
        · subst h3; simp; ring
        · simp only [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3),
            ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h3))]; ring
  rw [Matrix.mulVec, dotProduct]; simp_rw [hterm, Finset.sum_add_distrib]
  have hR : ∑ k : Fin Nx, (if k.val = j.val + 1 then edgeDS j.succ * φ k / (dr * V j) else 0) =
      edgeDS j.succ * edgeRightPhi φ j.succ / (dr * V j) := by
    by_cases h : j.val + 1 < Nx
    · rw [Finset.sum_eq_single ⟨j.val + 1, h⟩ (fun k _ hk ↦ ite_eq_right_iff.mpr fun e ↦
        absurd (Fin.ext e) hk) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp [edgeRightPhi, h]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases e : k.val = j.val + 1
        · exact absurd (e ▸ k.isLt) h
        · simp [e]]; simp [edgeRightPhi, h]
  have hL : ∑ k : Fin Nx, (if j.val = k.val + 1 then edgeDS j.castSucc * φ k / (dr * V j) else 0) =
      edgeDS j.castSucc * edgeLeftPhi φ j.castSucc / (dr * V j) := by
    by_cases h : 0 < j.val
    · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩ (fun k _ hk ↦ by
        by_cases e : j.val = k.val + 1
        · exact absurd (Fin.ext (by dsimp; omega)) hk
        · simp [e]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [edgeLeftPhi, h, Nat.sub_add_cancel h]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases e : j.val = k.val + 1
        · exfalso; omega
        · simp [e]]; simp [edgeLeftPhi, h]
  have hD : ∑ k : Fin Nx, (if k = j then -(edgeDS j.succ + edgeDS j.castSucc) * φ j /
      (dr * V j) else 0) = -(edgeDS j.succ + edgeDS j.castSucc) * φ j / (dr * V j) := by
    simp [Finset.sum_ite_eq']
  rw [hR, hL, hD, edgeLeftPhi_succ, edgeRightPhi_castSucc]; ring

/-- Interior constant kernel of `fvDiffusionMatrix`. -/
theorem fvDiffusionMatrix_interior_mulVec_ones {Nx : ℕ} (dr : ℝ) (V : Fin Nx → ℝ)
    (edgeDS : Fin (Nx + 1) → ℝ) {j : Fin Nx} (hL : 0 < j.val) (hR : j.val + 1 < Nx) :
    (fvDiffusionMatrix dr V edgeDS *ᵥ (fun _ ↦ 1)) j = 0 := by
  rw [fvDiffusionMatrix_mulVec_eq_edgeFlux_diff]; simp [edgeRightPhi, edgeLeftPhi, hR, hL]

/-- Discrete volume-weighted telescoping conservation law for `fvDiffusionMatrix`. -/
theorem sum_mul_fvDiffusionMatrix_mulVec {Nx : ℕ} (hNx : 0 < Nx) {dr : ℝ} (hdr : dr ≠ 0)
    {V : Fin Nx → ℝ} (hV : ∀ j, V j ≠ 0) (edgeDS : Fin (Nx + 1) → ℝ) (φ : Fin Nx → ℝ) :
    ∑ j : Fin Nx, (dr * V j) * (fvDiffusionMatrix dr V edgeDS *ᵥ φ) j =
      -edgeDS ⟨Nx, Nat.lt_succ_self Nx⟩ * φ ⟨Nx - 1, Nat.sub_lt hNx one_pos⟩ -
        edgeDS 0 * φ ⟨0, hNx⟩ := by
  let F : Fin (Nx + 1) → ℝ := fun e ↦ edgeDS e * (edgeRightPhi φ e - edgeLeftPhi φ e)
  have hterm (j : Fin Nx) : (dr * V j) * (fvDiffusionMatrix dr V edgeDS *ᵥ φ) j =
      F j.succ - F j.castSucc := by
    rw [fvDiffusionMatrix_mulVec_eq_edgeFlux_diff, mul_div_cancel₀ _ (mul_ne_zero hdr (hV j))]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsucc := Fin.sum_univ_succ F; have hcast := Fin.sum_univ_castSucc F
  have hlast : F (Fin.last Nx) =
      -edgeDS ⟨Nx, Nat.lt_succ_self Nx⟩ * φ ⟨Nx - 1, Nat.sub_lt hNx one_pos⟩ := by
    dsimp only [F]; rw [edgeRightPhi_last, zero_sub]
    simp only [edgeLeftPhi, Fin.val_last, hNx, ↓reduceDIte]
    change edgeDS ⟨Nx, Nat.lt_succ_self Nx⟩ * -φ ⟨Nx - 1, Nat.sub_lt hNx one_pos⟩ = _; ring
  have hzero : F 0 = edgeDS 0 * φ ⟨0, hNx⟩ := by
    simp only [F, edgeLeftPhi_zero, sub_zero, edgeRightPhi, Fin.val_zero, hNx, ↓reduceDIte]
  linarith

/-- Symmetry of `-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)` when `∀ j, V j ≠ 0`. -/
theorem isSymm_neg_diagonal_mul_fvDiffusionMatrix {Nx : ℕ} (dr : ℝ) {V : Fin Nx → ℝ}
    (hV : ∀ j, V j ≠ 0) (edgeDS : Fin (Nx + 1) → ℝ) :
    (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_mul]
  by_cases hjk : k.val = j.val + 1
  · have hne : j.val ≠ k.val + 1 := by omega
    have h1 : fvDiffusionMatrix dr V edgeDS j k = edgeDS j.succ / (dr * V j) := by
      rw [fvDiffusionMatrix_apply, ite_eq_left_of_eq_true _ _ (eq_true hjk)]
    have h2 : fvDiffusionMatrix dr V edgeDS k j = edgeDS k.castSucc / (dr * V k) := by
      rw [fvDiffusionMatrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hne),
        ite_eq_left_of_eq_true _ _ (eq_true hjk)]
    rw [h1, h2, show j.succ = k.castSucc from Fin.ext (by simp [hjk])]; field_simp [hV j, hV k]
  · by_cases hkj : j.val = k.val + 1
    · have h1 : fvDiffusionMatrix dr V edgeDS j k = edgeDS j.castSucc / (dr * V j) := by
        rw [fvDiffusionMatrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hjk),
          ite_eq_left_of_eq_true _ _ (eq_true hkj)]
      have h2 : fvDiffusionMatrix dr V edgeDS k j = edgeDS k.succ / (dr * V k) := by
        rw [fvDiffusionMatrix_apply, ite_eq_left_of_eq_true _ _ (eq_true hkj)]
      rw [h1, h2, show k.succ = j.castSucc from Fin.ext (by simp [hkj])]; field_simp [hV j, hV k]
    · by_cases heq : j = k
      · subst heq; rfl
      · simp [fvDiffusionMatrix_apply, hjk, hkj, heq, Ne.symm heq]

/-- Z-matrix property of `-fvDiffusionMatrix dr V edgeDS`. -/
theorem isZMatrix_neg_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr) {V : Fin Nx → ℝ}
    (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ} (hedge : ∀ e, 0 ≤ edgeDS e) :
    (-fvDiffusionMatrix dr V edgeDS).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro j k hjk
  simp only [Matrix.neg_apply, fvDiffusionMatrix_apply, hjk, ↓reduceIte, neg_nonpos]
  split_ifs <;> first | exact div_nonneg (hedge _) (mul_pos hdr (hV j)).le | exact le_rfl

/-- Z-matrix property of `-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)`. -/
theorem isZMatrix_neg_diagonal_mul_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ} (hedge : ∀ e, 0 ≤ edgeDS e) :
    (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro j k hjk
  simp only [Matrix.neg_apply, Matrix.diagonal_mul, neg_nonpos]
  exact mul_nonneg (hV j).le
    (neg_nonpos.mp ((isZMatrix_neg_fvDiffusionMatrix hdr hV hedge).offDiag_nonpos hjk))

private lemma dotProduct_neg_diagonal_mul_fvDiffusionMatrix_mulVec {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) (edgeDS : Fin (Nx + 1) → ℝ) (x : Fin Nx → ℝ) :
    x ⬝ᵥ (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)) *ᵥ x =
      (∑ e : Fin (Nx + 1), edgeDS e * (edgeRightPhi x e - edgeLeftPhi x e) ^ 2) / dr := by
  let F : Fin (Nx + 1) → ℝ := fun e ↦ edgeDS e * (edgeRightPhi x e - edgeLeftPhi x e)
  have hterm (j : Fin Nx) : x j * ((-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)) *ᵥ x) j =
      (x j * F j.castSucc - x j * F j.succ) / dr := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      fvDiffusionMatrix_mulVec_eq_edgeFlux_diff]
    field_simp [(hV j).ne', hdr.ne']; ring
  rw [dotProduct]; simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]; congr 1
  have hL : ∑ j : Fin Nx, x j * F j.castSucc = ∑ e : Fin (Nx + 1), edgeRightPhi x e * F e := by
    rw [Fin.sum_univ_castSucc (fun e : Fin (Nx + 1) ↦ edgeRightPhi x e * F e),
      edgeRightPhi_last, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [edgeRightPhi_castSucc]
  have hR : ∑ j : Fin Nx, x j * F j.succ = ∑ e : Fin (Nx + 1), edgeLeftPhi x e * F e := by
    rw [Fin.sum_univ_succ (fun e : Fin (Nx + 1) ↦ edgeLeftPhi x e * F e),
      edgeLeftPhi_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [edgeLeftPhi_succ]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by simp only [F]; ring

/-- Stieltjes property of `-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)`. -/
theorem isStieltjes_neg_diagonal_mul_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ}
    (h0 : 0 ≤ edgeDS 0) (hedge : ∀ e : Fin Nx, 0 < edgeDS e.succ) :
    (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)).IsStieltjes := by
  have hedge0 : ∀ e : Fin (Nx + 1), 0 ≤ edgeDS e := Fin.cases h0 (fun j ↦ (hedge j).le)
  rw [Matrix.isStieltjes_iff]
  refine ⟨isSymm_neg_diagonal_mul_fvDiffusionMatrix dr (fun j ↦ (hV j).ne') edgeDS,
    isZMatrix_neg_diagonal_mul_fvDiffusionMatrix hdr hV hedge0, fun x hx ↦ ?_⟩
  rw [dotProduct_neg_diagonal_mul_fvDiffusionMatrix_mulVec hdr hV edgeDS x]
  refine div_pos (lt_of_le_of_ne (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hedge0 e) (sq_nonneg _))
    fun hsum0 ↦ ?_) hdr
  have hstep (e : Fin Nx) : edgeRightPhi x e.succ = edgeLeftPhi x e.succ := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hedge0 i) (sq_nonneg _)).mp hsum0.symm e.succ (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (hedge e).ne'))
  have hback : ∀ k : ℕ, (hk : k < Nx) → x ⟨Nx - 1 - k, by omega⟩ = 0 := by
    intro k; induction k with
    | zero =>
      intro hk; have hlast := hstep ⟨Nx - 1, by omega⟩
      have hs : Fin.succ ⟨Nx - 1, by omega⟩ = Fin.last Nx := Fin.ext (by simp; omega)
      rw [hs, edgeRightPhi_last] at hlast; rw [← hs, edgeLeftPhi_succ] at hlast; exact hlast.symm
    | succ k ih =>
      intro hk; have hst := hstep ⟨Nx - 1 - (k + 1), by omega⟩
      have hR : edgeRightPhi x (Fin.succ ⟨Nx - 1 - (k + 1), by omega⟩) =
          x ⟨Nx - 1 - k, by omega⟩ := by
        simp only [edgeRightPhi, Fin.val_succ, show Nx - 1 - (k + 1) + 1 < Nx by omega, ↓reduceDIte]
        congr 1; ext; simp; omega
      rw [hR, edgeLeftPhi_succ, ih (by omega)] at hst; exact hst.symm
  exact hx (funext fun j ↦ by
    simpa [show (⟨Nx - 1 - (Nx - 1 - j.val), by omega⟩ : Fin Nx) = j from Fin.ext (by simp; omega)]
      using hback (Nx - 1 - j.val) (by omega))

/-- Nonsingular M-matrix property of `-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)`. -/
theorem isNonsingularMMatrix_neg_diagonal_mul_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ}
    (h0 : 0 ≤ edgeDS 0) (hedge : ∀ e : Fin Nx, 0 < edgeDS e.succ) :
    (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)).IsNonsingularMMatrix :=
  (isStieltjes_neg_diagonal_mul_fvDiffusionMatrix hdr hV h0 hedge).isNonsingularMMatrix

/-- Monotonicity of `-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)`. -/
theorem isMonotone_neg_diagonal_mul_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ}
    (h0 : 0 ≤ edgeDS 0) (hedge : ∀ e : Fin Nx, 0 < edgeDS e.succ) :
    (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)).IsMonotone :=
  (isNonsingularMMatrix_neg_diagonal_mul_fvDiffusionMatrix hdr hV h0 hedge).isMonotone

/-- Nonsingular M-matrix property of `-fvDiffusionMatrix dr V edgeDS`. -/
theorem isNonsingularMMatrix_neg_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ}
    (h0 : 0 ≤ edgeDS 0) (hedge : ∀ e : Fin Nx, 0 < edgeDS e.succ) :
    (-fvDiffusionMatrix dr V edgeDS).IsNonsingularMMatrix := by
  have hedge0 : ∀ e : Fin (Nx + 1), 0 ≤ edgeDS e := Fin.cases h0 (fun j ↦ (hedge j).le)
  have hP := (isNonsingularMMatrix_neg_diagonal_mul_fvDiffusionMatrix hdr hV h0 hedge).isPMatrix
  have hEq : -fvDiffusionMatrix dr V edgeDS = Matrix.diagonal (fun j ↦ (V j)⁻¹) *
      (-(Matrix.diagonal V * fvDiffusionMatrix dr V edgeDS)) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun j ↦ (V j)⁻¹ * V j) = (1 : Matrix (Fin Nx) (Fin Nx) ℝ) := by
      ext j k; by_cases hjk : j = k <;> simp [Matrix.one_apply, hjk, (hV _).ne']
    rw [hdiag1, Matrix.one_mul]
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  exact ⟨isZMatrix_neg_fvDiffusionMatrix hdr hV hedge0,
    hEq ▸ hP.diagonal_mul fun j ↦ inv_pos.mpr (hV j)⟩

/-- Monotonicity (inverse nonnegativity) of `-fvDiffusionMatrix dr V edgeDS`. -/
theorem isMonotone_neg_fvDiffusionMatrix {Nx : ℕ} {dr : ℝ} (hdr : 0 < dr)
    {V : Fin Nx → ℝ} (hV : ∀ j, 0 < V j) {edgeDS : Fin (Nx + 1) → ℝ}
    (h0 : 0 ≤ edgeDS 0) (hedge : ∀ e : Fin Nx, 0 < edgeDS e.succ) :
    (-fvDiffusionMatrix dr V edgeDS).IsMonotone :=
  (isNonsingularMMatrix_neg_fvDiffusionMatrix hdr hV h0 hedge).isMonotone

section FVHarmonicDS
variable {Nx Nm : ℕ} (ρ : Fin Nx → Fin Nm → ℝ) (coeff : Fin Nm → ℝ) (S : Fin (Nx + 1) → ℝ)

/-- Interface `(D * S)_e` product using clamped boundary cell densities. -/
noncomputable def fvInterfaceHarmonicDS (e : Fin (Nx + 1)) : ℝ :=
  if h : 0 < Nx then interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff)
    ⟨e.val - 1, by omega⟩ ⟨min e.val (Nx - 1), by omega⟩ * S e else 0
theorem fvInterfaceHarmonicDS_def (e : Fin (Nx + 1)) : fvInterfaceHarmonicDS ρ coeff S e =
    if h : 0 < Nx then interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff)
      ⟨e.val - 1, by omega⟩ ⟨min e.val (Nx - 1), by omega⟩ * S e else 0 := rfl
end FVHarmonicDS
@[simp, grind =] theorem fvInterfaceHarmonicDS_apply {Nx Nm : ℕ} {ρ : Fin Nx → Fin Nm → ℝ}
    {coeff : Fin Nm → ℝ} {S : Fin (Nx + 1) → ℝ} (hNx : 0 < Nx) (e : Fin (Nx + 1)) :
    fvInterfaceHarmonicDS ρ coeff S e = interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff)
      ⟨e.val - 1, by omega⟩ ⟨min e.val (Nx - 1), by omega⟩ * S e := by
  simp [fvInterfaceHarmonicDS, hNx]

section FVMatPair
variable {Nx Nm : ℕ} (dr : ℝ) (V : Fin Nx → ℝ) (S : Fin (Nx + 1) → ℝ) (ρ : Fin Nx → Fin Nm → ℝ)

/-- Material-pair finite-volume matrix `D^{(ℓ, m)}` repaired with `+` on the subdiagonal. -/
noncomputable def fvMaterialPairMatrix (ℓ m : Fin Nm) : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun j k ↦
    if k.val = j.val + 1 then ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.succ / (dr * V j)
    else if j.val = k.val + 1 then ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.castSucc / (dr * V j)
    else if j = k then
      -(ρ j ℓ * ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m *
          (ρ j ℓ + ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m) * S j.succ +
        ρ j ℓ * ρ ⟨j.val - 1, by omega⟩ m *
          (ρ j ℓ + ρ ⟨j.val - 1, by omega⟩ m) * S j.castSucc) / (dr * V j) else 0
theorem fvMaterialPairMatrix_def (ℓ m : Fin Nm) : fvMaterialPairMatrix dr V S ρ ℓ m =
    Matrix.of fun j k ↦
      if k.val = j.val + 1 then ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.succ / (dr * V j)
      else if j.val = k.val + 1 then ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.castSucc / (dr * V j)
      else if j = k then
        -(ρ j ℓ * ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m *
            (ρ j ℓ + ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m) * S j.succ +
          ρ j ℓ * ρ ⟨j.val - 1, by omega⟩ m *
            (ρ j ℓ + ρ ⟨j.val - 1, by omega⟩ m) * S j.castSucc) / (dr * V j) else 0 := rfl
@[simp, grind =] theorem fvMaterialPairMatrix_apply (ℓ m : Fin Nm) (j k : Fin Nx) :
    fvMaterialPairMatrix dr V S ρ ℓ m j k =
      if k.val = j.val + 1 then ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.succ / (dr * V j)
      else if j.val = k.val + 1 then ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.castSucc / (dr * V j)
      else if j = k then
        -(ρ j ℓ * ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m *
            (ρ j ℓ + ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m) * S j.succ +
          ρ j ℓ * ρ ⟨j.val - 1, by omega⟩ m *
            (ρ j ℓ + ρ ⟨j.val - 1, by omega⟩ m) * S j.castSucc) / (dr * V j) else 0 := rfl
end FVMatPair

/-- Exact material-pair matrix expansion of `fvDiffusionMatrix` under `IsPureCellIndicator`. -/
theorem fvDiffusionMatrix_eq_sum_fvMaterialPairMatrix {Nx Nm : ℕ} (dr : ℝ) (V : Fin Nx → ℝ)
    (S : Fin (Nx + 1) → ℝ) {ρ : Fin Nx → Fin Nm → ℝ} (hρ : IsPureCellIndicator ρ)
    {coeff : Fin Nm → ℝ} (hcoeff : ∀ ℓ, 0 < coeff ℓ) :
    fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ coeff S) =
      ∑ ℓ : Fin Nm, ∑ m : Fin Nm,
        (coeff ℓ * coeff m / (coeff ℓ + coeff m)) • fvMaterialPairMatrix dr V S ρ ℓ m := by
  ext j k
  have hNx : 0 < Nx := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hpair (a b : Fin Nx) :
      interfaceHarmonicCoeff (materialCoeffExpansion ρ coeff) a b =
        ∑ ℓ : Fin Nm, ∑ m : Fin Nm,
          (coeff ℓ * coeff m / (coeff ℓ + coeff m)) * (ρ a ℓ * ρ b m * (ρ a ℓ + ρ b m)) := by
    rw [(interfaceHarmonicCoeff_materialCoeffExpansion_eq_paperBilinear hρ hcoeff a b).1,
      paperBilinearInterfaceCoeff_apply]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hjk : k.val = j.val + 1
  · rw [show fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ coeff S) j k =
        fvInterfaceHarmonicDS ρ coeff S j.succ / (dr * V j) by
      rw [fvDiffusionMatrix_apply]; split_ifs; rfl,
      fvInterfaceHarmonicDS_apply hNx, Fin.ext (by simp) (a := ⟨j.succ.val - 1, by omega⟩)
      (b := j), Fin.ext (by simp; omega) (a := ⟨min j.succ.val (Nx - 1), by omega⟩) (b := k),
      hpair j k, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show fvMaterialPairMatrix dr V S ρ ℓ m j k =
        ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.succ / (dr * V j) by
      rw [fvMaterialPairMatrix_apply]; split_ifs; rfl]; ring
  · by_cases hkj : j.val = k.val + 1
    · rw [show fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ coeff S) j k =
          fvInterfaceHarmonicDS ρ coeff S j.castSucc / (dr * V j) by
        rw [fvDiffusionMatrix_apply]; split_ifs; rfl,
        fvInterfaceHarmonicDS_apply hNx, Fin.ext (by simp; omega)
        (a := ⟨j.castSucc.val - 1, by omega⟩) (b := k), Fin.ext (by simp; omega)
        (a := ⟨min j.castSucc.val (Nx - 1), by omega⟩) (b := j),
        interfaceHarmonicCoeff_comm _ k j, hpair j k, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show fvMaterialPairMatrix dr V S ρ ℓ m j k =
          ρ j ℓ * ρ k m * (ρ j ℓ + ρ k m) * S j.castSucc / (dr * V j) by
        rw [fvMaterialPairMatrix_apply]; split_ifs; rfl]; ring
    · by_cases heq : j = k
      · subst heq
        rw [show fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ coeff S) j j =
            -(fvInterfaceHarmonicDS ρ coeff S j.succ +
              fvInterfaceHarmonicDS ρ coeff S j.castSucc) / (dr * V j) by
          rw [fvDiffusionMatrix_apply]; split_ifs <;> first | rfl | omega,
          fvInterfaceHarmonicDS_apply hNx, fvInterfaceHarmonicDS_apply hNx,
          Fin.ext (by simp) (a := ⟨j.succ.val - 1, by omega⟩) (b := j),
          Fin.ext (by simp) (a := ⟨min j.succ.val (Nx - 1), by omega⟩)
            (b := ⟨min (j.val + 1) (Nx - 1), by omega⟩),
          Fin.ext (by simp) (a := ⟨j.castSucc.val - 1, by omega⟩) (b := ⟨j.val - 1, by omega⟩),
          Fin.ext (by simp; omega) (a := ⟨min j.castSucc.val (Nx - 1), by omega⟩) (b := j),
          interfaceHarmonicCoeff_comm _ ⟨j.val - 1, _⟩ j,
          hpair j ⟨min (j.val + 1) (Nx - 1), by omega⟩, hpair j ⟨j.val - 1, by omega⟩]
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show fvMaterialPairMatrix dr V S ρ ℓ m j j =
            -(ρ j ℓ * ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m *
                (ρ j ℓ + ρ ⟨min (j.val + 1) (Nx - 1), by omega⟩ m) * S j.succ +
              ρ j ℓ * ρ ⟨j.val - 1, by omega⟩ m *
                (ρ j ℓ + ρ ⟨j.val - 1, by omega⟩ m) * S j.castSucc) / (dr * V j) by
          rw [fvMaterialPairMatrix_apply]; split_ifs <;> first | rfl | omega]; ring
      · simp [fvDiffusionMatrix_apply, fvMaterialPairMatrix_apply, hjk, hkj, heq]
end FiniteVolume

/-! ### 4. Multigroup matrix system, Erratum 3a, power convergence, and witness -/

section MultigroupMatrix

section FissionMats
variable {G : ℕ} (χ : Fin G → ℝ) (ν : ℝ) (sigmaF : Fin G → ℝ)

/-- Source `template.tex` (l. 326) fission matrix `(\chi_g \nu \Sigma_{f,g'})`, transposed
relative to `\Phi \widetilde{\Sigma}_f`. -/
def fissionProdMatPaper : Matrix (Fin G) (Fin G) ℝ := Matrix.of fun g g' ↦ χ g * (ν * sigmaF g')
theorem fissionProdMatPaper_def :
    fissionProdMatPaper χ ν sigmaF = Matrix.of fun g g' ↦ χ g * (ν * sigmaF g') := rfl
@[simp, grind =] theorem fissionProdMatPaper_apply (g g' : Fin G) :
    fissionProdMatPaper χ ν sigmaF g g' = χ g * (ν * sigmaF g') := rfl

/-- Repaired multigroup fission matrix `\widetilde{\Sigma}_f` with `(g', g)` entry
`\nu \Sigma_{f,g'} \chi_g`. -/
def fissionProdMat : Matrix (Fin G) (Fin G) ℝ := Matrix.of fun g' g ↦ ν * sigmaF g' * χ g
theorem fissionProdMat_def :
    fissionProdMat χ ν sigmaF = Matrix.of fun g' g ↦ ν * sigmaF g' * χ g := rfl
@[simp, grind =] theorem fissionProdMat_apply (g' g : Fin G) :
    fissionProdMat χ ν sigmaF g' g = ν * sigmaF g' * χ g := rfl

/-- `fissionProdMat` is the transpose of `fissionProdMatPaper`. -/
theorem fissionProdMat_eq_transpose_paper :
    fissionProdMat χ ν sigmaF = (fissionProdMatPaper χ ν sigmaF)ᵀ := by
  ext g' g; simp [mul_comm, mul_left_comm]
end FissionMats

/-- **Erratum 3a counterexample**: `(Φ * fissionProdMatPaper) 0 0 = 0 ≠ 1`. -/
theorem erratum3a_fissionProdMat_counterexample :
    let χ : Fin 2 → ℝ := ![1, 0]; let ν : ℝ := 1; let sigmaF : Fin 2 → ℝ := ![0, 1]
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    χ 0 * ν * ∑ g' : Fin 2, sigmaF g' * Φ 0 g' = 1 ∧
    (Φ * fissionProdMatPaper χ ν sigmaF) 0 0 = 0 ∧
    (Φ * fissionProdMatPaper χ ν sigmaF) 0 0 ≠ χ 0 * ν * ∑ g' : Fin 2, sigmaF g' * Φ 0 g' := by
  intro χ ν sigmaF Φ
  have htrue : χ 0 * ν * ∑ g' : Fin 2, sigmaF g' * Φ 0 g' = 1 := by simp [χ, ν, sigmaF, Φ]
  have hpaper : (Φ * fissionProdMatPaper χ ν sigmaF) 0 0 = 0 := by
    simp [Matrix.mul_apply, fissionProdMatPaper_apply, χ, ν, sigmaF, Φ]
  exact ⟨htrue, hpaper, by rw [htrue, hpaper]; norm_num⟩

/-- **Erratum 3a repaired identity**: `(Φ * fissionProdMat χ ν sigmaF) j g` equals exact fission
birth `\chi_g \nu \sum_{g'} \Sigma_{f,g'} \Phi_{j, g'}`. -/
@[simp] theorem mul_fissionProdMat_apply {Nx G : ℕ} (Φ : Matrix (Fin Nx) (Fin G) ℝ)
    (χ : Fin G → ℝ) (ν : ℝ) (sigmaF : Fin G → ℝ) (j : Fin Nx) (g : Fin G) :
    (Φ * fissionProdMat χ ν sigmaF) j g = χ g * ν * ∑ g' : Fin G, sigmaF g' * Φ j g' := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g' _ ↦ by simp only [fissionProdMat_apply]; ring

/-- Nonnegativity of `fissionProdMat` from nonnegative `ν`, `χ`, `sigmaF`. -/
theorem fissionProdMat_isEntrywiseNonneg {G : ℕ} {χ : Fin G → ℝ} {ν : ℝ} {sigmaF : Fin G → ℝ}
    (hν : 0 ≤ ν) (hχ : ∀ g, 0 ≤ χ g) (hsigmaF : ∀ g, 0 ≤ sigmaF g) :
    (fissionProdMat χ ν sigmaF).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun g' g ↦ mul_nonneg (mul_nonneg hν (hsigmaF g')) (hχ g)

section FullRankSystem
variable {Nx G : ℕ} {ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
variable (Dmat : ιD → Matrix (Fin Nx) (Fin Nx) ℝ) (Mmat : ιD → Matrix (Fin G) (Fin G) ℝ)
variable (ρMat : ιM → Matrix (Fin Nx) (Fin Nx) ℝ) (sigmaMat : ιM → Matrix (Fin G) (Fin G) ℝ)

/-- Full-rank multigroup loss linear operator on `Matrix (Fin Nx) (Fin G) ℝ`. -/
def multigroupLossOp : Matrix (Fin Nx) (Fin G) ℝ →ₗ[ℝ] Matrix (Fin Nx) (Fin G) ℝ :=
  -Matrix.multitermSylvesterMap Dmat Mmat + Matrix.multitermSylvesterMap ρMat sigmaMat
theorem multigroupLossOp_def : multigroupLossOp Dmat Mmat ρMat sigmaMat =
    -Matrix.multitermSylvesterMap Dmat Mmat + Matrix.multitermSylvesterMap ρMat sigmaMat := rfl
@[simp, grind =] theorem multigroupLossOp_apply (Φ : Matrix (Fin Nx) (Fin G) ℝ) :
    multigroupLossOp Dmat Mmat ρMat sigmaMat Φ =
      -(∑ p : ιD, Dmat p * Φ * Mmat p) + ∑ l : ιM, ρMat l * Φ * sigmaMat l := by
  simp only [multigroupLossOp, LinearMap.add_apply, LinearMap.neg_apply,
    Matrix.multitermSylvesterMap_apply]

/-- Full-rank multigroup fission linear operator on `Matrix (Fin Nx) (Fin G) ℝ`. -/
def multigroupFissionOp (ρMat : ιM → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ) :
    Matrix (Fin Nx) (Fin G) ℝ →ₗ[ℝ] Matrix (Fin Nx) (Fin G) ℝ :=
  Matrix.multitermSylvesterMap ρMat sigmaFMat
theorem multigroupFissionOp_def (ρMat : ιM → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ) :
    multigroupFissionOp ρMat sigmaFMat = Matrix.multitermSylvesterMap ρMat sigmaFMat := rfl
@[simp, grind =] theorem multigroupFissionOp_apply (ρMat : ιM → Matrix (Fin Nx) (Fin Nx) ℝ)
    (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ) (Φ : Matrix (Fin Nx) (Fin G) ℝ) :
    multigroupFissionOp ρMat sigmaFMat Φ = ∑ l : ιM, ρMat l * Φ * sigmaFMat l := rfl

/-- Kronecker-sum matrix representation of `multigroupLossOp`. -/
def fullRankKronecker : Matrix (Fin G × Fin Nx) (Fin G × Fin Nx) ℝ :=
  -Matrix.multitermSylvesterKronecker Dmat Mmat + Matrix.multitermSylvesterKronecker ρMat sigmaMat
theorem fullRankKronecker_def : fullRankKronecker Dmat Mmat ρMat sigmaMat =
    -Matrix.multitermSylvesterKronecker Dmat Mmat +
      Matrix.multitermSylvesterKronecker ρMat sigmaMat := rfl
@[simp, grind =] theorem fullRankKronecker_apply (ij kl : Fin G × Fin Nx) :
    fullRankKronecker Dmat Mmat ρMat sigmaMat ij kl =
      -(∑ p : ιD, Mmat p kl.1 ij.1 * Dmat p ij.2 kl.2) +
        ∑ l : ιM, sigmaMat l kl.1 ij.1 * ρMat l ij.2 kl.2 := by
  simp [fullRankKronecker_def]

/-- Full-rank implicit power-iteration step equation `\eqref{eq_powerit}`. -/
def fullRankStepEq (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ)
    (Φ Φtilde : Matrix (Fin Nx) (Fin G) ℝ) : Prop :=
  multigroupLossOp Dmat Mmat ρMat sigmaMat Φtilde = multigroupFissionOp ρMat sigmaFMat Φ
theorem fullRankStepEq_def (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ)
    (Φ Φtilde : Matrix (Fin Nx) (Fin G) ℝ) :
    fullRankStepEq Dmat Mmat ρMat sigmaMat sigmaFMat Φ Φtilde ↔
      multigroupLossOp Dmat Mmat ρMat sigmaMat Φtilde =
        multigroupFissionOp ρMat sigmaFMat Φ := Iff.rfl
@[simp, grind =] theorem fullRankStepEq_iff {sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ}
    {Φ Φtilde : Matrix (Fin Nx) (Fin G) ℝ} :
    fullRankStepEq Dmat Mmat ρMat sigmaMat sigmaFMat Φ Φtilde ↔
      multigroupLossOp Dmat Mmat ρMat sigmaMat Φtilde =
        multigroupFissionOp ρMat sigmaFMat Φ := Iff.rfl

/-- `multigroupLossOp` expressed as a single `Matrix.multitermSylvesterMap` over `ιD ⊕ ιM`. -/
theorem multigroupLossOp_eq_multitermSylvesterMap_sumElim :
    multigroupLossOp Dmat Mmat ρMat sigmaMat = Matrix.multitermSylvesterMap
      (Sum.elim (fun p ↦ -Dmat p) ρMat) (Sum.elim Mmat sigmaMat) := by
  ext Φ j g; simp [multigroupLossOp_apply, Fintype.sum_sum_type, Matrix.sum_apply]

/-- `fullRankKronecker` expressed as `Matrix.multitermSylvesterKronecker` over `ιD ⊕ ιM`. -/
theorem fullRankKronecker_eq_multitermSylvesterKronecker_sumElim :
    fullRankKronecker Dmat Mmat ρMat sigmaMat = Matrix.multitermSylvesterKronecker
      (Sum.elim (fun p ↦ -Dmat p) ρMat) (Sum.elim Mmat sigmaMat) := by
  ext ⟨g₁, j₁⟩ ⟨g₂, j₂⟩; simp [Matrix.multitermSylvesterKronecker_apply, Fintype.sum_sum_type]

/-- Vectorization identity for `multigroupLossOp` via `fullRankKronecker`. -/
theorem vec_multigroupLossOp (X : Matrix (Fin Nx) (Fin G) ℝ) :
    (multigroupLossOp Dmat Mmat ρMat sigmaMat X).vec =
      fullRankKronecker Dmat Mmat ρMat sigmaMat *ᵥ X.vec := by
  rw [multigroupLossOp_eq_multitermSylvesterMap_sumElim,
    fullRankKronecker_eq_multitermSylvesterKronecker_sumElim, Matrix.vec_multitermSylvesterMap]

/-- Equivalence between `fullRankStepEq` and its Kronecker linear system. -/
theorem fullRankStepEq_iff_kronecker_mulVec {sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ}
    {Φ Φtilde : Matrix (Fin Nx) (Fin G) ℝ} :
    fullRankStepEq Dmat Mmat ρMat sigmaMat sigmaFMat Φ Φtilde ↔
      fullRankKronecker Dmat Mmat ρMat sigmaMat *ᵥ Φtilde.vec =
        (multigroupFissionOp ρMat sigmaFMat Φ).vec := by
  rw [fullRankStepEq_iff, ← Matrix.vec_inj, vec_multigroupLossOp]

section FullRankSolve
variable {Dmat : ιD → Matrix (Fin Nx) (Fin Nx) ℝ} {Mmat : ιD → Matrix (Fin G) (Fin G) ℝ}
variable {ρMat : ιM → Matrix (Fin Nx) (Fin Nx) ℝ} {sigmaMat : ιM → Matrix (Fin G) (Fin G) ℝ}

/-- Positive definiteness of `fullRankKronecker` under PSD/PD term hypotheses. -/
theorem posDef_fullRankKronecker_of_posSemidef
    (hD : ∀ p, (-Dmat p).PosSemidef) (hM : ∀ p, (Mmat p).PosSemidef)
    (hρ : ∀ l, (ρMat l).PosSemidef) (hSigma : ∀ l, (sigmaMat l).PosSemidef)
    (hpos : (∃ p, (-Dmat p).PosDef ∧ (Mmat p).PosDef) ∨
      (∃ l, (ρMat l).PosDef ∧ (sigmaMat l).PosDef)) :
    (fullRankKronecker Dmat Mmat ρMat sigmaMat).PosDef := by
  rw [fullRankKronecker_eq_multitermSylvesterKronecker_sumElim]
  refine Matrix.posDef_multitermSylvesterKronecker_of_posSemidef (Sum.rec hD hρ) (Sum.rec hM hSigma)
    (hpos.elim (fun ⟨p, h1, h2⟩ ↦ ⟨Sum.inl p, h1, h2⟩) fun ⟨l, h1, h2⟩ ↦ ⟨Sum.inr l, h1, h2⟩)

/-- Unique solvability of `fullRankStepEq` under PSD/PD factor hypotheses. -/
theorem existsUnique_fullRankStep_of_posSemidef (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ)
    (hD : ∀ p, (-Dmat p).PosSemidef) (hM : ∀ p, (Mmat p).PosSemidef)
    (hρ : ∀ l, (ρMat l).PosSemidef) (hSigma : ∀ l, (sigmaMat l).PosSemidef)
    (hpos : (∃ p, (-Dmat p).PosDef ∧ (Mmat p).PosDef) ∨
      (∃ l, (ρMat l).PosDef ∧ (sigmaMat l).PosDef))
    (Φ : Matrix (Fin Nx) (Fin G) ℝ) :
    ∃! Φtilde : Matrix (Fin Nx) (Fin G) ℝ,
      fullRankStepEq Dmat Mmat ρMat sigmaMat sigmaFMat Φ Φtilde := by
  simp_rw [fullRankStepEq_iff, multigroupLossOp_eq_multitermSylvesterMap_sumElim]
  exact Matrix.existsUnique_multitermSylvester_of_posSemidef (Sum.rec hD hρ) (Sum.rec hM hSigma)
    (hpos.elim (fun ⟨p, h1, h2⟩ ↦ ⟨Sum.inl p, h1, h2⟩) fun ⟨l, h1, h2⟩ ↦ ⟨Sum.inr l, h1, h2⟩)
    _

/-- Unique solvability of `fullRankStepEq` under Frobenius coercivity of `multigroupLossOp`. -/
theorem existsUnique_fullRankStep_of_frobenius_pos (sigmaFMat : ιM → Matrix (Fin G) (Fin G) ℝ)
    (hPos : ∀ X : Matrix (Fin Nx) (Fin G) ℝ,
      X ≠ 0 → 0 < ⟪X, multigroupLossOp Dmat Mmat ρMat sigmaMat X⟫_ℝ)
    (Φ : Matrix (Fin Nx) (Fin G) ℝ) :
    ∃! Φtilde : Matrix (Fin Nx) (Fin G) ℝ,
      fullRankStepEq Dmat Mmat ρMat sigmaMat sigmaFMat Φ Φtilde :=
  Matrix.existsUnique_of_frobenius_inner_pos hPos (multigroupFissionOp ρMat sigmaFMat Φ)
end FullRankSolve

/-- Column-wise identity linking `multigroupLossOp` of `fvMaterialPairMatrix` to
`fvDiffusionMatrix`. -/
theorem multigroupLossOp_fvMaterialPair_col_apply {Nm : ℕ}
    (dr : ℝ) (V : Fin Nx → ℝ) (S : Fin (Nx + 1) → ℝ)
    {ρ : Fin Nx → Fin Nm → ℝ} (hρ : IsPureCellIndicator ρ)
    {coeff : Fin G → Fin Nm → ℝ} (hcoeff : ∀ g ℓ, 0 < coeff g ℓ)
    (sigmaMat : Fin Nm → Matrix (Fin G) (Fin G) ℝ)
    (Φ : Matrix (Fin Nx) (Fin G) ℝ) (j : Fin Nx) (g : Fin G) :
    multigroupLossOp
      (fun p : Fin Nm × Fin Nm ↦ fvMaterialPairMatrix dr V S ρ p.1 p.2)
      (fun p : Fin Nm × Fin Nm ↦
        Matrix.diagonal (fun g' ↦ coeff g' p.1 * coeff g' p.2 / (coeff g' p.1 + coeff g' p.2)))
      (fun ℓ : Fin Nm ↦ Matrix.diagonal (fun i ↦ ρ i ℓ))
      sigmaMat Φ j g =
      -(fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ (coeff g) S) *ᵥ fun i ↦ Φ i g) j +
        ∑ ℓ : Fin Nm, ρ j ℓ * (Φ * sigmaMat ℓ) j g := by
  have hrhs : (fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ (coeff g) S) *ᵥ fun i ↦ Φ i g) j =
      ∑ p : Fin Nm × Fin Nm, (coeff g p.1 * coeff g p.2 / (coeff g p.1 + coeff g p.2)) *
        (fvMaterialPairMatrix dr V S ρ p.1 p.2 * Φ) j g := by
    rw [fvDiffusionMatrix_eq_sum_fvMaterialPairMatrix dr V S hρ (hcoeff g)]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff :
      -(∑ p : Fin Nm × Fin Nm, fvMaterialPairMatrix dr V S ρ p.1 p.2 * Φ *
          Matrix.diagonal
            (fun g' ↦ coeff g' p.1 * coeff g' p.2 / (coeff g' p.1 + coeff g' p.2))) j g =
        -(fvDiffusionMatrix dr V (fvInterfaceHarmonicDS ρ (coeff g) S) *ᵥ fun i ↦ Φ i g) j := by
    rw [hrhs, Matrix.sum_apply]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  rw [multigroupLossOp_apply, Matrix.add_apply, Matrix.neg_apply, hdiff]
  congr 1; simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Matrix.mul_assoc, Matrix.diagonal_mul]

/-- Entrywise nonnegativity of `L⁻¹ * F` for monotone `L` and nonnegative `F`. -/
theorem isEntrywiseNonneg_inv_mul_of_isMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L F : Matrix ι ι ℝ} (hL : L.IsMonotone) (hF : F.IsEntrywiseNonneg) :
    (L⁻¹ * F).IsEntrywiseNonneg :=
  (Matrix.isEntrywiseNonneg_iff.mpr hL.inv_isEntrywiseNonneg).mul hF
end FullRankSystem

section PowerIteration
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section PowerDefs
variable (T : Matrix ι ι ℝ) (φ₀ : ι → ℝ)

/-- Normalized inverse-power vector iterate `‖T^n φ₀‖₂⁻¹ • (T^n φ₀)`. -/
noncomputable def normInvPowerVec (n : ℕ) : ι → ℝ :=
  (‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖)⁻¹ • ((T ^ n) *ᵥ φ₀)
theorem normInvPowerVec_def (n : ℕ) :
    normInvPowerVec T φ₀ n = (‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖)⁻¹ • ((T ^ n) *ᵥ φ₀) := rfl
@[simp, grind =] theorem normInvPowerVec_apply (n : ℕ) (i : ι) :
    normInvPowerVec T φ₀ n i = (‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖)⁻¹ * ((T ^ n) *ᵥ φ₀) i := rfl

/-- Inverse-power eigenvalue estimate `‖T^(n+1) φ₀‖₂ / ‖T^n φ₀‖₂`. -/
noncomputable def normInvPowerIter (n : ℕ) : ℝ :=
  ‖WithLp.toLp 2 ((T ^ (n + 1)) *ᵥ φ₀)‖ / ‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖
theorem normInvPowerIter_def (n : ℕ) : normInvPowerIter T φ₀ n =
    ‖WithLp.toLp 2 ((T ^ (n + 1)) *ᵥ φ₀)‖ / ‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖ := rfl
@[simp, grind =] theorem normInvPowerIter_eq (n : ℕ) : normInvPowerIter T φ₀ n =
    ‖WithLp.toLp 2 ((T ^ (n + 1)) *ᵥ φ₀)‖ / ‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖ := rfl
end PowerDefs

private lemma pow_mulVec_pos_of_isIrreducible
    {T : Matrix ι ι ℝ} (hT : T.IsIrreducible) {φ₀ : ι → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) :
    ∀ n i, 0 < ((T ^ n) *ᵥ φ₀) i := by
  obtain ⟨r, hr, v, hv, hTv⟩ := hT.exists_mulVec_eq_smul
  have hrow (i : ι) : ∃ j : ι, 0 < T i j := by
    have hpos : 0 < ∑ j : ι, T i j * v j := by
      rw [show ∑ j : ι, T i j * v j = r * v i from congrFun hTv i]; exact mul_pos hr (hv i)
    obtain ⟨j, _, hj⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun j _ ↦ mul_nonneg (hT.nonneg i j) (hv j).le).mp hpos
    exact ⟨j, pos_of_mul_pos_left hj (hv j).le⟩
  intro n; induction n with
  | zero => intro i; simpa using hφ₀ i
  | succ n ih =>
    intro i; rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    obtain ⟨j, hj⟩ := hrow i
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hT.nonneg i k) (ih k).le)
      ⟨j, Finset.mem_univ j, mul_pos hj (ih j)⟩

omit [DecidableEq ι] in
private lemma norm_toLp_pos_of_pos [Nonempty ι] {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    0 < ‖WithLp.toLp 2 u‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [norm_pos_iff]; intro h0; exact (hu i₀).ne' (congrFun (congrArg WithLp.ofLp h0) i₀)

private lemma pow_inv_perron_mulVec_eq {T : Matrix ι ι ℝ} (hr : 0 < T.perronRoot)
    (φ₀ : ι → ℝ) (n : ℕ) :
    (T ^ n) *ᵥ φ₀ = (T.perronRoot ^ n) • ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀) := by
  rw [smul_pow, inv_pow, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hr.ne'),
    one_smul]

private lemma tendsto_scaled_pow_mulVec [Nonempty ι] {T : Matrix ι ι ℝ} (hT : T.IsPrimitive)
    {φ₀ : ι → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) :
    ∃ r > 0, ∃ v₀ w₀ : ι → ℝ, r = T.perronRoot ∧ (∀ i, 0 < v₀ i) ∧ (∀ i, 0 < w₀ i) ∧
      T *ᵥ v₀ = r • v₀ ∧ 0 < w₀ ⬝ᵥ φ₀ ∧
      Tendsto (fun n ↦ (((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀) atTop (𝓝 ((w₀ ⬝ᵥ φ₀) • v₀)) ∧
      Tendsto (fun n ↦ ‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀)‖) atTop
        (𝓝 ‖WithLp.toLp 2 ((w₀ ⬝ᵥ φ₀) • v₀)‖) := by
  have hirr := hT.isIrreducible
  obtain ⟨r, hr, hr_eq, v₀, w₀, hv₀, hw₀, hTv₀, hTw₀, hwv₀⟩ :=
    hirr.exists_normalized_perron_eigenvectors
  have hP := (hirr.vecMulVec_eq_perronProjection hv₀ hw₀ hTv₀ hTw₀ hwv₀).symm
  have hlim_u : Tendsto (fun n ↦ (((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀) atTop
      (𝓝 ((w₀ ⬝ᵥ φ₀) • v₀)) := by
    simpa only [Function.comp_def, id_eq, Matrix.vecMulVec_mulVec, op_smul_eq_smul] using
      (continuous_id.matrix_mulVec (continuous_const (y := φ₀))).tendsto
        (Matrix.vecMulVec v₀ w₀) |>.comp (hP ▸ hT.tendsto_pow_perronRoot_inv_smul)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨r, hr, v₀, w₀, hr_eq, hv₀, hw₀, hTv₀,
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw₀ i).le (hφ₀ i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw₀ i₀) (hφ₀ i₀)⟩, hlim_u,
    ((continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))).tendsto _).comp hlim_u⟩

/-- Two-step normalization recurrence linking `normInvPowerVec` and `normInvPowerIter`. -/
theorem normInvPowerStep_recurrence [Nonempty ι]
    {T : Matrix ι ι ℝ} (hT : T.IsPrimitive) {φ₀ : ι → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) (n : ℕ) :
    let φtilde := T *ᵥ normInvPowerVec T φ₀ n
    let kNext := ‖WithLp.toLp 2 φtilde‖
    0 < kNext ∧ kNext = normInvPowerIter T φ₀ n ∧
      kNext⁻¹ • φtilde = normInvPowerVec T φ₀ (n + 1) := by
  intro φtilde kNext
  have hpos_n := norm_toLp_pos_of_pos (pow_mulVec_pos_of_isIrreducible hT.isIrreducible hφ₀ n)
  have hpos_n1 :=
    norm_toLp_pos_of_pos (pow_mulVec_pos_of_isIrreducible hT.isIrreducible hφ₀ (n + 1))
  have hφt : φtilde = (‖WithLp.toLp 2 ((T ^ n) *ᵥ φ₀)‖)⁻¹ • ((T ^ (n + 1)) *ᵥ φ₀) := by
    simp only [φtilde, normInvPowerVec_def, Matrix.mulVec_smul, pow_succ', Matrix.mulVec_mulVec]
  have hkNext : kNext = normInvPowerIter T φ₀ n := by
    simp only [kNext, hφt, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos_n), normInvPowerIter_eq, inv_mul_eq_div]
  refine ⟨hkNext ▸ div_pos hpos_n1 hpos_n, hkNext, ?_⟩
  rw [hkNext, normInvPowerIter_eq, hφt, smul_smul, normInvPowerVec_def]
  congr 1; field_simp [hpos_n.ne', hpos_n1.ne']

/-- Convergence of `normInvPowerVec T φ₀` to `(‖v‖₂)⁻¹ • v` for any positive Perron
eigenvector `v` of a primitive matrix `T`. -/
theorem tendsto_normInvPowerVec_of_isPrimitive_of_mulVec_eq [Nonempty ι]
    {T : Matrix ι ι ℝ} (hT : T.IsPrimitive) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hTv : T *ᵥ v = T.perronRoot • v) {φ₀ : ι → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) :
    Tendsto (normInvPowerVec T φ₀) atTop (𝓝 ((‖WithLp.toLp 2 v‖)⁻¹ • v)) := by
  obtain ⟨r, hr, v₀, w₀, hr_eq, hv₀, _, hTv₀, hwf_pos, hlim_u, hlim_norm⟩ :=
    tendsto_scaled_pow_mulVec hT hφ₀
  have hr_pos : 0 < T.perronRoot := hr_eq ▸ hr; obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨d, hd_pos, hvd⟩ := hT.isIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul hv hTv
    (fun i ↦ (hv₀ i).le) (fun h0 ↦ (hv₀ i₀).ne' (congrFun h0 i₀)) (hr_eq ▸ hTv₀)
  have hu_eq (n : ℕ) : normInvPowerVec T φ₀ n =
      (‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀)‖)⁻¹ •
        ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀) := by
    rw [normInvPowerVec_def, pow_inv_perron_mulVec_eq hr_pos φ₀ n, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (pow_pos hr_pos n), smul_smul]; congr 1
    by_cases hnz : ‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀)‖ = 0
    · simp [hnz]
    · field_simp [pow_ne_zero n hr_pos.ne', hnz]
  rw [show normInvPowerVec T φ₀ = fun n ↦ normInvPowerVec T φ₀ n from rfl]; simp_rw [hu_eq]
  have hlim_inv := hlim_norm.inv₀ (norm_toLp_pos_of_pos fun i ↦ mul_pos hwf_pos (hv₀ i)).ne'
  have htarget : (‖WithLp.toLp 2 ((w₀ ⬝ᵥ φ₀) • v₀)‖)⁻¹ • ((w₀ ⬝ᵥ φ₀) • v₀) =
      (‖WithLp.toLp 2 v‖)⁻¹ • v := by
    rw [hvd, WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hwf_pos, abs_of_pos hd_pos, smul_smul, smul_smul]
    congr 1; field_simp [hwf_pos.ne', hd_pos.ne', (norm_toLp_pos_of_pos hv).ne']
  exact htarget ▸ hlim_inv.smul hlim_u

/-- **Inverse power method convergence theorem**: for primitive `T` and positive `φ₀`,
`normInvPowerVec` converges to the unit Perron eigenvector, `normInvPowerIter` converges to
`T.perronRoot`, and `|k_{n+1} - k_n| → 0`. -/
theorem tendsto_invPower_of_isPrimitive [Nonempty ι]
    {T : Matrix ι ι ℝ} (hT : T.IsPrimitive) {φ₀ : ι → ℝ} (hφ₀ : ∀ i, 0 < φ₀ i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ T *ᵥ v = T.perronRoot • v ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
      Tendsto (normInvPowerVec T φ₀) atTop (𝓝 v) ∧
      Tendsto (normInvPowerIter T φ₀) atTop (𝓝 T.perronRoot) ∧
      Tendsto (fun n ↦ |normInvPowerIter T φ₀ (n + 1) - normInvPowerIter T φ₀ n|)
        atTop (𝓝 0) ∧
      ∀ tol : ℝ, 0 < tol →
        ∃ N : ℕ, ∀ n ≥ N, |normInvPowerIter T φ₀ (n + 1) - normInvPowerIter T φ₀ n| < tol := by
  obtain ⟨r, hr, v₀, w₀, hr_eq, hv₀, _, hTv₀, hwf_pos, _, hlim_norm⟩ :=
    tendsto_scaled_pow_mulVec hT hφ₀
  have hr_pos : 0 < T.perronRoot := hr_eq ▸ hr
  have hv₀_norm_pos := norm_toLp_pos_of_pos hv₀; let v : ι → ℝ := (‖WithLp.toLp 2 v₀‖)⁻¹ • v₀
  have hc_ne : ‖WithLp.toLp 2 ((w₀ ⬝ᵥ φ₀) • v₀)‖ ≠ 0 :=
    (norm_toLp_pos_of_pos fun i ↦ mul_pos hwf_pos (hv₀ i)).ne'
  have hk_eq (n : ℕ) : normInvPowerIter T φ₀ n = T.perronRoot *
      (‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ (n + 1)) *ᵥ φ₀)‖ /
        ‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀)‖) := by
    have hpow (k : ℕ) : ‖WithLp.toLp 2 ((T ^ k) *ᵥ φ₀)‖ =
        T.perronRoot ^ k * ‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ k) *ᵥ φ₀)‖ := by
      rw [pow_inv_perron_mulVec_eq hr_pos φ₀ k, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (pow_pos hr_pos k)]
    rw [normInvPowerIter_eq, hpow (n + 1), hpow n, pow_succ']
    have hnz : ‖WithLp.toLp 2 ((((T.perronRoot)⁻¹ • T) ^ n) *ᵥ φ₀)‖ ≠ 0 := fun h0 ↦
      (norm_toLp_pos_of_pos (pow_mulVec_pos_of_isIrreducible hT.isIrreducible hφ₀ n)).ne'
        (by rw [hpow n, h0, mul_zero])
    field_simp [pow_ne_zero n hr_pos.ne', hnz]
  have hk_lim : Tendsto (normInvPowerIter T φ₀) atTop (𝓝 T.perronRoot) := by
    rw [show normInvPowerIter T φ₀ = fun n ↦ normInvPowerIter T φ₀ n from rfl]; simp_rw [hk_eq]
    simpa only [Pi.div_apply, div_self hc_ne, mul_one] using
      (tendsto_const_nhds (x := T.perronRoot)).mul
        (((tendsto_add_atTop_iff_nat 1).mpr hlim_norm).div hlim_norm hc_ne)
  have hdiff_lim :
      Tendsto (fun n ↦ |normInvPowerIter T φ₀ (n + 1) - normInvPowerIter T φ₀ n|) atTop (𝓝 0) := by
    simpa [sub_self, abs_zero] using (((tendsto_add_atTop_iff_nat 1).mpr hk_lim).sub hk_lim).abs
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    change ‖(‖WithLp.toLp 2 v₀‖)⁻¹ • WithLp.toLp 2 v₀‖ = 1; rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv₀_norm_pos), inv_mul_cancel₀ hv₀_norm_pos.ne']
  exact ⟨v, fun i ↦ mul_pos (inv_pos.mpr hv₀_norm_pos) (hv₀ i),
    by dsimp only [v]; rw [Matrix.mulVec_smul, hTv₀, ← hr_eq, smul_comm], hv_norm,
    tendsto_normInvPowerVec_of_isPrimitive_of_mulVec_eq hT hv₀ (hr_eq ▸ hTv₀) hφ₀,
    hk_lim, hdiff_lim, fun tol htol ↦ Filter.eventually_atTop.mp (hdiff_lim (Iio_mem_nhds htol))⟩

/-- End-to-end non-vacuity witness on a `2`-cell × `2`-group fissile reactor: pure-material FV
diffusion is Stieltjes/monotone, the Kronecker loss matrix `L` is positive definite and Stieltjes,
and the inverse-power operator `T = L⁻¹ * (F_matᵀ ⊗ₖ 1)` is primitive and convergent. -/
theorem exists_fissile_twoByTwo_witness :
    let ρ : Fin 2 → Fin 2 → ℝ := fun j ℓ ↦ if j = ℓ then 1 else 0; let V : Fin 2 → ℝ := fun _ ↦ 1
    let S : Fin 3 → ℝ := ![0, 1, 1]; let edgeDS := fvInterfaceHarmonicDS ρ (fun _ ↦ 1) S
    let Ddiff := fvDiffusionMatrix 1 V edgeDS
    let Dmat : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Ddiff
    let Mmat : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ρMat : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let sigmaMat : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![2, -1], ![-1, 2]]
    let Fmat := fissionProdMat ![1, 1] 1 ![1, 1]
    let L := fullRankKronecker Dmat Mmat ρMat sigmaMat
    let T := L⁻¹ * Matrix.kroneckerMap (· * ·) Fmatᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    IsPureCellIndicator ρ ∧ (-Ddiff).IsStieltjes ∧ L.PosDef ∧ L.IsStieltjes ∧ T.IsPrimitive ∧
      ∃ v : Fin 2 × Fin 2 → ℝ, (∀ a, 0 < v a) ∧ T *ᵥ v = T.perronRoot • v ∧
        Tendsto (normInvPowerVec T (fun _ ↦ 1)) atTop (𝓝 v) ∧
        Tendsto (normInvPowerIter T (fun _ ↦ 1)) atTop (𝓝 T.perronRoot) := by
  intro ρ V S edgeDS Ddiff Dmat Mmat ρMat sigmaMat Fmat L T
  have hρ : IsPureCellIndicator ρ := fun j ↦ ⟨j, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    fun _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h'.symm).elim⟩
  have hDS : ∀ e : Fin 3, edgeDS e = S e := fun e ↦ by
    have hD (j : Fin 2) : materialCoeffExpansion ρ (fun _ ↦ 1) j = 1 := by
      simp [materialCoeffExpansion_apply, ρ]
    change fvInterfaceHarmonicDS ρ (fun _ ↦ 1) S e = S e
    rw [fvInterfaceHarmonicDS_apply (by decide), interfaceHarmonicCoeff_apply, hD, hD,
      NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_self one_ne_zero, one_mul]
  have hD_st : (-Ddiff).IsStieltjes := by
    simpa [Ddiff, V, Matrix.diagonal_one] using isStieltjes_neg_diagonal_mul_fvDiffusionMatrix
      (dr := 1) one_pos (V := V) (fun _ ↦ one_pos) (edgeDS := edgeDS)
      (by rw [hDS]; norm_num [S]) (fun e ↦ by fin_cases e <;> rw [hDS] <;> norm_num [S])
  have hS_psd : (sigmaMat ()).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaMat], fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sigmaMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hL_pd : L.PosDef := posDef_fullRankKronecker_of_posSemidef (fun _ ↦ hD_st.posDef.posSemidef)
    (fun _ ↦ Matrix.PosDef.one.posSemidef) (fun _ ↦ Matrix.PosDef.one.posSemidef)
    (fun _ ↦ hS_psd) (Or.inl ⟨(), hD_st.posDef, Matrix.PosDef.one⟩)
  have hL_apply (x y : Fin 2 × Fin 2) : L x y = (if x.1 = y.1 then (-Ddiff) x.2 y.2 else 0) +
      (if x.2 = y.2 then sigmaMat () x.1 y.1 else 0) := by
    have hSsym : sigmaMat () y.1 x.1 = sigmaMat () x.1 y.1 := by
      rcases x with ⟨x1, _⟩; rcases y with ⟨y1, _⟩
      fin_cases x1 <;> fin_cases y1 <;> simp [sigmaMat]
    simp only [L, fullRankKronecker_apply, Fintype.sum_unique, Dmat, Mmat, ρMat, Matrix.one_apply,
      hSsym, Matrix.neg_apply]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, eq_comm (a := y.1)]
  have hS_off : ∀ i j : Fin 2, i ≠ j → sigmaMat () i j = -1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [sigmaMat]
  have hL_Z : L.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro a b hab; rw [hL_apply]
    by_cases h1 : a.1 = b.1
    · simpa [h1, show a.2 ≠ b.2 from fun h2 ↦ hab (Prod.ext h1 h2)] using
        hD_st.isZMatrix.offDiag_nonpos fun h2 ↦ hab (Prod.ext h1 h2)
    · by_cases h2 : a.2 = b.2 <;> simp [h1, h2, hS_off]
  have hL_st : L.IsStieltjes := Matrix.isStieltjes_iff_posDef.mpr ⟨hL_Z, hL_pd⟩
  have hL_mono : L.IsMonotone := hL_st.isMonotone
  have hLinv_pos : ∀ a b : Fin 2 × Fin 2, 0 < L⁻¹ a b := fun a b ↦ by
    let u : Fin 2 × Fin 2 → ℝ := fun x ↦ L⁻¹ x b
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ hL_mono.inv_apply_nonneg x b
    have hLu : L *ᵥ u = Pi.single b 1 := by
      have hm := Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_mono.isUnit)
      ext x; simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
        Pi.single_apply, eq_comm] using congr_fun₂ hm x b
    have hadj : ∀ x y : Fin 2 × Fin 2, ((x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)) →
        L x y = -1 := fun x y hxy ↦ by
      rw [hL_apply]; rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hS_off x.1 y.1 h1]
      · have hd : (-Ddiff) x.2 y.2 = -1 := by
          rcases x with ⟨_, x2⟩; rcases y with ⟨_, y2⟩
          fin_cases x2 <;> fin_cases y2 <;> simp_all [Ddiff, fvDiffusionMatrix_apply, V, S]
        simp [h1, h2, hd]
    have hzero_prop : ∀ x : Fin 2 × Fin 2, u x = 0 → x ≠ b ∧ ∀ y : Fin 2 × Fin 2,
        ((x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)) → u y = 0 := fun x hx0 ↦ by
      have hle0 : (L *ᵥ u) x ≤ 0 := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          hx0, mul_zero, zero_add]
        exact Finset.sum_nonpos fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg
          (hL_Z.offDiag_nonpos (Finset.mem_erase.mp hy).1.symm) (hu_nn y)
      have hne : x ≠ b := fun hxb ↦ by subst hxb; rw [hLu] at hle0; simp at hle0; linarith
      have hsum0 : ∑ y ∈ Finset.univ.erase x, (-L x y) * u y = 0 := by
        have h0 := congrFun hLu x
        rw [Pi.single_eq_of_ne hne, Matrix.mulVec, dotProduct,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx0, mul_zero, zero_add] at h0
        simp [Finset.sum_neg_distrib, h0]
      refine ⟨hne, fun y hy ↦ ?_⟩
      have hyne : y ≠ x := by rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> intro heq <;> simp_all
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦ mul_nonneg
        (neg_nonneg.mpr (hL_Z.offDiag_nonpos (Finset.mem_erase.mp hz).1.symm)) (hu_nn z)).mp
        hsum0 y (Finset.mem_erase.mpr ⟨hyne, Finset.mem_univ y⟩)
      rw [hadj x y hy] at hterm; norm_num at hterm; exact hterm
    refine lt_of_le_of_ne (hu_nn a) fun ha0 ↦ ?_
    rcases a with ⟨a1', a2'⟩; rcases b with ⟨b1', b2'⟩
    have ha := hzero_prop (a1', a2') ha0.symm
    have hf1 : a1' ≠ 1 - a1' := by fin_cases a1' <;> decide
    have hf2 : a2' ≠ 1 - a2' := by fin_cases a2' <;> decide
    have ha1 := hzero_prop (1 - a1', a2') (ha.2 _ (Or.inl ⟨hf1, rfl⟩))
    have ha2 := hzero_prop (a1', 1 - a2') (ha.2 _ (Or.inr ⟨rfl, hf2⟩))
    have ha12 := hzero_prop (1 - a1', 1 - a2') (ha1.2 _ (Or.inr ⟨rfl, hf2⟩))
    fin_cases a1' <;> fin_cases a2' <;> fin_cases b1' <;> fin_cases b2' <;>
      first | exact ha.1 rfl | exact ha1.1 rfl | exact ha2.1 rfl | exact ha12.1 rfl
  have hT_pos : ∀ a c : Fin 2 × Fin 2, 0 < T a c := fun a ⟨c1, c2⟩ ↦ by
    simp only [T, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    have hrow (g' : Fin 2) : ∑ j' : Fin 2, L⁻¹ a (g', j') *
        (Fmat c1 g' * if j' = c2 then (1 : ℝ) else 0) = L⁻¹ a (g', c2) := by
      rw [Finset.sum_eq_single c2 (fun _ _ hj' ↦ by simp [hj'])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      have hc1 : Fmat c1 g' = 1 := by fin_cases g' <;> fin_cases c1 <;> simp [Fmat]
      simp [hc1]
    simp_rw [hrow, Fin.sum_univ_two]; exact add_pos (hLinv_pos a (0, c2)) (hLinv_pos a (1, c2))
  have hT_prim : T.IsPrimitive :=
    ⟨fun a c ↦ (hT_pos a c).le, ⟨1, one_pos, fun a c ↦ by simpa using hT_pos a c⟩⟩
  obtain ⟨v, hv, hTv, _, hv_lim, hk_lim, _, _⟩ :=
    tendsto_invPower_of_isPrimitive hT_prim (fun _ ↦ one_pos)
  exact ⟨hρ, hD_st, hL_pd, hL_st, hT_prim, ⟨v, hv, hTv, hv_lim, hk_lim⟩⟩
end PowerIteration
end MultigroupMatrix
end Papers.arxiv_2409_14938
