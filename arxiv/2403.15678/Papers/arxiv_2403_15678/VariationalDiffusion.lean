module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Two-Material Variational Thermal Diffusion and Finite-Element Galerkin Compliance

Variational formulation and Céa–Malanowski compliance monotonicity for the two-material heat
diffusion transmission problem in Section 4.3 (`\label{eq:weakdiffusion}`) of `arXiv:2403.15678v1`
(citing Jean Céa and Kazimierz Malanowski, 1970, and Michel C. Delfour and Jean-Paul Zolésio,
*Shapes and Geometries*, SIAM, 2011), formalized in Lean under standard Lean axioms:

1. **Material design and volume**: affine mixture conductivity $k_1 \theta + k_2 (1 - \theta)$ with
   uniform ellipticity and monotonicity bounds, piecewise-constant finite-element design fields, and
   the linear first-material volume functional $V(\theta) = \int_\Omega \theta$.
2. **Variational diffusion on $H_0^1(\Omega)$ and Galerkin subspaces**: isotropic tensor
   `ThermalDesign.twoMaterialMatrix`, unconditional Poincaré–Lax–Milgram coercivity and unique weak
   solvability on bounded open domains via `TauCeti.W1p0 volume Omega 2` and
   `TauCeti.PDE.IsWeakSolutionDirichlet`, thermal compliance $E(\theta)$, Céa–Malanowski compliance
   monotonicity, and finite-element Galerkin subspace specialization $V \le H_0^1(\Omega)$.

## Main declarations

* `ThermalDesign.twoMaterialConductivity`, `ThermalDesign.feDesignField`,
  `ThermalDesign.materialVolume`, `ThermalDesign.materialVolume_feDesignField`.
* `ThermalDesign.twoMaterialMatrix`, `ThermalDesign.uniformlyEllipticOn_twoMaterialMatrix`,
  `ThermalDesign.isCoercive_twoMaterial_of_isBounded`,
  `ThermalDesign.existsUnique_twoMaterialWeakSol`, `ThermalDesign.twoMaterialWeakSol`,
  `ThermalDesign.thermalCompliance`, `ThermalDesign.thermalCompliance_anti`.
* `ThermalDesign.twoMaterialFormFE`, `ThermalDesign.isCoercive_twoMaterialFormFE`,
  `ThermalDesign.twoMaterialWeakSolFE`, `ThermalDesign.existsUnique_twoMaterialWeakSolFE`,
  `ThermalDesign.thermalComplianceFE`, `ThermalDesign.thermalComplianceFE_anti`.

## Source correspondence

* Section 4.3 (`\label{eq:weakdiffusion}`, `draft.tex:540-564` of `arXiv:2403.15678v1`):
  `ThermalDesign.twoMaterialConductivity`, `ThermalDesign.feDesignField`,
  `ThermalDesign.materialVolume`, `ThermalDesign.materialVolume_feDesignField`,
  `ThermalDesign.twoMaterialMatrix`, `ThermalDesign.uniformlyEllipticOn_twoMaterialMatrix`,
  `ThermalDesign.energyFormH1_twoMaterialMatrix_eq_setIntegral`,
  `ThermalDesign.isWeakSolutionDirichlet_twoMaterialMatrix_iff`,
  `ThermalDesign.isCoercive_twoMaterial_of_isBounded`,
  `ThermalDesign.existsUnique_twoMaterialWeakSol`, `ThermalDesign.twoMaterialWeakSol`,
  `ThermalDesign.thermalCompliance`, `ThermalDesign.thermalCompliance_anti`,
  `ThermalDesign.twoMaterialFormFE`, `ThermalDesign.existsUnique_twoMaterialWeakSolFE`,
  `ThermalDesign.thermalComplianceFE`, `ThermalDesign.thermalComplianceFE_anti`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_15678
namespace ThermalDesign

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix Function Topology
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Two-Material Conductivity, FE Design Field, and Material Volume -/

section MaterialDesign
variable {α : Type*}
/-- Affine two-material conductivity `k₁ * θ x + k₂ * (1 - θ x)`. -/
def twoMaterialConductivity (k₁ k₂ : ℝ) (θ : α → ℝ) (x : α) : ℝ := k₁ * θ x + k₂ * (1 - θ x)
@[grind =] theorem twoMaterialConductivity_def (k₁ k₂ : ℝ) (θ : α → ℝ) (x : α) :
    twoMaterialConductivity k₁ k₂ θ x = k₁ * θ x + k₂ * (1 - θ x) := rfl
@[simp, grind =] theorem twoMaterialConductivity_zero (k₁ k₂ : ℝ) {θ : α → ℝ} {x : α}
    (h : θ x = 0) : twoMaterialConductivity k₁ k₂ θ x = k₂ := by simp [twoMaterialConductivity, h]
@[simp, grind =] theorem twoMaterialConductivity_one (k₁ k₂ : ℝ) {θ : α → ℝ} {x : α}
    (h : θ x = 1) : twoMaterialConductivity k₁ k₂ θ x = k₁ := by simp [twoMaterialConductivity, h]
/-- Lower ellipticity bound `min k₁ k₂ ≤ twoMaterialConductivity k₁ k₂ θ x` for `θ x ∈ [0, 1]`. -/
theorem min_le_twoMaterialConductivity {k₁ k₂ : ℝ} {θ : α → ℝ} {x : α} (hx : θ x ∈ Icc 0 1) :
    min k₁ k₂ ≤ twoMaterialConductivity k₁ k₂ θ x := by
  rw [twoMaterialConductivity_def]; linarith [mul_le_mul_of_nonneg_right (min_le_left k₁ k₂) hx.1,
    mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) (sub_nonneg.mpr hx.2)]
/-- Upper bound `twoMaterialConductivity k₁ k₂ θ x ≤ max k₁ k₂` for `θ x ∈ [0, 1]`. -/
theorem twoMaterialConductivity_le_max {k₁ k₂ : ℝ} {θ : α → ℝ} {x : α} (hx : θ x ∈ Icc 0 1) :
    twoMaterialConductivity k₁ k₂ θ x ≤ max k₁ k₂ := by
  rw [twoMaterialConductivity_def]; linarith [mul_le_mul_of_nonneg_right (le_max_left k₁ k₂) hx.1,
    mul_le_mul_of_nonneg_right (le_max_right k₁ k₂) (sub_nonneg.mpr hx.2)]
/-- Pointwise monotonicity of `twoMaterialConductivity` in `θ` when `k₂ ≤ k₁`. -/
theorem twoMaterialConductivity_mono {k₁ k₂ : ℝ} (hk : k₂ ≤ k₁) {θ₁ θ₂ : α → ℝ} {x : α}
    (hx : θ₁ x ≤ θ₂ x) :
    twoMaterialConductivity k₁ k₂ θ₁ x ≤ twoMaterialConductivity k₁ k₂ θ₂ x := by
  rw [twoMaterialConductivity_def, twoMaterialConductivity_def]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx)]
/-- Piecewise-constant finite-element design field on element subdomains `elemSet`. -/
def feDesignField {D : ℕ} (elemSet : Fin D → Set α) (θ : Fin D → ℝ) (x : α) : ℝ :=
  ∑ i : Fin D, Set.indicator (elemSet i) (fun _ ↦ θ i) x
@[grind =] theorem feDesignField_def {D : ℕ} (elemSet : Fin D → Set α) (θ : Fin D → ℝ) (x : α) :
    feDesignField elemSet θ x = ∑ i : Fin D, Set.indicator (elemSet i) (fun _ ↦ θ i) x := rfl
/-- Evaluation of `feDesignField` on element `i` of a pairwise-disjoint family. -/
theorem feDesignField_of_mem {D : ℕ} {elemSet : Fin D → Set α}
    (hDisj : Pairwise (Disjoint on elemSet)) (θ : Fin D → ℝ) {i : Fin D} {x : α}
    (hx : x ∈ elemSet i) : feDesignField elemSet θ x = θ i := by
  rw [feDesignField_def, Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hji; simp [show x ∉ elemSet j from fun hxj ↦ (hDisj hji).le_bot ⟨hxj, hx⟩]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
/-- Evaluation of `feDesignField` outside all element sets. -/
theorem feDesignField_of_notMem {D : ℕ} (elemSet : Fin D → Set α) (θ : Fin D → ℝ) {x : α}
    (hx : ∀ i, x ∉ elemSet i) : feDesignField elemSet θ x = 0 := by
  rw [feDesignField_def]; exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _
/-- Range bound `feDesignField elemSet θ x ∈ [0, 1]` for pairwise-disjoint elements. -/
theorem feDesignField_mem_Icc {D : ℕ} {elemSet : Fin D → Set α}
    (hDisj : Pairwise (Disjoint on elemSet)) {θ : Fin D → ℝ} (hθ : ∀ i, θ i ∈ Icc 0 1) (x : α) :
    feDesignField elemSet θ x ∈ Icc 0 1 := by
  by_cases hx : ∃ i, x ∈ elemSet i
  · obtain ⟨i, hi⟩ := hx; rw [feDesignField_of_mem hDisj θ hi]; exact hθ i
  · push Not at hx; rw [feDesignField_of_notMem elemSet θ hx]; exact ⟨le_rfl, zero_le_one⟩
/-- Measurability of `feDesignField` for measurable element subdomains. -/
theorem feDesignField_measurable [MeasurableSpace α] {D : ℕ} {elemSet : Fin D → Set α}
    (hMeas : ∀ i, MeasurableSet (elemSet i)) (θ : Fin D → ℝ) :
    Measurable (feDesignField elemSet θ) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hMeas i)
/-- Total volume `∫ x in Ω, θ x ∂μ` of the first material over `Ω`. -/
def materialVolume [MeasurableSpace α] (μ : Measure α) (Ω : Set α) (θ : α → ℝ) : ℝ :=
  ∫ x in Ω, θ x ∂μ
@[grind =] theorem materialVolume_def [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (θ : α → ℝ) : materialVolume μ Ω θ = ∫ x in Ω, θ x ∂μ := rfl
/-- Linearity of `materialVolume` on a pairwise-disjoint measurable finite-measure partition. -/
theorem materialVolume_feDesignField [MeasurableSpace α] {μ : Measure α} {Ω : Set α} {D : ℕ}
    {elemSet : Fin D → Set α} (hDisj : Pairwise (Disjoint on elemSet)) (hCover : ⋃ i, elemSet i = Ω)
    (hMeas : ∀ i, MeasurableSet (elemSet i)) (hFin : ∀ i, μ (elemSet i) ≠ ⊤) (θ : Fin D → ℝ) :
    materialVolume μ Ω (feDesignField elemSet θ) = ∑ i : Fin D, μ.real (elemSet i) * θ i := by
  rw [materialVolume_def, ← hCover, show ⋃ i, elemSet i = ⋃ i ∈ Finset.univ, elemSet i by simp,
    integral_biUnion_finset Finset.univ (fun i _ ↦ hMeas i) (fun _ _ _ _ hij ↦ hDisj hij) fun i _ ↦
      (integrableOn_const (hFin i)).congr_fun
        (fun _ hx ↦ (feDesignField_of_mem hDisj θ hx).symm) (hMeas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_fun (hMeas i) fun _ hx ↦ feDesignField_of_mem hDisj θ hx,
    setIntegral_const, smul_eq_mul]
end MaterialDesign

/-! ### 2. Variational Diffusion on `H¹₀(Ω)` and Galerkin FE Subspaces -/

/-- Ambient Euclidean space `ℝ^{n+1}` for `(n + 1)`-dimensional thermal domains. -/
abbrev DomainSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

section VariationalDiffusion
variable {n : ℕ} {Omega : Opens (DomainSpace n)}
/-- Isotropic two-material conductivity tensor `(k₁ θ(x) + k₂ (1 - θ(x))) I` on `ℝ^{n+1}`. -/
def twoMaterialMatrix (n : ℕ) (k₁ k₂ : ℝ) (θ : DomainSpace n → ℝ) (x : DomainSpace n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := twoMaterialConductivity k₁ k₂ θ x • 1
@[grind =] theorem twoMaterialMatrix_def (n : ℕ) (k₁ k₂ : ℝ) (θ : DomainSpace n → ℝ)
    (x : DomainSpace n) :
    twoMaterialMatrix n k₁ k₂ θ x = twoMaterialConductivity k₁ k₂ θ x • 1 := rfl
/-- Uniform ellipticity of `twoMaterialMatrix` with constants `min k₁ k₂` and `max k₁ k₂`. -/
theorem uniformlyEllipticOn_twoMaterialMatrix {S : Set (DomainSpace n)} {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) {θ : DomainSpace n → ℝ} (hθb : ∀ x ∈ S, θ x ∈ Icc 0 1) :
    UniformlyEllipticOn S (twoMaterialMatrix n k₁ k₂ θ) (min k₁ k₂) (max k₁ k₂) :=
  uniformlyEllipticOn_smul_one S (twoMaterialConductivity k₁ k₂ θ) (lt_min hk₁ hk₂) min_le_max
    fun x hx ↦
      ⟨min_le_twoMaterialConductivity (hθb x hx), twoMaterialConductivity_le_max (hθb x hx)⟩
private theorem aestronglyMeasurable_twoMaterialConductivity {k₁ k₂ : ℝ} {θ : DomainSpace n → ℝ}
    (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) :
    AEStronglyMeasurable (twoMaterialConductivity k₁ k₂ θ) (volume.restrict Omega) :=
  (aestronglyMeasurable_const.mul hθm).add
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.sub hθm))
private theorem aestronglyMeasurable_twoMaterialMatrix {k₁ k₂ : ℝ} {θ : DomainSpace n → ℝ}
    (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) :
    AEStronglyMeasurable (twoMaterialMatrix n k₁ k₂ θ) (volume.restrict Omega) :=
  (continuous_id.smul continuous_const).comp_aestronglyMeasurable
    (aestronglyMeasurable_twoMaterialConductivity hθm)
/-- Essential boundedness of the pointwise energy integrand of `twoMaterialMatrix` on `Omega`. -/
theorem memLp_twoMaterialEnergyIntegrand {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {θ : DomainSpace n → ℝ} (hθm : AEStronglyMeasurable θ (volume.restrict Omega))
    (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) :
    MemLp (fun x ↦ energyIntegrand (twoMaterialMatrix n k₁ k₂ θ x)
      ((0 : DomainSpace n → DomainSpace n) x) ((0 : DomainSpace n → ℝ) x))
      ⊤ (volume.restrict Omega) := by
  have hEll := uniformlyEllipticOn_twoMaterialMatrix (n := n) (S := Omega) hk₁ hk₂ hθb
  exact memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hEll.upper_nonneg (aestronglyMeasurable_twoMaterialMatrix hθm) aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ hx eta xi ↦ hEll.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- Integral formula for `energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 u v` on `H¹(Ω)`. -/
theorem energyFormH1_twoMaterialMatrix_eq_setIntegral (k₁ k₂ : ℝ) (θ : DomainSpace n → ℝ)
    (u v : W1p volume Omega 2) : energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 u v =
      ∫ x in Omega, twoMaterialConductivity k₁ k₂ θ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [energyFormH1_zero_zero_eq_setIntegral]; refine integral_congr_ae (Eventually.of_forall ?_)
  intro _; dsimp only; rw [twoMaterialMatrix, matrixBilinearForm_smul_one_apply]
  simp [EuclideanSpace.inner_eq_star_dotProduct]
private theorem energyFormH1_twoMaterialMatrix_comm (k₁ k₂ : ℝ) (θ : DomainSpace n → ℝ)
    (u v : W1p volume Omega 2) : energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 u v =
      energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 v u :=
  energyFormH1_comm_of_isSymm_ae (Eventually.of_forall fun _ ↦ Matrix.isSymm_one.smul _) u v
/-- Variational integral characterization of `IsWeakSolutionDirichlet` on `H¹₀(Ω)`. -/
theorem isWeakSolutionDirichlet_twoMaterialMatrix_iff (k₁ k₂ : ℝ) (θ : DomainSpace n → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n)))) (u : W1p0 volume Omega 2) :
    IsWeakSolutionDirichlet (twoMaterialMatrix n k₁ k₂ θ) 0 0 f u ↔ ∀ v : W1p0 volume Omega 2,
      (∫ x in Omega, twoMaterialConductivity k₁ k₂ θ x *
        ⟪W1p.gradient (u : W1p volume Omega 2) x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) =
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := by
  simp only [isWeakSolutionDirichlet_iff, energyFormH1_twoMaterialMatrix_eq_setIntegral]
/-- **Unconditional coercivity on `H¹₀(Ω)`** on any bounded open domain `Omega`. -/
theorem isCoercive_twoMaterial_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n))) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) {θ : DomainSpace n → ℝ} (hθm : AEStronglyMeasurable θ (volume.restrict Omega))
    (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) :
    IsCoercive (energyFormH1L0 (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)) := by
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  exact (uniformlyEllipticOn_twoMaterialMatrix (n := n) (S := Omega) hk₁ hk₂ hθb
    ).isCoercive_energyFormH1L0_of_subset_ball (aestronglyMeasurable_twoMaterialMatrix hθm)
    aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp)
    (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball (by simpa using lt_min hk₁ hk₂)
    (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)
/-- **Lax–Milgram existence and uniqueness on `H¹₀(Ω)`** for the two-material diffusion problem. -/
theorem existsUnique_twoMaterialWeakSol (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n)))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {θ : DomainSpace n → ℝ}
    (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n)))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet (twoMaterialMatrix n k₁ k₂ θ) 0 0 f u :=
  existsUnique_isWeakSolutionDirichlet (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)
    (isCoercive_twoMaterial_of_isBounded hOmega hk₁ hk₂ hθm hθb) f

section BoundedDomain
variable (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n))) {k₁ k₂ : ℝ}
  (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (θ : DomainSpace n → ℝ)
  (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1)
  (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n))))
/-- Unique weak solution `u_θ ∈ H¹₀(Ω)` of the two-material Dirichlet diffusion problem. -/
def twoMaterialWeakSol : W1p0 volume Omega 2 :=
  weakSolutionDirichlet (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)
    (isCoercive_twoMaterial_of_isBounded hOmega hk₁ hk₂ hθm hθb) f
/-- `twoMaterialWeakSol` satisfies `IsWeakSolutionDirichlet`. -/
theorem isWeakSolutionDirichlet_twoMaterialWeakSol :
    IsWeakSolutionDirichlet (twoMaterialMatrix n k₁ k₂ θ) 0 0 f
      (twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f) :=
  isWeakSolutionDirichlet_weakSolutionDirichlet (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)
    (isCoercive_twoMaterial_of_isBounded hOmega hk₁ hk₂ hθm hθb) f
/-- Thermal energy (heat compliance) `E(θ) = (1 / 2) a_θ(u_θ, u_θ)` on `H¹₀(Ω)`. -/
def thermalCompliance : ℝ := let u := twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f
  (1 / 2 : ℝ) * energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 (u : W1p volume Omega 2) u
@[grind =] theorem thermalCompliance_def : thermalCompliance hOmega hk₁ hk₂ θ hθm hθb f =
    (1 / 2 : ℝ) * energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0
      (twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f : W1p volume Omega 2)
      (twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f : W1p volume Omega 2) := rfl
/-- Integral representation `E(θ) = (1 / 2) ∫_Ω (k₁ θ + k₂ (1 - θ)) ‖∇u_θ‖² dx`. -/
theorem thermalCompliance_eq_half_integral_grad_norm_sq :
    let u := twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f
    thermalCompliance hOmega hk₁ hk₂ θ hθm hθb f = (1 / 2 : ℝ) * ∫ x in Omega,
      twoMaterialConductivity k₁ k₂ θ x * ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 := by
  dsimp only; rw [thermalCompliance_def, energyFormH1_twoMaterialMatrix_eq_setIntegral]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only
  rw [real_inner_self_eq_norm_sq]
/-- Dual-pairing identity `E(θ) = (1 / 2) dirichletForcing f u_θ`. -/
theorem thermalCompliance_eq_half_dirichletForcing :
    thermalCompliance hOmega hk₁ hk₂ θ hθm hθb f =
      (1 / 2 : ℝ) * dirichletForcing f (twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f) := by
  rw [thermalCompliance_def, (isWeakSolutionDirichlet_twoMaterialWeakSol hOmega hk₁ hk₂ θ
    hθm hθb f).energyFormH1_eq_dirichletForcing]
/-- Forcing-pairing identity `E(θ) = (1 / 2) ∫_Ω f(x) u_θ(x) dx`. -/
theorem thermalCompliance_eq_half_forcing : let u := twoMaterialWeakSol hOmega hk₁ hk₂ θ hθm hθb f
    thermalCompliance hOmega hk₁ hk₂ θ hθm hθb f =
      (1 / 2 : ℝ) * ∫ x in Omega, f x * W1p.value (u : W1p volume Omega 2) x := by
  dsimp only; rw [thermalCompliance_eq_half_dirichletForcing, dirichletForcing_apply_eq_setIntegral]
/-- Nonnegativity of `thermalCompliance` on `H¹₀(Ω)`. -/
theorem thermalCompliance_nonneg : 0 ≤ thermalCompliance hOmega hk₁ hk₂ θ hθm hθb f := by
  rw [thermalCompliance_def,
    ← energyFormH1L0_apply (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)]
  exact mul_nonneg (by positivity)
    ((isCoercive_twoMaterial_of_isBounded hOmega hk₁ hk₂ hθm hθb).apply_self_nonneg _)
end BoundedDomain

/-- Integrability of the weighted squared gradient density `twoMaterialConductivity * ‖∇v‖²` on
`Omega`. -/
theorem integrable_twoMaterialConductivity_grad_sq {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) {θ : DomainSpace n → ℝ} (hθm : AEStronglyMeasurable θ (volume.restrict Omega))
    (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) (v : W1p volume Omega 2) :
    Integrable (fun x ↦ twoMaterialConductivity k₁ k₂ θ x * ⟪W1p.gradient v x, W1p.gradient v x⟫_ℝ)
      (volume.restrict Omega) := by
  refine (L2.integrable_inner (W1p.gradient v) (W1p.gradient v)).bdd_mul (c := max k₁ k₂)
    (aestronglyMeasurable_twoMaterialConductivity hθm) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg ((lt_min hk₁ hk₂).le.trans (min_le_twoMaterialConductivity (hθb x hx)))]
  exact twoMaterialConductivity_le_max (hθb x hx)
private theorem energyFormH1_twoMaterialMatrix_self_anti {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ ≤ k₁)
    {θ₁ θ₂ : DomainSpace n → ℝ}
    (hθ₁m : AEStronglyMeasurable θ₁ (volume.restrict Omega)) (hθ₁b : ∀ x ∈ Omega, θ₁ x ∈ Icc 0 1)
    (hθ₂m : AEStronglyMeasurable θ₂ (volume.restrict Omega)) (hθ₂b : ∀ x ∈ Omega, θ₂ x ∈ Icc 0 1)
    (hle : ∀ x ∈ Omega, θ₁ x ≤ θ₂ x) {u₁ u₂ : W1p volume Omega 2}
    (hcross : energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₁ u₂ =
      energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₂) 0 0 u₂ u₂) :
    energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₂) 0 0 u₂ u₂ ≤
      energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₁ u₁ := by
  let hk₁ := hk₂.trans_le hk; have hc₁ := memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθ₁m hθ₁b
  have hnn : 0 ≤ energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 (u₁ - u₂) (u₁ - u₂) := by
    rw [energyFormH1_twoMaterialMatrix_eq_setIntegral]
    exact setIntegral_nonneg Omega.isOpen.measurableSet fun x hx ↦
      mul_nonneg ((lt_min hk₁ hk₂).le.trans (min_le_twoMaterialConductivity (hθ₁b x hx)))
        real_inner_self_nonneg
  have hmono : energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₂ u₂ ≤
      energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₂) 0 0 u₂ u₂ := by
    rw [energyFormH1_twoMaterialMatrix_eq_setIntegral,
      energyFormH1_twoMaterialMatrix_eq_setIntegral]
    refine integral_mono_ae (integrable_twoMaterialConductivity_grad_sq hk₁ hk₂ hθ₁m hθ₁b u₂)
      (integrable_twoMaterialConductivity_grad_sq hk₁ hk₂ hθ₂m hθ₂b u₂) ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (twoMaterialConductivity_mono hk (hle x hx))
      real_inner_self_nonneg
  have h1 := energyFormH1_sub_left hc₁ u₁ (u₁ - u₂) u₂
  have h2 : energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₁ (u₁ - u₂) =
      energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₁ u₁ -
        energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₁ u₂ := by
    rw [energyFormH1_twoMaterialMatrix_comm, energyFormH1_sub_left hc₁,
      energyFormH1_twoMaterialMatrix_comm k₁ k₂ θ₁ u₂ u₁]
  have h3 : energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₂ (u₁ - u₂) =
      energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₁ u₂ -
        energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 u₂ u₂ := by
    rw [energyFormH1_twoMaterialMatrix_comm]; exact energyFormH1_sub_left hc₁ u₁ u₂ u₂
  linarith
/-- **Céa–Malanowski compliance monotonicity on `H¹₀(Ω)`**: `E(θ₂) ≤ E(θ₁)` when `θ₁ ≤ θ₂`. -/
theorem thermalCompliance_anti (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n)))
    {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ ≤ k₁) {θ₁ θ₂ : DomainSpace n → ℝ}
    (hθ₁m : AEStronglyMeasurable θ₁ (volume.restrict Omega)) (hθ₁b : ∀ x ∈ Omega, θ₁ x ∈ Icc 0 1)
    (hθ₂m : AEStronglyMeasurable θ₂ (volume.restrict Omega)) (hθ₂b : ∀ x ∈ Omega, θ₂ x ∈ Icc 0 1)
    (hle : ∀ x ∈ Omega, θ₁ x ≤ θ₂ x) (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n)))) :
    thermalCompliance hOmega (hk₂.trans_le hk) hk₂ θ₂ hθ₂m hθ₂b f ≤
      thermalCompliance hOmega (hk₂.trans_le hk) hk₂ θ₁ hθ₁m hθ₁b f := by
  rw [thermalCompliance_def, thermalCompliance_def]
  refine mul_le_mul_of_nonneg_left (energyFormH1_twoMaterialMatrix_self_anti hk₂ hk
    hθ₁m hθ₁b hθ₂m hθ₂b hle ?_) (by positivity)
  let u₂ := twoMaterialWeakSol hOmega (hk₂.trans_le hk) hk₂ θ₂ hθ₂m hθ₂b f
  exact ((isWeakSolutionDirichlet_twoMaterialWeakSol hOmega (hk₂.trans_le hk) hk₂ θ₁ hθ₁m hθ₁b
    f).energyFormH1_eq_dirichletForcing u₂).trans ((isWeakSolutionDirichlet_twoMaterialWeakSol
      hOmega (hk₂.trans_le hk) hk₂ θ₂ hθ₂m hθ₂b f).energyFormH1_eq_dirichletForcing u₂).symm

/-! #### Finite-Element Galerkin Subspace Specialization (`V ≤ H¹₀(Ω)`) -/

private theorem bilinearComp_subtypeL_apply {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (V : Submodule ℝ H) (u v : V) :
    B.bilinearComp V.subtypeL V.subtypeL u v = B u v := rfl
private theorem isCoercive_bilinearComp_subtypeL {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B) (V : Submodule ℝ H) :
    IsCoercive (B.bilinearComp V.subtypeL V.subtypeL) :=
  hB.elim fun C hC ↦ ⟨C, hC.1, fun v ↦ hC.2 (v : H)⟩

section CompleteFE
variable (V : Submodule ℝ (W1p0 volume Omega 2))
private local instance instSNSubV : SeminormedAddCommGroup V := Submodule.seminormedAddCommGroup V
private local instance instNSSubV : NormedSpace ℝ V := Submodule.normedSpace V
private local instance instNAGSubV : NormedAddCommGroup V := Submodule.normedAddCommGroup V
private local instance instIPSSubV : InnerProductSpace ℝ V := Submodule.innerProductSpace V

/-- Restriction of the two-material energy form on `H¹₀(Ω)` to any subspace `V`. -/
def twoMaterialFormFE {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (θ : DomainSpace n → ℝ)
    (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (energyFormH1L0 (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb)).bilinearComp
    V.subtypeL V.subtypeL
@[simp, grind =] theorem twoMaterialFormFE_apply {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (θ : DomainSpace n → ℝ) (hθm : AEStronglyMeasurable θ (volume.restrict Omega))
    (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) (u v : V) :
    twoMaterialFormFE V hk₁ hk₂ θ hθm hθb u v = energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0
      ((u : W1p0 volume Omega 2) : W1p volume Omega 2)
      ((v : W1p0 volume Omega 2) : W1p volume Omega 2) :=
  (bilinearComp_subtypeL_apply _ V u v).trans
    (energyFormH1L0_apply (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθm hθb) u v)
/-- Any subspace `V ≤ H¹₀(Ω)` inherits coercivity on a bounded open domain `Omega`. -/
theorem isCoercive_twoMaterialFormFE (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n)))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {θ : DomainSpace n → ℝ}
    (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) :
    IsCoercive (twoMaterialFormFE V hk₁ hk₂ θ hθm hθb) :=
  isCoercive_bilinearComp_subtypeL (isCoercive_twoMaterial_of_isBounded hOmega hk₁ hk₂ hθm hθb) V

section CompleteSubspace
variable [hV : CompleteSpace V] (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n)))
  {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (θ : DomainSpace n → ℝ)
  (hθm : AEStronglyMeasurable θ (volume.restrict Omega)) (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1)
  (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n))))
/-- Unique Galerkin finite-element solution `u_h ∈ V` on any complete subspace `V ≤ H¹₀(Ω)`. -/
def twoMaterialWeakSolFE : V :=
  (isCoercive_twoMaterialFormFE V hOmega hk₁ hk₂ hθm hθb).solutionOfFunctional
    ((dirichletForcing f).comp V.subtypeL)
include hV hOmega hk₁ hk₂ hθm hθb in
/-- Existence and uniqueness of the Galerkin finite-element weak solution in `V ≤ H¹₀(Ω)`. -/
theorem existsUnique_twoMaterialWeakSolFE : ∃! u : V, ∀ v : V,
    energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 ((u : W1p0 volume Omega 2) : W1p volume Omega 2)
      ((v : W1p0 volume Omega 2) : W1p volume Omega 2) =
    ∫ x in Omega, f x * W1p.value ((v : W1p0 volume Omega 2) : W1p volume Omega 2) x := by
  let hco := isCoercive_twoMaterialFormFE V hOmega hk₁ hk₂ hθm hθb
  let ℓ := (dirichletForcing f).comp V.subtypeL
  refine ⟨twoMaterialWeakSolFE V hOmega hk₁ hk₂ θ hθm hθb f, fun v ↦ ?_,
    fun u hu ↦ hco.eq_solutionOfFunctional fun v ↦ ?_⟩
  · exact (twoMaterialFormFE_apply V hk₁ hk₂ θ hθm hθb _ v).symm.trans
      ((hco.apply_solutionOfFunctional_eq ℓ v).trans
        (dirichletForcing_apply_eq_setIntegral f (v : W1p0 volume Omega 2)))
  · exact (twoMaterialFormFE_apply V hk₁ hk₂ θ hθm hθb u v).trans
      ((hu v).trans (dirichletForcing_apply_eq_setIntegral f (v : W1p0 volume Omega 2)).symm)
/-- Galerkin finite-element thermal compliance `E_V(θ) = (1 / 2) a_θ(u_h, u_h)` on `V ≤ H¹₀(Ω)`. -/
def thermalComplianceFE : ℝ := let uh := twoMaterialWeakSolFE V hOmega hk₁ hk₂ θ hθm hθb f
  (1 / 2 : ℝ) * energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0
    ((uh : W1p0 volume Omega 2) : W1p volume Omega 2) (uh : W1p0 volume Omega 2)
end CompleteSubspace

/-- Céa–Malanowski compliance monotonicity on any complete Galerkin subspace `V ≤ H¹₀(Ω)`. -/
theorem thermalComplianceFE_anti [CompleteSpace V]
    (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n))) {k₁ k₂ : ℝ} (hk₂ : 0 < k₂)
    (hk : k₂ ≤ k₁) {θ₁ θ₂ : DomainSpace n → ℝ}
    (hθ₁m : AEStronglyMeasurable θ₁ (volume.restrict Omega)) (hθ₁b : ∀ x ∈ Omega, θ₁ x ∈ Icc 0 1)
    (hθ₂m : AEStronglyMeasurable θ₂ (volume.restrict Omega)) (hθ₂b : ∀ x ∈ Omega, θ₂ x ∈ Icc 0 1)
    (hle : ∀ x ∈ Omega, θ₁ x ≤ θ₂ x) (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n)))) :
    thermalComplianceFE V hOmega (hk₂.trans_le hk) hk₂ θ₂ hθ₂m hθ₂b f ≤
      thermalComplianceFE V hOmega (hk₂.trans_le hk) hk₂ θ₁ hθ₁m hθ₁b f := by
  refine mul_le_mul_of_nonneg_left (energyFormH1_twoMaterialMatrix_self_anti hk₂ hk
    hθ₁m hθ₁b hθ₂m hθ₂b hle ?_) (by positivity)
  let u₁ := twoMaterialWeakSolFE V hOmega (hk₂.trans_le hk) hk₂ θ₁ hθ₁m hθ₁b f
  let u₂ := twoMaterialWeakSolFE V hOmega (hk₂.trans_le hk) hk₂ θ₂ hθ₂m hθ₂b f
  let ℓ := (dirichletForcing f).comp V.subtypeL
  exact (twoMaterialFormFE_apply V (hk₂.trans_le hk) hk₂ θ₁ hθ₁m hθ₁b u₁ u₂).symm.trans <|
    ((isCoercive_twoMaterialFormFE V hOmega (hk₂.trans_le hk) hk₂ hθ₁m
      hθ₁b).apply_solutionOfFunctional_eq ℓ u₂).trans <|
    ((isCoercive_twoMaterialFormFE V hOmega (hk₂.trans_le hk) hk₂ hθ₂m
      hθ₂b).apply_solutionOfFunctional_eq ℓ u₂).symm.trans <|
    twoMaterialFormFE_apply V (hk₂.trans_le hk) hk₂ θ₂ hθ₂m hθ₂b u₂ u₂
end CompleteFE
end VariationalDiffusion
end ThermalDesign
end Papers.arxiv_2403_15678
