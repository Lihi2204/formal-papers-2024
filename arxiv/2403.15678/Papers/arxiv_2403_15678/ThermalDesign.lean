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
public import Papers.arxiv_2403_15678.GaussianProcess
public import Papers.arxiv_2403_15678.VariationalDiffusion

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence

/-!
# Optimal Two-Material Thermal Design, Conservative Pullbacks, and 2D Benchmark

Constrained volume minimization and two-dimensional benchmark instantiation for the two-material
thermal design problem in Section 4.3 (`\label{eq:minvol}`) of `arXiv:2403.15678v1` (citing Michel
C. Delfour and Jean-Paul Zolésio, *Shapes and Geometries*, SIAM, 2011), formalized in Lean under
standard Lean axioms:

1. **Compliance Lipschitz stability and constrained volume minimization**: $L^\infty$-Lipschitz
   continuity of `ThermalDesign.thermalCompliance` on $H_0^1(\Omega)$, continuity of
   `ThermalDesign.thermalConstraint` across $\mathbb{R}^D$, existence of global constrained volume
   minimizers on $[0, 1]^D$, and exact thermal compliance satisfaction $E(\theta^*) \le E_{\max}$
   for compatible Conservative Active Subspace Method (CASM) pullbacks.
2. **Concrete non-degenerate 2D benchmark on $(-1, 1)^2$**: instantiation with $k_1 = 2$, $k_2 = 1$,
   heat source $f(x, y) = 56 (1 - |x| - |y|)^6$, four-quadrant element partition, strict positivity
   $0 < E(\theta)$ for every design $\theta \in [0, 1]^4$, and existence of global constrained
   minimizers.

## Main declarations

* `ThermalDesign.feDesignCube`, `ThermalDesign.feVolumeObjective`,
  `ThermalDesign.exists_lipschitz_thermalCompliance`, `ThermalDesign.thermalCompliance_congr`,
  `ThermalDesign.thermalConstraint`, `ThermalDesign.continuous_thermalConstraint`.
* `ThermalDesign.exists_isConstrainedMinimizer_thermalDesign`,
  `ThermalDesign.thermalCompliance_le_of_pullbackCompat_eq_zero`,
  `ThermalDesign.thermalCompliance_le_of_isConstrainedMinimizer_surrogate`.
* `ThermalDesign.luneauOpenDomain`, `ThermalDesign.luneauHeatSource`,
  `ThermalDesign.luneauHeatSourceLp`, `ThermalDesign.luneauOpenQuadElem`,
  `ThermalDesign.luneauCompliance`, `ThermalDesign.luneauThermalCompliance_pos`,
  `ThermalDesign.exists_luneauConstrainedMinimizer`.

## Source correspondence

* Section 4.3 (`\label{eq:minvol}`, `draft.tex:565-637` of `arXiv:2403.15678v1`):
  `ThermalDesign.feDesignCube`, `ThermalDesign.feVolumeObjective`,
  `ThermalDesign.exists_lipschitz_thermalCompliance`, `ThermalDesign.thermalConstraint`,
  `ThermalDesign.continuous_thermalConstraint`,
  `ThermalDesign.exists_isConstrainedMinimizer_thermalDesign`,
  `ThermalDesign.thermalCompliance_le_of_pullbackCompat_eq_zero`,
  `ThermalDesign.thermalCompliance_le_of_isConstrainedMinimizer_surrogate`,
  `ThermalDesign.luneauOpenDomain`, `ThermalDesign.luneauHeatSourceLp`,
  `ThermalDesign.luneauOpenQuadElem`, `ThermalDesign.luneauThermalCompliance_pos`,
  `ThermalDesign.exists_luneauConstrainedMinimizer`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_15678
namespace ThermalDesign

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE Optimization ActiveSubspace
open scoped Distributions ENNReal InnerProductSpace Matrix Function Topology
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Constrained Volume Minimization and CASM Conservative Pullback -/

section DesignOptimization
variable {n D : ℕ} {Omega : Opens (DomainSpace n)}
/-- Finite-element design hypercube `[0, 1]^D ⊆ ℝ^D`. -/
def feDesignCube (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) := {θ | ∀ i : Fin D, θ i ∈ Icc 0 1}
@[simp, grind =] theorem mem_feDesignCube_iff {θ : EuclideanSpace ℝ (Fin D)} :
    θ ∈ feDesignCube D ↔ ∀ i : Fin D, θ i ∈ Icc 0 1 := Iff.rfl
/-- Compactness of `feDesignCube D`. -/
theorem isCompact_feDesignCube (D : ℕ) : IsCompact (feDesignCube D) := by
  have heq : feDesignCube D =
      (EuclideanSpace.equiv (Fin D) ℝ).symm '' (Set.univ.pi fun _ : Fin D ↦ Icc (0 : ℝ) 1) := by
    ext x; refine ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin D) ℝ x, fun i _ ↦ hx i, by simp⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i; exact hy i (mem_univ i)
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous
/-- Nonemptiness of `feDesignCube D`. -/
theorem feDesignCube_nonempty (D : ℕ) : (feDesignCube D).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
private theorem abs_clamp_sub_le (s t : ℝ) : |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |s - t| := by
  rw [abs_le]; constructor <;>
    cases le_total 1 s <;> cases le_total 1 t <;> simp only [min_eq_left, min_eq_right, *] <;>
    cases le_total 0 s <;> cases le_total 0 t <;>
    simp only [max_eq_left, max_eq_right, zero_le_one, *] <;>
    linarith [le_abs_self (s - t), neg_le_abs (s - t)]
/-- Clamped piecewise-constant FE design field extending `feDesignField` across `ℝ^D`. -/
def clampedFeDesignField (elemSet : Fin D → Set (DomainSpace n))
    (θ_vec : EuclideanSpace ℝ (Fin D)) : DomainSpace n → ℝ :=
  feDesignField elemSet fun i ↦ max 0 (min 1 (θ_vec i))
private theorem clampedFeDesignField_eq_of_mem {elemSet : Fin D → Set (DomainSpace n)}
    {θ_vec : EuclideanSpace ℝ (Fin D)} (hθ : θ_vec ∈ feDesignCube D) :
    clampedFeDesignField elemSet θ_vec = feDesignField elemSet θ_vec := by
  rw [clampedFeDesignField, show (fun i : Fin D ↦ max 0 (min 1 (θ_vec i))) = θ_vec from
    funext fun i ↦ by simp [min_eq_right (hθ i).2, max_eq_right (hθ i).1]]
private theorem abs_clampedFeDesignField_sub_le {elemSet : Fin D → Set (DomainSpace n)}
    (hDisj : Pairwise (Disjoint on elemSet)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin D))
    (x : DomainSpace n) :
    |clampedFeDesignField elemSet θ₁ x - clampedFeDesignField elemSet θ₂ x| ≤ ‖θ₁ - θ₂‖ := by
  by_cases hx : ∃ i, x ∈ elemSet i
  · obtain ⟨i, hi⟩ := hx; rw [clampedFeDesignField, clampedFeDesignField,
      feDesignField_of_mem hDisj _ hi, feDesignField_of_mem hDisj _ hi]
    exact (abs_clamp_sub_le (θ₁ i) (θ₂ i)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) i)
  · push Not at hx; rw [clampedFeDesignField, clampedFeDesignField,
      feDesignField_of_notMem elemSet _ hx, feDesignField_of_notMem elemSet _ hx]; simp
/-- Finite-element first-material volume objective `θ_vec ↦ V(feDesignField elemSet θ_vec)`. -/
def feVolumeObjective {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (elemSet : Fin D → Set α) (θ_vec : EuclideanSpace ℝ (Fin D)) : ℝ :=
  materialVolume μ Ω (feDesignField elemSet θ_vec)
/-- Continuity of `feVolumeObjective` on a measurable finite-measure partition of `Ω`. -/
theorem continuous_feVolumeObjective {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω : Set α}
    {elemSet : Fin D → Set α} (hDisj : Pairwise (Disjoint on elemSet)) (hCover : ⋃ i, elemSet i = Ω)
    (hMeas : ∀ i, MeasurableSet (elemSet i)) (hFin : ∀ i, μ (elemSet i) ≠ ⊤) :
    Continuous (feVolumeObjective μ Ω elemSet) := by
  rw [show feVolumeObjective μ Ω elemSet = fun θ_vec : EuclideanSpace ℝ (Fin D) ↦
    ∑ i : Fin D, μ.real (elemSet i) * θ_vec i from funext fun θ_vec ↦
      materialVolume_feDesignField hDisj hCover hMeas hFin θ_vec]; fun_prop
private theorem half_mul_sub_abs_le {d₁ d₂ d₃ nf nu k C δ : ℝ} (hd_eq : d₁ - d₂ = d₃)
    (hd₃ : ‖d₃‖ ≤ nf * nu) (hnf : 0 ≤ nf) (hnu : nu ≤ (k * δ + 0 + 0) * nf / (C * C)) :
    |(1 / 2 : ℝ) * d₁ - (1 / 2 : ℝ) * d₂| ≤ (1 / 2 : ℝ) * nf ^ 2 * k / (C * C) * δ := by
  rw [← mul_sub, hd_eq, abs_mul, abs_of_nonneg (by positivity), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hd₃.trans (mul_le_mul_of_nonneg_left hnu hnf))
    (by positivity)).trans_eq (by ring)
private theorem twoMaterialMatrix_sub (n : ℕ) (k₁ k₂ : ℝ) (θ₁ θ₂ : DomainSpace n → ℝ)
    (x : DomainSpace n) :
    twoMaterialMatrix n k₁ k₂ θ₁ x - twoMaterialMatrix n k₁ k₂ θ₂ x =
      ((k₁ - k₂) * (θ₁ x - θ₂ x)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  ext i j
  simp only [twoMaterialMatrix_def, twoMaterialConductivity_def, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring
private theorem abs_half_dirichletForcing_sub_le_of_haar
    {mu : Measure (DomainSpace n)} [mu.IsAddHaarMeasure]
    {k₁ k₂ C δ : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ) {θ₁ θ₂ : DomainSpace n → ℝ}
    (hc₁ : MemLp (fun x ↦ energyIntegrand (twoMaterialMatrix n k₁ k₂ θ₁ x)
      ((0 : DomainSpace n → DomainSpace n) x) ((0 : DomainSpace n → ℝ) x)) ⊤ (mu.restrict Omega))
    (hc₂ : MemLp (fun x ↦ energyIntegrand (twoMaterialMatrix n k₁ k₂ θ₂ x)
      ((0 : DomainSpace n → DomainSpace n) x) ((0 : DomainSpace n → ℝ) x)) ⊤ (mu.restrict Omega))
    (hlow₁ : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 (w : W1p mu Omega 2) w)
    (hlow₂ : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (twoMaterialMatrix n k₁ k₂ θ₂) 0 0 (w : W1p mu Omega 2) w)
    (hdiff : ∀ x ∈ Omega, |θ₁ x - θ₂ x| ≤ δ)
    (f : Lp ℝ 2 (mu.restrict (Omega : Set (DomainSpace n)))) {u₁ u₂ : W1p0 mu Omega 2}
    (hu₁ : IsWeakSolutionDirichlet (twoMaterialMatrix n k₁ k₂ θ₁) 0 0 f u₁)
    (hu₂ : IsWeakSolutionDirichlet (twoMaterialMatrix n k₁ k₂ θ₂) 0 0 f u₂) :
    |(1 / 2 : ℝ) * dirichletForcing (mu := mu) (Omega := Omega) f u₁ -
      (1 / 2 : ℝ) * dirichletForcing (mu := mu) (Omega := Omega) f u₂| ≤
      (1 / 2 : ℝ) * ‖f‖ ^ 2 * |k₁ - k₂| / (C * C) * δ := by
  have ha : ∀ᵐ x ∂mu.restrict Omega, ∀ η ξ : DomainSpace n,
      |η ⬝ᵥ ((twoMaterialMatrix n k₁ k₂ θ₁ x - twoMaterialMatrix n k₁ k₂ θ₂ x) *ᵥ ξ)| ≤
        (|k₁ - k₂| * δ) * ‖η‖ * ‖ξ‖ := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx η ξ
    rw [twoMaterialMatrix_sub]
    refine abs_dotProduct_smul_one_mulVec_le_of_abs_le ?_ η ξ
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff x hx) (abs_nonneg _)
  have hz1 : ∀ᵐ x ∂mu.restrict Omega,
      ‖(0 : DomainSpace n → DomainSpace n) x - (0 : DomainSpace n → DomainSpace n) x‖ ≤ 0 :=
    Eventually.of_forall fun _ ↦ by rw [Pi.zero_apply, sub_self, norm_zero]
  have hz2 : ∀ᵐ x ∂mu.restrict Omega,
      |(0 : DomainSpace n → ℝ) x - (0 : DomainSpace n → ℝ) x| ≤ 0 :=
    Eventually.of_forall fun _ ↦ by rw [Pi.zero_apply, sub_self, abs_zero]
  exact half_mul_sub_abs_le (((dirichletForcing (mu := mu) (Omega := Omega) f).map_sub u₁ u₂).symm)
    (norm_dirichletForcing_apply_le (mu := mu) (Omega := Omega) f (u₁ - u₂))
    (norm_nonneg f)
    (norm_sub_le_of_isWeakSolutionDirichlet (mu := mu) (Omega := Omega)
      hc₁ hc₂ hC hlow₁ hC hlow₂ (mul_nonneg (abs_nonneg _) hδ) ha le_rfl hz1 le_rfl hz2 hu₁ hu₂)
private def minDesignField (n : ℕ) (k₁ k₂ : ℝ) (_ : DomainSpace n) : ℝ :=
  if k₁ ≤ k₂ then 1 else 0
/-- Lax–Milgram Lipschitz stability of `thermalCompliance` under `L^∞` perturbations of `θ`. -/
theorem exists_lipschitz_thermalCompliance
    (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n))) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n)))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (θ₁ θ₂ : DomainSpace n → ℝ)
      (hθ₁m : AEStronglyMeasurable θ₁ (volume.restrict Omega)) (hθ₁b : ∀ x ∈ Omega, θ₁ x ∈ Icc 0 1)
      (hθ₂m : AEStronglyMeasurable θ₂ (volume.restrict Omega)) (hθ₂b : ∀ x ∈ Omega, θ₂ x ∈ Icc 0 1)
      {δ : ℝ}, 0 ≤ δ → (∀ x ∈ Omega, |θ₁ x - θ₂ x| ≤ δ) →
        |thermalCompliance hOmega hk₁ hk₂ θ₁ hθ₁m hθ₁b f -
          thermalCompliance hOmega hk₁ hk₂ θ₂ hθ₂m hθ₂b f| ≤ L * δ := by
  have hθ₀m : AEStronglyMeasurable (minDesignField n k₁ k₂) (volume.restrict Omega) := by
    unfold minDesignField; exact aestronglyMeasurable_const
  have hθ₀b : ∀ x ∈ Omega, minDesignField n k₁ k₂ x ∈ Icc 0 1 := fun _ _ ↦ by
    rw [minDesignField]; split_ifs <;> simp [zero_le_one]
  obtain ⟨C, hC, hco₀⟩ := isCoercive_twoMaterial_of_isBounded hOmega hk₁ hk₂ hθ₀m hθ₀b
  have hL : 0 ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 * |k₁ - k₂| / (C * C) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (abs_nonneg _))
      (mul_nonneg hC.le hC.le)
  refine ⟨(1 / 2 : ℝ) * ‖f‖ ^ 2 * |k₁ - k₂| / (C * C), hL,
    fun θ₁ θ₂ hθ₁m hθ₁b hθ₂m hθ₂b δ hδ hdiff ↦ ?_⟩
  have hlow : ∀ (θ : DomainSpace n → ℝ) (hθm : AEStronglyMeasurable θ (volume.restrict Omega))
      (hθb : ∀ x ∈ Omega, θ x ∈ Icc 0 1) (w : W1p0 volume Omega 2), C * ‖w‖ ^ 2 ≤
        energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 (w : W1p volume Omega 2) w :=
    fun θ hθm hθb w ↦ by
      have h1 : C * ‖w‖ * ‖w‖ ≤ energyFormH1
          (twoMaterialMatrix n k₁ k₂ (minDesignField n k₁ k₂)) 0 0 (w : W1p volume Omega 2) w :=
        (hco₀ w).trans_eq (energyFormH1L0_apply
          (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθ₀m hθ₀b) w w)
      have h2 : energyFormH1 (twoMaterialMatrix n k₁ k₂ (minDesignField n k₁ k₂)) 0 0
          (w : W1p volume Omega 2) w ≤
          energyFormH1 (twoMaterialMatrix n k₁ k₂ θ) 0 0 (w : W1p volume Omega 2) w := by
        rw [energyFormH1_twoMaterialMatrix_eq_setIntegral,
          energyFormH1_twoMaterialMatrix_eq_setIntegral]
        refine integral_mono_ae (integrable_twoMaterialConductivity_grad_sq hk₁ hk₂ hθ₀m hθ₀b w)
          (integrable_twoMaterialConductivity_grad_sq hk₁ hk₂ hθm hθb w) ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        refine mul_le_mul_of_nonneg_right ?_ real_inner_self_nonneg
        have hmin : twoMaterialConductivity k₁ k₂ (minDesignField n k₁ k₂) x = min k₁ k₂ := by
          rw [twoMaterialConductivity_def, minDesignField]; split_ifs with h
          · simp [min_eq_left h]
          · simp [min_eq_right (le_of_not_ge h)]
        exact hmin.trans_le (min_le_twoMaterialConductivity (hθb x hx))
      exact (show C * ‖w‖ ^ 2 = C * ‖w‖ * ‖w‖ by ring).trans_le (h1.trans h2)
  exact (congrArg abs (congrArg₂ Sub.sub
    (thermalCompliance_eq_half_dirichletForcing hOmega hk₁ hk₂ θ₁ hθ₁m hθ₁b f)
    (thermalCompliance_eq_half_dirichletForcing hOmega hk₁ hk₂ θ₂ hθ₂m hθ₂b f))).trans_le
    (abs_half_dirichletForcing_sub_le_of_haar hC hδ
      (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθ₁m hθ₁b)
      (memLp_twoMaterialEnergyIntegrand hk₁ hk₂ hθ₂m hθ₂b)
      (hlow θ₁ hθ₁m hθ₁b) (hlow θ₂ hθ₂m hθ₂b) hdiff f
      (isWeakSolutionDirichlet_twoMaterialWeakSol hOmega hk₁ hk₂ θ₁ hθ₁m hθ₁b f)
      (isWeakSolutionDirichlet_twoMaterialWeakSol hOmega hk₁ hk₂ θ₂ hθ₂m hθ₂b f))
/-- Congruence of `thermalCompliance` for design fields agreeing on `Omega`. -/
theorem thermalCompliance_congr (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n)))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {θ₁ θ₂ : DomainSpace n → ℝ}
    (hθ₁m : AEStronglyMeasurable θ₁ (volume.restrict Omega)) (hθ₁b : ∀ x ∈ Omega, θ₁ x ∈ Icc 0 1)
    (hθ₂m : AEStronglyMeasurable θ₂ (volume.restrict Omega)) (hθ₂b : ∀ x ∈ Omega, θ₂ x ∈ Icc 0 1)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n)))) (heq : ∀ x ∈ Omega, θ₁ x = θ₂ x) :
    thermalCompliance hOmega hk₁ hk₂ θ₁ hθ₁m hθ₁b f =
      thermalCompliance hOmega hk₁ hk₂ θ₂ hθ₂m hθ₂b f := by
  obtain ⟨L, -, hLip⟩ := exists_lipschitz_thermalCompliance hOmega hk₁ hk₂ f
  have h0 := hLip θ₁ θ₂ hθ₁m hθ₁b hθ₂m hθ₂b le_rfl (fun x hx ↦ by simp [heq x hx])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h0))

section WithConstraint
variable (hOmega : Bornology.IsBounded (Omega : Set (DomainSpace n))) {k₁ k₂ : ℝ}
  (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {elemSet : Fin D → Set (DomainSpace n)}
  (hDisj : Pairwise (Disjoint on elemSet)) (hMeas : ∀ i, MeasurableSet (elemSet i))
  (f : Lp ℝ 2 (volume.restrict (Omega : Set (DomainSpace n))))
/-- Thermal compliance excess constraint `G(θ) = E(θ) - Emax` extended across `ℝ^D` via clamping. -/
def thermalConstraint (Emax : ℝ) (θ_vec : EuclideanSpace ℝ (Fin D)) : ℝ :=
  thermalCompliance hOmega hk₁ hk₂ (clampedFeDesignField elemSet θ_vec)
    (feDesignField_measurable hMeas _).aestronglyMeasurable (fun x _ ↦ feDesignField_mem_Icc hDisj
      (fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) x) f - Emax
/-- On `feDesignCube D`, `thermalConstraint` equals `E(feDesignField elemSet θ_vec) - Emax`. -/
theorem thermalConstraint_of_mem_feDesignCube (Emax : ℝ) {θ_vec : EuclideanSpace ℝ (Fin D)}
    (hθ : θ_vec ∈ feDesignCube D) : thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax θ_vec =
      thermalCompliance hOmega hk₁ hk₂ (feDesignField elemSet θ_vec)
        (feDesignField_measurable hMeas θ_vec).aestronglyMeasurable
        (fun x _ ↦ feDesignField_mem_Icc hDisj hθ x) f - Emax := by
  rw [thermalConstraint]; congr 1; exact thermalCompliance_congr hOmega hk₁ hk₂ _ _ _ _ f fun x _ ↦
    congrFun (clampedFeDesignField_eq_of_mem hθ) x
/-- Continuity of `thermalConstraint` across `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_thermalConstraint (Emax : ℝ) :
    Continuous (thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax) := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_thermalCompliance hOmega hk₁ hk₂ f
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun θ₁ θ₂ ↦ ?_).continuous
  rw [Real.dist_eq, thermalConstraint, thermalConstraint, sub_sub_sub_cancel_right, dist_eq_norm]
  exact hLip _ _ _ _ _ _ (norm_nonneg _) fun x _ ↦ abs_clampedFeDesignField_sub_le hDisj θ₁ θ₂ x
/-- Continuity of the finite-element thermal compliance map on `feDesignCube D`. -/
theorem continuousOn_thermalCompliance_feDesignCube :
    ContinuousOn (thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f 0) (feDesignCube D) :=
  (continuous_thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f 0).continuousOn
/-- **Existence of a global constrained volume minimizer** when the feasible set is nonempty. -/
theorem exists_isConstrainedMinimizer_thermalDesign
    (hCover : ⋃ i, elemSet i = (Omega : Set (DomainSpace n)))
    (hFin : ∀ i, (volume : Measure (DomainSpace n)) (elemSet i) ≠ ⊤) {Emax : ℝ}
    (hFeas : (feasibleSet (feDesignCube D)
      (thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax)).Nonempty) :
    ∃ θStar : EuclideanSpace ℝ (Fin D), IsConstrainedMinimizer (feDesignCube D)
      (feVolumeObjective volume (Omega : Set (DomainSpace n)) elemSet)
      (thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax) θStar := by
  let G := thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax
  have hCompact : IsCompact (feasibleSet (feDesignCube D) G) :=
    (show feasibleSet (feDesignCube D) G = feDesignCube D ∩ G ⁻¹' Iic 0 by ext; simp) ▸
      (isCompact_feDesignCube D).inter_right
        (isClosed_Iic.preimage (continuous_thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax))
  obtain ⟨θStar, hθStar, hMin⟩ := hCompact.exists_isMinOn hFeas
    (continuous_feVolumeObjective hDisj hCover hMeas hFin).continuousOn
  exact ⟨θStar, (isConstrainedMinimizer_def _ _ _ _).mpr ⟨hθStar, hMin⟩⟩
/-- **Exact thermal compliance satisfaction of compatible CASM conservative pullbacks**. -/
theorem thermalCompliance_le_of_pullbackCompat_eq_zero {dF dG : ℕ} {Emax : ℝ}
    {projF : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dF)}
    {projG : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin dG)}
    {gSurr : EuclideanSpace ℝ (Fin dG) → ℝ} {yF : EuclideanSpace ℝ (Fin dF)}
    {yG : EuclideanSpace ℝ (Fin dG)} {θStar : EuclideanSpace ℝ (Fin D)}
    (hCons : IsConservativeSurrogate (feDesignCube D)
      (thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax) (fun θ ↦ gSurr (projG θ)))
    (hCompat : pullbackCompat (feDesignCube D) projF projG yF yG θStar = 0) (hg : gSurr yG ≤ 0) :
    ∃ hθ : θStar ∈ feDesignCube D, thermalCompliance hOmega hk₁ hk₂ (feDesignField elemSet θStar)
      (feDesignField_measurable hMeas θStar).aestronglyMeasurable
      (fun x _ ↦ feDesignField_mem_Icc hDisj hθ x) f ≤ Emax := by
  have hθ := ((pullbackCompat_eq_zero_iff (isCompact_feDesignCube D).isClosed
    (feDesignCube_nonempty D)).mp hCompat).1
  have hG := constraint_le_zero_of_pullbackCompat_eq_zero
    (isCompact_feDesignCube D).isClosed (feDesignCube_nonempty D) hCons hCompat hg
  rw [thermalConstraint_of_mem_feDesignCube hOmega hk₁ hk₂ hDisj hMeas f Emax hθ] at hG
  exact ⟨hθ, by linarith⟩
/-- Any constrained minimizer of a conservative surrogate on `feDesignCube D` has `E ≤ Emax`. -/
theorem thermalCompliance_le_of_isConstrainedMinimizer_surrogate {Emax : ℝ}
    {F Gtilde : EuclideanSpace ℝ (Fin D) → ℝ} {θStar : EuclideanSpace ℝ (Fin D)}
    (hCons : IsConservativeSurrogate (feDesignCube D)
      (thermalConstraint hOmega hk₁ hk₂ hDisj hMeas f Emax) Gtilde)
    (hMin : IsConstrainedMinimizer (feDesignCube D) F Gtilde θStar) :
    ∃ hθ : θStar ∈ feDesignCube D, thermalCompliance hOmega hk₁ hk₂ (feDesignField elemSet θStar)
      (feDesignField_measurable hMeas θStar).aestronglyMeasurable
      (fun x _ ↦ feDesignField_mem_Icc hDisj hθ x) f ≤ Emax := by
  obtain ⟨hθ, hG⟩ := mem_feasibleSet_of_isConstrainedMinimizer_surrogate hCons hMin
  rw [thermalConstraint_of_mem_feDesignCube hOmega hk₁ hk₂ hDisj hMeas f Emax hθ] at hG
  exact ⟨hθ, by linarith⟩
end WithConstraint
end DesignOptimization

/-! ### 2. Concrete Non-Degenerate 2D Instantiation on `(-1, 1)^2` -/

section Luneau2D
private theorem apply_self_pos_of_ne_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B) {u : H} (hu : u ≠ 0) : 0 < B u u :=
  hB.elim fun _ hC ↦ have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    (mul_pos (mul_pos hC.1 hu_pos) hu_pos).trans_le (hC.2 u)
/-- Plane `ℝ^2` equipped with the standard Euclidean `L²` inner product. -/
abbrev Plane2D := EuclideanSpace ℝ (Fin 2)
/-- Open 2D square thermal domain `(-1, 1)^2 ⊂ ℝ^2`. -/
def luneauOpenDomain : Opens Plane2D :=
  ⟨{x | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩
private theorem luneauOpenDomain_subset_ball :
    (luneauOpenDomain : Set Plane2D) ⊆ Metric.ball 0 2 := by
  rintro x ⟨hx0, hx1⟩; rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' zero_lt_two).mpr ?_
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
/-- Metric boundedness of `luneauOpenDomain`. -/
theorem isBounded_luneauOpenDomain : Bornology.IsBounded (luneauOpenDomain : Set Plane2D) :=
  Metric.isBounded_ball.subset luneauOpenDomain_subset_ball
/-- Luneau's heat source `f(x, y) = 56 (1 - |x| - |y|)^6` on `ℝ^2`. -/
def luneauHeatSource (x : Plane2D) : ℝ := 56 * (1 - |x 0| - |x 1|) ^ 6
/-- Nonnegativity of `luneauHeatSource`. -/
theorem luneauHeatSource_nonneg (x : Plane2D) : 0 ≤ luneauHeatSource x := by
  rw [luneauHeatSource]; positivity
/-- Continuity of `luneauHeatSource`. -/
theorem continuous_luneauHeatSource : Continuous luneauHeatSource :=
  continuous_const.mul (((continuous_const.sub (EuclideanSpace.proj (0 : Fin 2)).continuous.abs).sub
    (EuclideanSpace.proj (1 : Fin 2)).continuous.abs).pow 6)
/-- Square-integrability of `luneauHeatSource` on `luneauOpenDomain`. -/
theorem memLp_luneauHeatSource :
    MemLp luneauHeatSource 2 (volume.restrict (luneauOpenDomain : Set Plane2D)) := by
  have : IsFiniteMeasure (volume.restrict (luneauOpenDomain : Set Plane2D)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono luneauOpenDomain_subset_ball).trans_lt
      (measure_ball_lt_top (x := (0 : Plane2D)) (r := 2))⟩
  refine MemLp.of_bound continuous_luneauHeatSource.aestronglyMeasurable 56 ?_
  filter_upwards [ae_restrict_mem luneauOpenDomain.isOpen.measurableSet] with x ⟨hx0, hx1⟩
  rw [Real.norm_of_nonneg (luneauHeatSource_nonneg x), luneauHeatSource]
  have hsq : (1 - |x 0| - |x 1|) ^ 2 ≤ 1 := by
    nlinarith [abs_lt.mpr hx0, abs_lt.mpr hx1, abs_nonneg (x 0), abs_nonneg (x 1)]
  linarith [(show (1 - |x 0| - |x 1|) ^ 6 = ((1 - |x 0| - |x 1|) ^ 2) ^ 3 by ring).trans_le
    (pow_le_one₀ (sq_nonneg _) hsq)]
/-- Canonical `L²((-1, 1)^2)` representative of `luneauHeatSource`. -/
def luneauHeatSourceLp : Lp ℝ 2 (volume.restrict (luneauOpenDomain : Set Plane2D)) :=
  memLp_luneauHeatSource.toLp luneauHeatSource
/-- Four-quadrant measurable partition of `luneauOpenDomain = (-1, 1)^2`. -/
def luneauOpenQuadElem : Fin 4 → Set Plane2D
  | 0 => {x | x 0 ∈ Ioo (-1) 0 ∧ x 1 ∈ Ioo (-1) 0}
  | 1 => {x | x 0 ∈ Ioo (-1) 0 ∧ x 1 ∈ Ico 0 1}
  | 2 => {x | x 0 ∈ Ico 0 1 ∧ x 1 ∈ Ioo (-1) 0}
  | 3 => {x | x 0 ∈ Ico 0 1 ∧ x 1 ∈ Ico 0 1}
/-- Pairwise disjointness of `luneauOpenQuadElem`. -/
theorem luneauOpenQuadElem_pairwise_disjoint : Pairwise (Disjoint on luneauOpenQuadElem) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  fin_cases i <;> fin_cases j <;>
    simp only [luneauOpenQuadElem, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ico] at hxi hxj
  all_goals try exact (hij rfl).elim
  all_goals linarith [hxi.1.1, hxi.1.2, hxi.2.1, hxi.2.2, hxj.1.1, hxj.1.2, hxj.2.1, hxj.2.2]
private theorem measurableSet_prod_plane2D {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : MeasurableSet {x : Plane2D | x 0 ∈ s ∧ x 1 ∈ t} :=
  (hs.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (ht.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
/-- Measurability of each quadrant element `luneauOpenQuadElem i`. -/
theorem luneauOpenQuadElem_measurableSet (i : Fin 4) : MeasurableSet (luneauOpenQuadElem i) := by
  fin_cases i <;> exact measurableSet_prod_plane2D (by simp [measurableSet_Ioo, measurableSet_Ico])
    (by simp [measurableSet_Ioo, measurableSet_Ico])
/-- The four quadrant elements partition `luneauOpenDomain = (-1, 1)^2`. -/
theorem luneauOpenQuadElem_iUnion :
    ⋃ i : Fin 4, luneauOpenQuadElem i = (luneauOpenDomain : Set Plane2D) := by
  ext x; simp only [Set.mem_iUnion, luneauOpenDomain, Opens.coe_mk, Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩ ↦ ?_⟩
  · fin_cases i <;> simp only [luneauOpenQuadElem, mem_ofPred_eq, mem_Ioo, mem_Ico] at hi <;>
      exact ⟨⟨by linarith [hi.1.1], by linarith [hi.1.2]⟩,
        ⟨by linarith [hi.2.1], by linarith [hi.2.2]⟩⟩
  · by_cases h0 : x 0 < 0 <;> by_cases h1 : x 1 < 0
    · exact ⟨0, by simp [luneauOpenQuadElem, hx0l, h0, hx1l, h1]⟩
    · exact ⟨1, by simp [luneauOpenQuadElem, hx0l, h0, not_lt.mp h1, hx1u]⟩
    · exact ⟨2, by simp [luneauOpenQuadElem, not_lt.mp h0, hx0u, hx1l, h1]⟩
    · exact ⟨3, by simp [luneauOpenQuadElem, not_lt.mp h0, hx0u, not_lt.mp h1, hx1u]⟩
/-- Finite Lebesgue volume of each quadrant element `luneauOpenQuadElem i`. -/
theorem volume_luneauOpenQuadElem_ne_top (i : Fin 4) :
    (volume : Measure Plane2D) (luneauOpenQuadElem i) ≠ ⊤ :=
  ne_of_lt <| ((measure_mono <| luneauOpenQuadElem_iUnion ▸ Set.subset_iUnion luneauOpenQuadElem i
    ).trans (measure_mono luneauOpenDomain_subset_ball)).trans_lt
      (measure_ball_lt_top (x := (0 : Plane2D)) (r := 2))
/-- Linear material-volume expansion on the four-quadrant partition of `(-1, 1)^2`. -/
theorem materialVolume_luneauOpenQuadElem (θ_vec : Fin 4 → ℝ) :
    materialVolume volume (luneauOpenDomain : Set Plane2D)
      (feDesignField luneauOpenQuadElem θ_vec) =
      ∑ i : Fin 4, (volume : Measure Plane2D).real (luneauOpenQuadElem i) * θ_vec i :=
  materialVolume_feDesignField luneauOpenQuadElem_pairwise_disjoint luneauOpenQuadElem_iUnion
    luneauOpenQuadElem_measurableSet volume_luneauOpenQuadElem_ne_top θ_vec
/-- Thermal compliance on `H¹₀((-1, 1)^2)` for `k₁ = 2`, `k₂ = 1`, and a four-quadrant design. -/
def luneauCompliance (θ_vec : Fin 4 → ℝ) (hθ : ∀ i, θ_vec i ∈ Icc 0 1) : ℝ :=
  thermalCompliance isBounded_luneauOpenDomain zero_lt_two zero_lt_one
    (feDesignField luneauOpenQuadElem θ_vec)
    (feDesignField_measurable luneauOpenQuadElem_measurableSet θ_vec).aestronglyMeasurable
    (fun x _ ↦ feDesignField_mem_Icc luneauOpenQuadElem_pairwise_disjoint hθ x) luneauHeatSourceLp
/-- **Strict positivity of thermal compliance on `H¹₀((-1, 1)^2)`** for any design `θ_vec`. -/
theorem luneauThermalCompliance_pos (θ_vec : Fin 4 → ℝ) (hθ_vec : ∀ i, θ_vec i ∈ Icc 0 1) :
    0 < luneauCompliance θ_vec hθ_vec := by
  have h0_mem : ({(0 : Plane2D)} : Set Plane2D) ⊆ luneauOpenDomain := by
    rw [singleton_subset_iff]
    simp only [luneauOpenDomain, Opens.coe_mk, mem_ofPred_eq, PiLp.zero_apply, mem_Ioo]; norm_num
  obtain ⟨ψ, hψ, hψ_range, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    isCompact_singleton.exists_contDiff_cutoff luneauOpenDomain.isOpen h0_mem
  let φ : 𝓓(luneauOpenDomain, ℝ) := ⟨ψ, hψ, hψ_cpt, hψ_tsupp⟩
  let θ := feDesignField luneauOpenQuadElem θ_vec
  have hθm := (feDesignField_measurable luneauOpenQuadElem_measurableSet θ_vec).aestronglyMeasurable
    (μ := volume.restrict luneauOpenDomain)
  have hθb : ∀ x ∈ luneauOpenDomain, θ x ∈ Icc 0 1 :=
    fun x _ ↦ feDesignField_mem_Icc luneauOpenQuadElem_pairwise_disjoint hθ_vec x
  have hpair := (isWeakSolutionDirichlet_twoMaterialWeakSol isBounded_luneauOpenDomain zero_lt_two
    zero_lt_one θ hθm hθb luneauHeatSourceLp).energyFormH1_ofTestFunctionₗ φ
  let g : Plane2D → ℝ := fun x ↦ luneauHeatSource x * ψ x
  have hrhs_eq : (∫ x in luneauOpenDomain, luneauHeatSourceLp x * φ x) =
      ∫ x in luneauOpenDomain, g x := by
    refine integral_congr_ae ?_; filter_upwards [memLp_luneauHeatSource.coeFn_toLp] with x hx
    dsimp only [g]; rw [luneauHeatSourceLp, hx]; rfl
  have hg_cont : Continuous g := continuous_luneauHeatSource.mul hψ.continuous
  have hg_nn : 0 ≤ g := fun x ↦
    mul_nonneg (luneauHeatSource_nonneg x) (hψ_range (mem_range_self x)).1
  have hψ0 : ψ 0 = 1 := interior_subset (hψ_one (mem_singleton 0))
  have hg0 : g 0 ≠ 0 := by simp only [g, hψ0, luneauHeatSource, PiLp.zero_apply, abs_zero]; norm_num
  have hrhs_pos : 0 < ∫ x in luneauOpenDomain, g x :=
    (hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψ_cpt.mul_left hg_nn hg0).trans_le
      (setIntegral_tsupport.symm.trans_le (setIntegral_mono_set
        (hg_cont.integrable_of_hasCompactSupport hψ_cpt.mul_left).integrableOn
        (Eventually.of_forall hg_nn)
        (Eventually.of_forall fun x (hx : x ∈ tsupport g) ↦
          hψ_tsupp (tsupport_mul_subset_right hx))))
  let u := twoMaterialWeakSol isBounded_luneauOpenDomain zero_lt_two zero_lt_one θ hθm hθb
    luneauHeatSourceLp
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    change energyFormH1 _ 0 0 (u : W1p volume luneauOpenDomain 2) _ = _ at hpair
    rw [hu0, Submodule.coe_zero, energyFormH1_zero_left, hrhs_eq] at hpair; linarith
  rw [luneauCompliance, thermalCompliance_def,
    ← energyFormH1L0_apply (memLp_twoMaterialEnergyIntegrand zero_lt_two zero_lt_one hθm hθb)]
  exact mul_pos (by positivity) (apply_self_pos_of_ne_zero (isCoercive_twoMaterial_of_isBounded
    isBounded_luneauOpenDomain zero_lt_two zero_lt_one hθm hθb) hu_ne)
/-- **Concrete 2D non-vacuity of constrained thermal design** on `feDesignCube 4`. -/
theorem exists_luneauConstrainedMinimizer {Emax : ℝ}
    (hEmax : luneauCompliance (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) ≤ Emax) :
    ∃ (θStar : EuclideanSpace ℝ (Fin 4)) (hθ : θStar ∈ feDesignCube 4),
      IsConstrainedMinimizer (feDesignCube 4)
        (feVolumeObjective volume (luneauOpenDomain : Set Plane2D) luneauOpenQuadElem)
        (thermalConstraint isBounded_luneauOpenDomain zero_lt_two zero_lt_one
          luneauOpenQuadElem_pairwise_disjoint luneauOpenQuadElem_measurableSet
          luneauHeatSourceLp Emax) θStar ∧ 0 < luneauCompliance θStar hθ := by
  let θOne : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ ↦ 1
  have hθOne : θOne ∈ feDesignCube 4 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hFeas : θOne ∈ feasibleSet (feDesignCube 4) (thermalConstraint isBounded_luneauOpenDomain
      zero_lt_two zero_lt_one luneauOpenQuadElem_pairwise_disjoint luneauOpenQuadElem_measurableSet
      luneauHeatSourceLp Emax) := by
    rw [mem_feasibleSet_iff, thermalConstraint_of_mem_feDesignCube isBounded_luneauOpenDomain
      zero_lt_two zero_lt_one luneauOpenQuadElem_pairwise_disjoint luneauOpenQuadElem_measurableSet
      luneauHeatSourceLp Emax hθOne]
    exact ⟨hθOne, sub_nonpos.mpr hEmax⟩
  obtain ⟨θStar, hMin⟩ := exists_isConstrainedMinimizer_thermalDesign isBounded_luneauOpenDomain
    zero_lt_two zero_lt_one luneauOpenQuadElem_pairwise_disjoint luneauOpenQuadElem_measurableSet
    luneauHeatSourceLp luneauOpenQuadElem_iUnion volume_luneauOpenQuadElem_ne_top ⟨θOne, hFeas⟩
  have hθ : θStar ∈ feDesignCube 4 := (isConstrainedMinimizer_iff.mp hMin).1.1
  exact ⟨θStar, hθ, hMin, luneauThermalCompliance_pos θStar hθ⟩
end Luneau2D
end ThermalDesign
end Papers.arxiv_2403_15678
