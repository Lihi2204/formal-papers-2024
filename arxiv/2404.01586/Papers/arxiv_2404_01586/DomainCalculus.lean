module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Spatial Domains, Function Spaces, and Spacetime Integration by Parts

This module develops the geometric and analytic domain calculus for reactive-diffusive Wasserstein
distances and mean-field control (MFC) barycenter problems on Euclidean rectangular boxes with
homogeneous Neumann boundary conditions and on closed smooth boundaryless Riemannian manifolds.

## Main declarations

* `boxDomain`, `openBoxDomain`, `unitCube3D`: closed and open Euclidean boxes and `[0, 1]^3`, with
  compactness, convexity, restriction equivalence, and volume formulas.
* `densityCone`, `IsUniformlyPosBounded`: nonnegative continuous density cone `\mathcal{M}` and
  `L^\infty` uniform almost-everywhere positivity.
* `euclidGrad`, `euclidDiv`, `IsHomogeneousNeumannBox`: gradient, divergence, and `m \cdot \nu = 0`.
* `integral_euclidDiv_eq_zero_of_neumann`,
  `integral_euclidDiv_eq_zero_of_contDiff_of_neumann`,
  `integral_mul_euclidDiv_eq_neg_integral_inner_euclidGrad`: box divergence theorem and spatial
  integration by parts under homogeneous Neumann boundary conditions.
* `sineNeumannFlux3D`, `integral_euclidDiv_sineNeumannFlux3D`: smooth nonzero 3D Neumann flux on
  `[0, 1]^3` with vanishing divergence integral.
* `spacetimeBoxIntegral`, `sliceBoxPairing`, `spacetimeBoxIntegral_time_ibp`,
  `spacetimeBoxIntegral_ibp`: spacetime/slice pairings and spacetime IBP.
* `manifold_integral_divergence_eq_zero`,
  `manifold_integral_mul_divergence_eq_neg_integral_inner_mgradient`,
  `spacetimeManifold_time_ibp`, `spacetimeManifold_ibp`: closed-manifold divergence theorem and
  spacetime integration by parts requiring no boundary condition (`\partial M = \emptyset`).

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.1, eq. `(2.2)` (`\mathcal{M}`), eq. `(2.3)`:
  `boxDomain`, `unitCube3D`, `densityCone`, `euclidGrad`, `euclidDiv`, `IsHomogeneousNeumannBox`,
  `integral_euclidDiv_eq_zero_of_neumann`, `manifold_integral_divergence_eq_zero`.
* `arXiv:2404.01586v1`, Section 2.3, saddle-point IBP between `\label{uncon0}` and `\label{uncon1}`:
  `spacetimeBoxIntegral`, `sliceBoxPairing`, `spacetimeBoxIntegral_time_ibp`,
  `spacetimeBoxIntegral_ibp`, `spacetimeManifold_ibp`.
* `arXiv:2404.01586v1`, Section 2.3, uniform positivity:
  `IsUniformlyPosBounded`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open Bundle MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Euclidean box domains, unit cube, density cone, and positive bounded densities -/

section BoxDomains

variable {d : ℕ}

/-- Closed axis-aligned rectangular box `\prod_{j=1}^d [a_j, b_j]` in `EuclideanSpace ℝ (Fin d)`. -/
def boxDomain (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, x j ∈ Set.Icc (a j) (b j)}
theorem boxDomain_def (a b : Fin d → ℝ) :
    boxDomain a b = {x | ∀ j, x j ∈ Set.Icc (a j) (b j)} := by rfl
@[simp, grind =] theorem mem_boxDomain_iff {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxDomain a b ↔ ∀ j, x j ∈ Set.Icc (a j) (b j) := by rfl

private theorem preimage_toLp_boxDomain (a b : Fin d → ℝ) :
    (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' boxDomain a b = Set.Icc a b := by
  ext x; simp only [Set.mem_preimage, mem_boxDomain_iff, Set.mem_Icc]; exact forall_and

/-- Every closed rectangular box in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_boxDomain (a b : Fin d → ℝ) : IsCompact (boxDomain a b) := by
  have himg : (@WithLp.toLp 2 (Fin d → ℝ)) '' Set.Icc a b = boxDomain a b := by
    ext x; exact ⟨fun ⟨_, hy, h⟩ j ↦ h ▸ ⟨hy.1 j, hy.2 j⟩,
      fun hx ↦ ⟨x.ofLp, ⟨fun j ↦ (hx j).1, fun j ↦ (hx j).2⟩, WithLp.toLp_ofLp 2 x⟩⟩
  exact himg ▸ isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
/-- Every closed rectangular box in `EuclideanSpace ℝ (Fin d)` is closed. -/
theorem isClosed_boxDomain (a b : Fin d → ℝ) : IsClosed (boxDomain a b) :=
  (isCompact_boxDomain a b).isClosed
/-- Every closed rectangular box in `EuclideanSpace ℝ (Fin d)` is measurable. -/
theorem measurableSet_boxDomain (a b : Fin d → ℝ) : MeasurableSet (boxDomain a b) :=
  (isClosed_boxDomain a b).measurableSet
/-- Every closed rectangular box in `EuclideanSpace ℝ (Fin d)` is convex. -/
theorem convex_boxDomain (a b : Fin d → ℝ) : Convex ℝ (boxDomain a b) := by
  have hpre : boxDomain a b = (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap ⁻¹' Set.Icc a b := by
    ext x; simp only [mem_boxDomain_iff, Set.mem_preimage, Set.mem_Icc]; exact forall_and
  exact hpre ▸ (convex_Icc a b).linear_preimage _
/-- A closed rectangular box `boxDomain a b` is nonempty whenever `a j ≤ b j` for all `j`. -/
theorem nonempty_boxDomain {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) : (boxDomain a b).Nonempty :=
  ⟨WithLp.toLp 2 a, fun j ↦ Set.left_mem_Icc.mpr (hab j)⟩
/-- The `ℝ≥0∞`-valued Lebesgue volume of `boxDomain a b` is `\prod_j (b_j - a_j)` when `a ≤ b`. -/
theorem volume_boxDomain {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    volume (boxDomain a b) = ENNReal.ofReal (∏ j, (b j - a j)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_boxDomain a b).nullMeasurableSet,
    preimage_toLp_boxDomain, Real.volume_Icc_pi,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ sub_nonneg.mpr (hab j)]
/-- The real restricted Lebesgue volume of `boxDomain a b` is `\prod_j (b_j - a_j)` when `a ≤ b`. -/
theorem volume_real_boxDomain {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    (volume.restrict (boxDomain a b)).real Set.univ = ∏ j, (b j - a j) := by
  rw [Measure.real_def, Measure.restrict_apply_univ, volume_boxDomain hab,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab j))]
/-- A nondegenerate rectangular box (`a j < b j` for all `j`) has strictly positive real volume. -/
theorem volume_real_boxDomain_pos {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    0 < (volume.restrict (boxDomain a b)).real Set.univ := by
  rw [volume_real_boxDomain fun j ↦ (hab j).le]; exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)

/-- Open axis-aligned rectangular box `\prod_{j=1}^d (a_j, b_j)` in `EuclideanSpace ℝ (Fin d)`. -/
def openBoxDomain (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, x j ∈ Set.Ioo (a j) (b j)}
theorem openBoxDomain_def (a b : Fin d → ℝ) :
    openBoxDomain a b = {x | ∀ j, x j ∈ Set.Ioo (a j) (b j)} := by rfl
@[simp, grind =] theorem mem_openBoxDomain_iff {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openBoxDomain a b ↔ ∀ j, x j ∈ Set.Ioo (a j) (b j) := by rfl
/-- Every open rectangular box in `EuclideanSpace ℝ (Fin d)` is open. -/
theorem isOpen_openBoxDomain (a b : Fin d → ℝ) : IsOpen (openBoxDomain a b) := by
  have hpre : openBoxDomain a b =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)) := by
    ext x; simp [mem_openBoxDomain_iff]
  exact hpre ▸ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
/-- The open rectangular box is contained in the corresponding closed rectangular box. -/
theorem openBoxDomain_subset_boxDomain (a b : Fin d → ℝ) : openBoxDomain a b ⊆ boxDomain a b :=
  fun _ hx j ↦ Set.Ioo_subset_Icc_self (hx j)

/-- Restricting `volume` to `openBoxDomain a b` agrees with restricting to `boxDomain a b`. -/
theorem restrict_openBoxDomain_eq_restrict_boxDomain (a b : Fin d → ℝ) :
    volume.restrict (openBoxDomain a b) = volume.restrict (boxDomain a b) := by
  apply Measure.restrict_congr_set; rw [ae_eq_set]
  have hsub : openBoxDomain a b \ boxDomain a b = ∅ := by
    ext x; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx h ↦ h (openBoxDomain_subset_boxDomain a b hx)
  refine ⟨by simp [hsub], ?_⟩
  have hmeas : MeasurableSet (boxDomain a b \ openBoxDomain a b) :=
    (measurableSet_boxDomain a b).diff (isOpen_openBoxDomain a b).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' (boxDomain a b \ openBoxDomain a b) =
      Set.Icc a b \ Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_sdiff, mem_boxDomain_iff, mem_openBoxDomain_iff,
      Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_true_left, forall_and]; rfl
  rw [hpre, volume_pi]; exact (ae_eq_set.mp Measure.univ_pi_Ioo_ae_eq_Icc).2

end BoxDomains

/-- The three-dimensional unit cube `[0, 1]^3` in `EuclideanSpace ℝ (Fin 3)`. -/
def unitCube3D : Set (EuclideanSpace ℝ (Fin 3)) := boxDomain 0 1
theorem unitCube3D_def : unitCube3D = boxDomain 0 1 := by rfl
@[simp, grind =] theorem mem_unitCube3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCube3D ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- The three-dimensional unit cube `[0, 1]^3` is compact. -/
theorem isCompact_unitCube3D : IsCompact unitCube3D := isCompact_boxDomain 0 1
/-- The three-dimensional unit cube `[0, 1]^3` is nonempty. -/
theorem nonempty_unitCube3D : unitCube3D.Nonempty := nonempty_boxDomain fun _ ↦ zero_le_one
/-- The three-dimensional unit cube `[0, 1]^3` has real Lebesgue volume equal to `1`. -/
theorem volume_real_unitCube3D : (volume.restrict unitCube3D).real Set.univ = 1 := by
  rw [unitCube3D_def, volume_real_boxDomain (a := 0) (b := 1) fun _ ↦ zero_le_one]; simp

section FunctionSpaces

/-- Convex cone `\mathcal{M} = \{\rho \in C(\Omega) : \rho \ge 0\}` of nonnegative densities. -/
def densityCone {X : Type*} [TopologicalSpace X] (Ω : Set X) : Set (X → ℝ) :=
  {ρ | ContinuousOn ρ Ω ∧ ∀ x ∈ Ω, 0 ≤ ρ x}
theorem densityCone_def {X : Type*} [TopologicalSpace X] (Ω : Set X) :
    densityCone Ω = {ρ | ContinuousOn ρ Ω ∧ ∀ x ∈ Ω, 0 ≤ ρ x} := by rfl
@[simp, grind =] theorem mem_densityCone_iff {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {ρ : X → ℝ} : ρ ∈ densityCone Ω ↔ ContinuousOn ρ Ω ∧ ∀ x ∈ Ω, 0 ≤ ρ x := by rfl
/-- The zero density belongs to `densityCone Ω`. -/
theorem zero_mem_densityCone {X : Type*} [TopologicalSpace X] (Ω : Set X) :
    (0 : X → ℝ) ∈ densityCone Ω := ⟨continuousOn_const, fun _ _ ↦ le_rfl⟩
/-- `densityCone Ω` is closed under pointwise addition. -/
theorem add_mem_densityCone {X : Type*} [TopologicalSpace X] {Ω : Set X} {ρ₁ ρ₂ : X → ℝ}
    (h₁ : ρ₁ ∈ densityCone Ω) (h₂ : ρ₂ ∈ densityCone Ω) : ρ₁ + ρ₂ ∈ densityCone Ω :=
  ⟨h₁.1.add h₂.1, fun x hx ↦ add_nonneg (h₁.2 x hx) (h₂.2 x hx)⟩
/-- `densityCone Ω` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_densityCone {X : Type*} [TopologicalSpace X] {Ω : Set X} {c : ℝ} {ρ : X → ℝ}
    (hc : 0 ≤ c) (hρ : ρ ∈ densityCone Ω) : c • ρ ∈ densityCone Ω :=
  ⟨continuousOn_const.smul hρ.1, fun x hx ↦ mul_nonneg hc (hρ.2 x hx)⟩
/-- `densityCone Ω` is a convex subset of `X → ℝ`. -/
theorem convex_densityCone {X : Type*} [TopologicalSpace X] (Ω : Set X) :
    Convex ℝ (densityCone Ω) := fun _ h₁ _ h₂ _ _ ha hb _ ↦
  add_mem_densityCone (smul_mem_densityCone ha h₁) (smul_mem_densityCone hb h₂)

/-- Essential boundedness `MemLp ρ ⊤ μ` with uniform a.e. positivity `ρ ≥ ε > 0`. -/
def IsUniformlyPosBounded {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) : Prop :=
  MemLp ρ ⊤ μ ∧ ∃ ε > 0, ∀ᵐ x ∂μ, ε ≤ ρ x
theorem isUniformlyPosBounded_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) :
    IsUniformlyPosBounded μ ρ ↔ MemLp ρ ⊤ μ ∧ ∃ ε > 0, ∀ᵐ x ∂μ, ε ≤ ρ x := by rfl
@[simp, grind =] theorem isUniformlyPosBounded_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ρ : X → ℝ} :
    IsUniformlyPosBounded μ ρ ↔ MemLp ρ ⊤ μ ∧ ∃ ε > 0, ∀ᵐ x ∂μ, ε ≤ ρ x := by rfl
/-- Every positive constant `x ↦ c` (`0 < c`) satisfies `IsUniformlyPosBounded` for any `μ`. -/
theorem isUniformlyPosBounded_const {X : Type*} [MeasurableSpace X] (μ : Measure X) {c : ℝ}
    (hc : 0 < c) : IsUniformlyPosBounded μ (fun _ ↦ c) :=
  ⟨memLp_top_const c, c, hc, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩

end FunctionSpaces

/-! ### 2. Euclidean gradient, divergence, Neumann boundary condition, and box IBP -/

section EuclideanCalculus

variable {d : ℕ}

private theorem fderiv_const_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_mul hf c
    · have hcf : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ hf <|
        (h.const_mul c⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (inv_mul_cancel_left₀ hc (f y)).symm)
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        smul_zero]

/-- Euclidean gradient `\nabla \varphi(x)` with `j`-th coordinate along `single j 1`. -/
def euclidGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)
theorem euclidGrad_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGrad φ x = WithLp.toLp 2 fun j ↦ fderiv ℝ φ x (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem euclidGrad_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    euclidGrad φ x j = fderiv ℝ φ x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem euclidGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGrad (fun _ ↦ c) x = 0 := by ext j; simp

/-- Pointwise additivity of `euclidGrad` for functions differentiable at `x`. -/
theorem euclidGrad_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    euclidGrad (fun y ↦ φ y + ψ y) x = euclidGrad φ x + euclidGrad ψ x := by
  ext j; simp only [euclidGrad_apply, PiLp.add_apply]
  change fderiv ℝ (φ + ψ) x (EuclideanSpace.single j 1) = _; rw [fderiv_add hφ hψ, add_apply]
/-- Scalar-multiple homogeneity of `euclidGrad`. -/
theorem euclidGrad_smul_const (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGrad (fun y ↦ c * φ y) x = c • euclidGrad φ x := by ext j; simp [fderiv_const_mul_real]
/-- Pairing any vector `v` with `euclidGrad φ x` reproduces `fderiv ℝ φ x v`. -/
theorem inner_euclidGrad_eq_fderiv (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ⟪v, euclidGrad φ x⟫_ℝ = fderiv ℝ φ x v := by
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real, euclidGrad_apply, mul_comm]
/-- If `φ` is `C¹`, then `euclidGrad φ` is continuous. -/
theorem continuous_euclidGrad {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (euclidGrad φ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <| continuous_pi fun _ ↦
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Euclidean divergence `\nabla \cdot m(x) = \sum_{j=1}^d \partial_j m_j(x)` on `ℝ^d`. -/
def euclidDiv (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ m y j) x (EuclideanSpace.single j 1)
theorem euclidDiv_def (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv m x = ∑ j : Fin d, fderiv ℝ (fun y ↦ m y j) x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem euclidDiv_const (v : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (fun _ ↦ v) x = 0 := by simp [euclidDiv_def]
/-- Pointwise additivity of `euclidDiv` for vector fields differentiable at `x`. -/
theorem euclidDiv_add {m₁ m₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hm₁ : DifferentiableAt ℝ m₁ x) (hm₂ : DifferentiableAt ℝ m₂ x) :
    euclidDiv (fun y ↦ m₁ y + m₂ y) x = euclidDiv m₁ x + euclidDiv m₂ x := by
  simp only [euclidDiv_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have h₁ : DifferentiableAt ℝ (fun y ↦ m₁ y j) x := pj.differentiableAt.comp x hm₁
  have h₂ : DifferentiableAt ℝ (fun y ↦ m₂ y j) x := pj.differentiableAt.comp x hm₂
  simp only [PiLp.add_apply]
  change fderiv ℝ ((fun y ↦ m₁ y j) + (fun y ↦ m₂ y j)) x (EuclideanSpace.single j 1) = _
  rw [fderiv_add h₁ h₂, add_apply]
/-- Negation rule for `euclidDiv`. -/
theorem euclidDiv_neg (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : euclidDiv (fun y ↦ -m y) x = -euclidDiv m x := by
  simp only [euclidDiv_def, PiLp.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (-(fun y ↦ m y j)) x (EuclideanSpace.single j 1) = _; rw [fderiv_neg, neg_apply]
/-- Constant scalar multiplication rule for `euclidDiv`. -/
theorem euclidDiv_smul_const (c : ℝ) (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : euclidDiv (fun y ↦ c • m y) x = c * euclidDiv m x := by
  simp only [euclidDiv_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [fderiv_const_mul_real]
/-- Product rule for `euclidDiv` of `φ • m` when `φ` and `m` are differentiable at `x`. -/
theorem euclidDiv_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hm : DifferentiableAt ℝ m x) :
    euclidDiv (fun y ↦ φ y • m y) x = φ x * euclidDiv m x + ⟪m x, euclidGrad φ x⟫_ℝ := by
  simp only [euclidDiv_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, PiLp.inner_apply,
    euclidGrad_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hmj : DifferentiableAt ℝ (fun y ↦ m y j) x := pj.differentiableAt.comp x hm
  have happ := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    (fderiv_mul hφ hmj)
  simp only [add_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial] at happ ⊢
  change fderiv ℝ (φ * fun y ↦ m y j) x (EuclideanSpace.single j 1) = _; linarith
/-- If `m` is `C¹`, then `euclidDiv m` is continuous. -/
theorem continuous_euclidDiv {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 m) : Continuous (euclidDiv m) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hm).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Homogeneous Neumann boundary condition `m \cdot \nu = 0` on `boxDomain a b`. -/
def IsHomogeneousNeumannBox (a b : Fin d → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, ∀ x ∈ boxDomain a b, (x j = a j ∨ x j = b j) → m x j = 0
theorem isHomogeneousNeumannBox_def (a b : Fin d → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsHomogeneousNeumannBox a b m ↔
      ∀ j : Fin d, ∀ x ∈ boxDomain a b, (x j = a j ∨ x j = b j) → m x j = 0 := by rfl
/-- The zero vector field satisfies `IsHomogeneousNeumannBox a b`. -/
theorem isHomogeneousNeumannBox_zero (a b : Fin d → ℝ) : IsHomogeneousNeumannBox a b 0 :=
  fun _ _ _ _ ↦ rfl

section NeumannOps
variable {a b : Fin d → ℝ} {m m₁ m₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
@[simp, grind =] theorem isHomogeneousNeumannBox_iff :
    IsHomogeneousNeumannBox a b m ↔
      ∀ j : Fin d, ∀ x ∈ boxDomain a b, (x j = a j ∨ x j = b j) → m x j = 0 := by rfl
/-- Pointwise sums preserve `IsHomogeneousNeumannBox a b`. -/
theorem IsHomogeneousNeumannBox.add (h₁ : IsHomogeneousNeumannBox a b m₁)
    (h₂ : IsHomogeneousNeumannBox a b m₂) : IsHomogeneousNeumannBox a b (fun x ↦ m₁ x + m₂ x) :=
  fun j x hx hf ↦ by simp [h₁ j x hx hf, h₂ j x hx hf]
/-- Pointwise negation preserves `IsHomogeneousNeumannBox a b`. -/
theorem IsHomogeneousNeumannBox.neg (h : IsHomogeneousNeumannBox a b m) :
    IsHomogeneousNeumannBox a b (fun x ↦ -m x) := fun j x hx hf ↦ by simp [h j x hx hf]
/-- Scalar multiplication by any function preserves `IsHomogeneousNeumannBox a b`. -/
theorem IsHomogeneousNeumannBox.smul_fun (h : IsHomogeneousNeumannBox a b m)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : IsHomogeneousNeumannBox a b (fun x ↦ g x • m x) :=
  fun j x hx hf ↦ by simp [h j x hx hf]
end NeumannOps

private theorem insertNth_toLp_mem_boxDomain {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i))
    {y : Fin n → ℝ} (hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    WithLp.toLp 2 (i.insertNth c y) ∈ boxDomain a b := fun j ↦
  i.succAboveCases (by simpa using hc)
    (fun k ↦ by simp only [Fin.insertNth_apply_succAbove]; exact ⟨hy.1 k, hy.2 k⟩) j

/-- **Divergence theorem under homogeneous Neumann boundary conditions** on `boxDomain a b`:
for `a ≤ b`, if `m` is continuous on `boxDomain a b`, differentiable on `openBoxDomain a b`, has
integrable divergence, and satisfies `IsHomogeneousNeumannBox a b m`, its divergence integrates
to zero over `boxDomain a b`. -/
theorem integral_euclidDiv_eq_zero_of_neumann {a b : Fin d → ℝ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hab : ∀ j, a j ≤ b j)
    (hmc : ContinuousOn m (boxDomain a b))
    (hmd : ∀ x ∈ openBoxDomain a b, DifferentiableAt ℝ m x)
    (hmi : IntegrableOn (euclidDiv m) (boxDomain a b))
    (hbc : IsHomogeneousNeumannBox a b m) :
    ∫ x in boxDomain a b, euclidDiv m x = 0 := by
  cases d with
  | zero => simp [euclidDiv_def]
  | succ n =>
    let eL := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    have hemb := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
    have hvol := PiLp.volume_preserving_toLp (Fin (n + 1))
    rw [← hvol.setIntegral_preimage_emb hemb, preimage_toLp_boxDomain]
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦ m (eL y) i
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ (fderiv ℝ (fun z ↦ m z i) (eL y)).comp eL.toContinuousLinearMap
    have hsum (y : Fin (n + 1) → ℝ) :
        euclidDiv m (WithLp.toLp 2 y) = ∑ i : Fin (n + 1), f' i y (Pi.single i 1) := rfl
    simp_rw [hsum]
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab f f'
      ∅ Set.countable_empty
      (fun i ↦ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous
        |>.comp_continuousOn hmc).comp eL.continuous.continuousOn fun y hy j ↦ ⟨hy.1 j, hy.2 j⟩)
      (fun y hy i ↦ ((EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).differentiableAt.comp (eL y)
        (hmd (eL y) fun j ↦ hy.1 j (Set.mem_univ j))).hasFDerivAt.comp y eL.hasFDerivAt)
      (by simp_rw [← hsum]; rw [← preimage_toLp_boxDomain a b]
          exact (hvol.integrableOn_comp_preimage hemb).mpr hmi)
    rw [hdiv]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface_zero (c : ℝ) (hc : c ∈ Set.Icc (a i) (b i)) (hca : c = a i ∨ c = b i) :
        ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth c y) = 0 := by
      have hzero : EqOn (fun y ↦ f i (i.insertNth c y)) (fun _ ↦ (0 : ℝ))
          (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := fun y hy ↦
        hbc i (WithLp.toLp 2 (i.insertNth c y)) (insertNth_toLp_mem_boxDomain i hc hy)
          (by simpa using hca)
      rw [setIntegral_congr_fun measurableSet_Icc hzero, integral_zero]
    rw [hface_zero (b i) (Set.right_mem_Icc.mpr (hab i)) (Or.inr rfl),
      hface_zero (a i) (Set.left_mem_Icc.mpr (hab i)) (Or.inl rfl), sub_zero]

/-- **Divergence theorem for `C¹` vector fields** under `IsHomogeneousNeumannBox a b m`. -/
theorem integral_euclidDiv_eq_zero_of_contDiff_of_neumann {a b : Fin d → ℝ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hab : ∀ j, a j ≤ b j)
    (hm : ContDiff ℝ 1 m) (hbc : IsHomogeneousNeumannBox a b m) :
    ∫ x in boxDomain a b, euclidDiv m x = 0 :=
  integral_euclidDiv_eq_zero_of_neumann hab hm.continuous.continuousOn
    (fun x _ ↦ hm.differentiable one_ne_zero x)
    ((continuous_euclidDiv hm).continuousOn.integrableOn_compact (isCompact_boxDomain a b)) hbc

/-- **Integration by parts on `boxDomain a b`** under homogeneous Neumann boundary conditions:
for `C¹` fields `φ` and `m` with `IsHomogeneousNeumannBox a b m`,
`\int_\Omega \varphi (\nabla \cdot m)\,dx = -\int_\Omega \langle m, \nabla \varphi \rangle\,dx`. -/
theorem integral_mul_euclidDiv_eq_neg_integral_inner_euclidGrad {a b : Fin d → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hab : ∀ j, a j ≤ b j) (hφ : ContDiff ℝ 1 φ) (hm : ContDiff ℝ 1 m)
    (hbc : IsHomogeneousNeumannBox a b m) :
    ∫ x in boxDomain a b, φ x * euclidDiv m x =
      -∫ x in boxDomain a b, ⟪m x, euclidGrad φ x⟫_ℝ := by
  have hzero : ∫ x in boxDomain a b, euclidDiv (fun y ↦ φ y • m y) x = 0 :=
    integral_euclidDiv_eq_zero_of_contDiff_of_neumann hab (hφ.smul hm) (hbc.smul_fun φ)
  have hpt : euclidDiv (fun y ↦ φ y • m y) =
      fun x ↦ φ x * euclidDiv m x + ⟪m x, euclidGrad φ x⟫_ℝ :=
    funext fun x ↦ euclidDiv_smul (hφ.differentiable one_ne_zero x)
      (hm.differentiable one_ne_zero x)
  have hint₁ : IntegrableOn (fun x ↦ φ x * euclidDiv m x) (boxDomain a b) :=
    (hφ.continuous.mul (continuous_euclidDiv hm)).continuousOn.integrableOn_compact
      (isCompact_boxDomain a b)
  have hint₂ : IntegrableOn (fun x ↦ ⟪m x, euclidGrad φ x⟫_ℝ) (boxDomain a b) :=
    (Continuous.inner (𝕜 := ℝ) hm.continuous
      (continuous_euclidGrad hφ)).continuousOn.integrableOn_compact (isCompact_boxDomain a b)
  rw [hpt, integral_add hint₁ hint₂] at hzero; exact eq_neg_of_add_eq_zero_left hzero

end EuclideanCalculus

section Benchmark3D

/-- Smooth nonzero 3D benchmark flux `x \mapsto (\sin(\pi x_0), 0, 0)` on `[0, 1]^3`. -/
def sineNeumannFlux3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * x 0), 0, 0]
theorem sineNeumannFlux3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    sineNeumannFlux3D x = WithLp.toLp 2 ![Real.sin (Real.pi * x 0), 0, 0] := by rfl
@[simp, grind =] theorem sineNeumannFlux3D_apply (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    sineNeumannFlux3D x j = (![Real.sin (Real.pi * x 0), 0, 0] : Fin 3 → ℝ) j := by rfl

/-- `sineNeumannFlux3D` is `C¹` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_sineNeumannFlux3D : ContDiff ℝ 1 sineNeumannFlux3D := by
  let eL := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  change ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 3) ↦ eL ![Real.sin (Real.pi * x 0), 0, 0]
  refine eL.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  fin_cases j
  · let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact Real.contDiff_sin.comp (contDiff_const.mul p0.contDiff)
  · exact contDiff_const
  · exact contDiff_const

/-- `sineNeumannFlux3D` satisfies the homogeneous Neumann boundary condition on `[0, 1]^3`. -/
theorem isHomogeneousNeumannBox_sineNeumannFlux3D :
    IsHomogeneousNeumannBox 0 1 sineNeumannFlux3D := by
  intro j x _ hface; fin_cases j
  · simp only [Fin.zero_eta, sineNeumannFlux3D_apply, Matrix.cons_val_zero]
    rcases hface with h0 | h1
    · have hx0 : x 0 = 0 := h0; simp [hx0]
    · have hx1 : x 0 = 1 := h1; simp [hx1]
  · simp
  · simp

/-- `sineNeumannFlux3D` is nonvanishing at the midpoint `(1/2, 1/2, 1/2)` of `unitCube3D`. -/
theorem sineNeumannFlux3D_midpoint_ne_zero :
    sineNeumannFlux3D (WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]) ≠ 0 := by
  intro h
  have h0 : sineNeumannFlux3D (WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]) 0 = 0 := by rw [h]; rfl
  simp only [sineNeumannFlux3D_apply, Matrix.cons_val_zero] at h0
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two] at h0; exact one_ne_zero h0

/-- The divergence of `sineNeumannFlux3D` integrates to zero over `unitCube3D`. -/
theorem integral_euclidDiv_sineNeumannFlux3D :
    ∫ x in unitCube3D, euclidDiv sineNeumannFlux3D x = 0 :=
  unitCube3D_def ▸ integral_euclidDiv_eq_zero_of_contDiff_of_neumann (fun _ ↦ zero_le_one)
    contDiff_sineNeumannFlux3D isHomogeneousNeumannBox_sineNeumannFlux3D

end Benchmark3D

/-! ### 3. Spacetime box pairings and spacetime integration by parts -/

private theorem time_ibp_of_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] {T : ℝ} {ρ φ : ℝ → X → ℝ} (hT : 0 ≤ T)
    (hdρ : ∀ x, Differentiable ℝ (fun s ↦ ρ s x)) (hdφ : ∀ x, Differentiable ℝ (fun s ↦ φ s x))
    (hcont_t : ∀ x, Continuous (fun t ↦
      deriv (fun s ↦ ρ s x) t * φ t x + ρ t x * deriv (fun s ↦ φ s x) t))
    (hi₁ : Integrable (Function.uncurry fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x)
      ((volume.restrict (Set.Icc 0 T)).prod ν))
    (hi₂ : Integrable (Function.uncurry fun t x ↦ ρ t x * deriv (fun s ↦ φ s x) t)
      ((volume.restrict (Set.Icc 0 T)).prod ν))
    (hi₁₂ : Integrable (Function.uncurry fun t x ↦
      deriv (fun s ↦ ρ s x) t * φ t x + ρ t x * deriv (fun s ↦ φ s x) t)
      ((volume.restrict (Set.Icc 0 T)).prod ν))
    (hsliceT : Integrable (fun x ↦ ρ T x * φ T x) ν)
    (hslice0 : Integrable (fun x ↦ ρ 0 x * φ 0 x) ν) :
    (∫ t in Set.Icc 0 T, ∫ x, deriv (fun s ↦ ρ s x) t * φ t x ∂ν) =
      (∫ x, ρ T x * φ T x ∂ν) - (∫ x, ρ 0 x * φ 0 x ∂ν) -
        ∫ t in Set.Icc 0 T, ∫ x, ρ t x * deriv (fun s ↦ φ s x) t ∂ν := by
  have hsum :
      (∫ t in Set.Icc 0 T, ∫ x, deriv (fun s ↦ ρ s x) t * φ t x ∂ν) +
        (∫ t in Set.Icc 0 T, ∫ x, ρ t x * deriv (fun s ↦ φ s x) t ∂ν) =
      (∫ x, ρ T x * φ T x ∂ν) - ∫ x, ρ 0 x * φ 0 x ∂ν := by
    have hadd_int := (integral_integral_add hi₁ hi₂).symm
    have hswap_int := integral_integral_swap hi₁₂
    dsimp only [Function.uncurry] at hadd_int hswap_int; rw [hadd_int, hswap_int]
    have hftc (x : X) :
        (∫ t in Set.Icc 0 T,
          (deriv (fun s ↦ ρ s x) t * φ t x + ρ t x * deriv (fun s ↦ φ s x) t)) =
          ρ T x * φ T x - ρ 0 x * φ 0 x := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT]
      have hder : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s ↦ ρ s x * φ s x)
          (deriv (fun s ↦ ρ s x) t * φ t x + ρ t x * deriv (fun s ↦ φ s x) t) t := fun t _ ↦
        ((hdρ x t).hasDerivAt).fun_mul ((hdφ x t).hasDerivAt)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((hcont_t x).intervalIntegrable 0 T)
    simp_rw [hftc]; exact integral_sub hsliceT hslice0
  linarith

section SpacetimeBox
variable {d : ℕ}

/-- Iterated spacetime integral `\int_0^T \int_{\mathrm{boxDomain}(a,b)} f(t, x)\,dx\,dt`. -/
def spacetimeBoxIntegral (T : ℝ) (a b : Fin d → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, f t x
theorem spacetimeBoxIntegral_def (T : ℝ) (a b : Fin d → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    spacetimeBoxIntegral T a b f = ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, f t x := by rfl

private theorem integrable_prod_of_integrableOn_spacetimeBox {T : ℝ} {a b : Fin d → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (Set.Icc 0 T ×ˢ boxDomain a b)) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (boxDomain a b))) := by
  rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
private theorem integrableOn_spacetimeBox_of_continuous {T : ℝ} {a b : Fin d → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous (Function.uncurry f)) :
    IntegrableOn (Function.uncurry f) (Set.Icc 0 T ×ˢ boxDomain a b) :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_boxDomain a b))

section SpacetimeLinearity
variable {T : ℝ} {a b : Fin d → ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Additivity of `spacetimeBoxIntegral` for functions integrable on the spacetime box. -/
theorem spacetimeBoxIntegral_add
    (hf : IntegrableOn (Function.uncurry f) (Set.Icc 0 T ×ˢ boxDomain a b))
    (hg : IntegrableOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b)) :
    spacetimeBoxIntegral T a b (fun t x ↦ f t x + g t x) =
      spacetimeBoxIntegral T a b f + spacetimeBoxIntegral T a b g :=
  integral_integral_add (integrable_prod_of_integrableOn_spacetimeBox hf)
    (integrable_prod_of_integrableOn_spacetimeBox hg)
/-- Subtraction rule for `spacetimeBoxIntegral` for functions integrable on the spacetime box. -/
theorem spacetimeBoxIntegral_sub
    (hf : IntegrableOn (Function.uncurry f) (Set.Icc 0 T ×ˢ boxDomain a b))
    (hg : IntegrableOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b)) :
    spacetimeBoxIntegral T a b (fun t x ↦ f t x - g t x) =
      spacetimeBoxIntegral T a b f - spacetimeBoxIntegral T a b g :=
  integral_integral_sub (integrable_prod_of_integrableOn_spacetimeBox hf)
    (integrable_prod_of_integrableOn_spacetimeBox hg)
/-- Nonnegativity of `spacetimeBoxIntegral` for pointwise nonnegative integrands. -/
theorem spacetimeBoxIntegral_nonneg
    (hf : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 ≤ f t x) :
    0 ≤ spacetimeBoxIntegral T a b f :=
  setIntegral_nonneg measurableSet_Icc fun t ht ↦
    setIntegral_nonneg (measurableSet_boxDomain a b) fun x hx ↦ hf t ht x hx
end SpacetimeLinearity

/-- Negation rule for `spacetimeBoxIntegral`. -/
theorem spacetimeBoxIntegral_neg (T : ℝ) (a b : Fin d → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    spacetimeBoxIntegral T a b (fun t x ↦ -f t x) = -spacetimeBoxIntegral T a b f := by
  simp_rw [spacetimeBoxIntegral_def, integral_neg]
/-- Constant scalar factor rule for `spacetimeBoxIntegral`. -/
theorem spacetimeBoxIntegral_const_mul (T : ℝ) (a b : Fin d → ℝ) (c : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    spacetimeBoxIntegral T a b (fun t x ↦ c * f t x) = c * spacetimeBoxIntegral T a b f := by
  simp_rw [spacetimeBoxIntegral_def, integral_const_mul]

/-- Spatial `L^2` slice pairing `\langle g, h \rangle = \int_\Omega g h` on `boxDomain a b`. -/
def sliceBoxPairing (a b : Fin d → ℝ) (g h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in boxDomain a b, g x * h x
theorem sliceBoxPairing_def (a b : Fin d → ℝ) (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceBoxPairing a b g h = ∫ x in boxDomain a b, g x * h x := by rfl
/-- Symmetry of `sliceBoxPairing`. -/
theorem sliceBoxPairing_comm (a b : Fin d → ℝ) (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceBoxPairing a b g h = sliceBoxPairing a b h g := by simp_rw [sliceBoxPairing_def, mul_comm]

section SliceLinearity
variable {a b : Fin d → ℝ}
/-- Left additivity of `sliceBoxPairing` under integrability on `boxDomain a b`. -/
theorem sliceBoxPairing_add_left {g₁ g₂ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hi₁ : IntegrableOn (fun x ↦ g₁ x * h x) (boxDomain a b))
    (hi₂ : IntegrableOn (fun x ↦ g₂ x * h x) (boxDomain a b)) :
    sliceBoxPairing a b (fun x ↦ g₁ x + g₂ x) h =
      sliceBoxPairing a b g₁ h + sliceBoxPairing a b g₂ h := by
  simp_rw [sliceBoxPairing_def, add_mul]; exact integral_add hi₁ hi₂
/-- Right additivity of `sliceBoxPairing` under integrability on `boxDomain a b`. -/
theorem sliceBoxPairing_add_right {g h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hi₁ : IntegrableOn (fun x ↦ g x * h₁ x) (boxDomain a b))
    (hi₂ : IntegrableOn (fun x ↦ g x * h₂ x) (boxDomain a b)) :
    sliceBoxPairing a b g (fun x ↦ h₁ x + h₂ x) =
      sliceBoxPairing a b g h₁ + sliceBoxPairing a b g h₂ := by
  simp_rw [sliceBoxPairing_def, mul_add]; exact integral_add hi₁ hi₂
/-- Left subtraction rule for `sliceBoxPairing`. -/
theorem sliceBoxPairing_sub_left {g₁ g₂ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hi₁ : IntegrableOn (fun x ↦ g₁ x * h x) (boxDomain a b))
    (hi₂ : IntegrableOn (fun x ↦ g₂ x * h x) (boxDomain a b)) :
    sliceBoxPairing a b (fun x ↦ g₁ x - g₂ x) h =
      sliceBoxPairing a b g₁ h - sliceBoxPairing a b g₂ h := by
  simp_rw [sliceBoxPairing_def, sub_mul]; exact integral_sub hi₁ hi₂
/-- Right subtraction rule for `sliceBoxPairing`. -/
theorem sliceBoxPairing_sub_right {g h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hi₁ : IntegrableOn (fun x ↦ g x * h₁ x) (boxDomain a b))
    (hi₂ : IntegrableOn (fun x ↦ g x * h₂ x) (boxDomain a b)) :
    sliceBoxPairing a b g (fun x ↦ h₁ x - h₂ x) =
      sliceBoxPairing a b g h₁ - sliceBoxPairing a b g h₂ := by
  simp_rw [sliceBoxPairing_def, mul_sub]; exact integral_sub hi₁ hi₂
/-- Nonnegativity of `sliceBoxPairing` when `g x * h x ≥ 0` on `boxDomain a b`. -/
theorem sliceBoxPairing_nonneg {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgh : ∀ x ∈ boxDomain a b, 0 ≤ g x * h x) : 0 ≤ sliceBoxPairing a b g h := by
  rw [sliceBoxPairing_def]; exact setIntegral_nonneg (measurableSet_boxDomain a b) hgh
end SliceLinearity

section SliceScalar
variable (a b : Fin d → ℝ)
/-- Left negation rule for `sliceBoxPairing`. -/
theorem sliceBoxPairing_neg_left (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceBoxPairing a b (fun x ↦ -g x) h = -sliceBoxPairing a b g h := by
  simp_rw [sliceBoxPairing_def, neg_mul, integral_neg]
/-- Right negation rule for `sliceBoxPairing`. -/
theorem sliceBoxPairing_neg_right (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceBoxPairing a b g (fun x ↦ -h x) = -sliceBoxPairing a b g h := by
  simp_rw [sliceBoxPairing_def, mul_neg, integral_neg]
/-- Left scalar multiplication rule for `sliceBoxPairing`. -/
theorem sliceBoxPairing_const_mul_left (c : ℝ) (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceBoxPairing a b (fun x ↦ c * g x) h = c * sliceBoxPairing a b g h := by
  simp_rw [sliceBoxPairing_def, mul_assoc, integral_const_mul]
/-- Right scalar multiplication rule for `sliceBoxPairing`. -/
theorem sliceBoxPairing_const_mul_right (c : ℝ) (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceBoxPairing a b g (fun x ↦ c * h x) = c * sliceBoxPairing a b g h := by
  simp_rw [sliceBoxPairing_def, mul_left_comm, integral_const_mul]
/-- Self-pairing `sliceBoxPairing a b g g` is always nonnegative. -/
theorem sliceBoxPairing_self_nonneg (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ sliceBoxPairing a b g g := sliceBoxPairing_nonneg fun x _ ↦ mul_self_nonneg (g x)
end SliceScalar

private theorem continuous_uncurry_time_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × F ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, x⟩
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : F)) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
    exact (((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t hcurve).deriv
  exact heq ▸ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Temporal integration by parts** on `[0, T] \times \mathrm{boxDomain}(a, b)` for `0 ≤ T` and
`C¹` spacetime functions `ρ, φ`. -/
theorem spacetimeBoxIntegral_time_ibp {T : ℝ} {a b : Fin d → ℝ}
    {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hT : 0 ≤ T)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    spacetimeBoxIntegral T a b (fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x) =
      sliceBoxPairing a b (ρ T) (φ T) - sliceBoxPairing a b (ρ 0) (φ 0) -
        spacetimeBoxIntegral T a b (fun t x ↦ ρ t x * deriv (fun s ↦ φ s x) t) := by
  have hc₁ : Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x) :=
    (continuous_uncurry_time_deriv hρ).mul hφ.continuous
  have hc₂ : Continuous (Function.uncurry fun t x ↦ ρ t x * deriv (fun s ↦ φ s x) t) :=
    hρ.continuous.mul (continuous_uncurry_time_deriv hφ)
  have hslice (s : ℝ) : IntegrableOn (fun x ↦ ρ s x * φ s x) (boxDomain a b) :=
    ((hρ.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
      |>.integrableOn_compact (isCompact_boxDomain a b)
  simp only [spacetimeBoxIntegral_def, sliceBoxPairing_def]
  exact time_ibp_of_integrable hT
    (fun x ↦ (hρ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero)
    (fun x ↦ (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero)
    (fun x ↦ (hc₁.add hc₂).comp (continuous_id.prodMk continuous_const))
    (integrable_prod_of_integrableOn_spacetimeBox (integrableOn_spacetimeBox_of_continuous hc₁))
    (integrable_prod_of_integrableOn_spacetimeBox (integrableOn_spacetimeBox_of_continuous hc₂))
    (integrable_prod_of_integrableOn_spacetimeBox
      (integrableOn_spacetimeBox_of_continuous (hc₁.add hc₂)))
    (hslice T) (hslice 0)

private theorem continuous_uncurry_euclidDiv
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 (Function.uncurry m)) :
    Continuous (Function.uncurry fun t x ↦ euclidDiv (m t) x) := by
  have heq : (Function.uncurry fun t x ↦ euclidDiv (m t) x) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d, fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ m q.1 q.2 j) p
          (0, EuclideanSpace.single j 1) := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, euclidDiv_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hcomp := (((pj.contDiff.comp hm).differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
      hcomp.fderiv
  rw [heq]; refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hm).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Spacetime integration by parts on `boxDomain a b`** under homogeneous Neumann boundary
conditions on `[0, T]`: for `0 ≤ T`, `a ≤ b`, `C¹` spacetime fields `ρ, m, φ`, and
`IsHomogeneousNeumannBox a b (m t)` for all `t ∈ [0, T]`. -/
theorem spacetimeBoxIntegral_ibp {T : ℝ} {a b : Fin d → ℝ}
    {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hbc : ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m t)) :
    spacetimeBoxIntegral T a b
        (fun t x ↦ (deriv (fun s ↦ ρ s x) t + euclidDiv (m t) x) * φ t x) =
      sliceBoxPairing a b (ρ T) (φ T) - sliceBoxPairing a b (ρ 0) (φ 0) -
        spacetimeBoxIntegral T a b (fun t x ↦ ρ t x * deriv (fun s ↦ φ s x) t) -
        spacetimeBoxIntegral T a b (fun t x ↦ ⟪m t x, euclidGrad (φ t) x⟫_ℝ) := by
  have hi_t : IntegrableOn (Function.uncurry fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x)
      (Set.Icc 0 T ×ˢ boxDomain a b) :=
    integrableOn_spacetimeBox_of_continuous ((continuous_uncurry_time_deriv hρ).mul hφ.continuous)
  have hi_d : IntegrableOn (Function.uncurry fun t x ↦ euclidDiv (m t) x * φ t x)
      (Set.Icc 0 T ×ˢ boxDomain a b) :=
    integrableOn_spacetimeBox_of_continuous ((continuous_uncurry_euclidDiv hm).mul hφ.continuous)
  have hsplit : (fun t x ↦ (deriv (fun s ↦ ρ s x) t + euclidDiv (m t) x) * φ t x) =
      fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x + euclidDiv (m t) x * φ t x := by ext t x; ring
  rw [hsplit, spacetimeBoxIntegral_add hi_t hi_d, spacetimeBoxIntegral_time_ibp hT hρ hφ]
  have hspace : spacetimeBoxIntegral T a b (fun t x ↦ euclidDiv (m t) x * φ t x) =
      -spacetimeBoxIntegral T a b (fun t x ↦ ⟪m t x, euclidGrad (φ t) x⟫_ℝ) := by
    rw [spacetimeBoxIntegral_def, ← spacetimeBoxIntegral_neg, spacetimeBoxIntegral_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hφ_t : ContDiff ℝ 1 (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hm_t : ContDiff ℝ 1 (m t) := hm.comp (contDiff_const.prodMk contDiff_id)
    simp_rw [mul_comm (euclidDiv (m t) _)]
    rw [integral_mul_euclidDiv_eq_neg_integral_inner_euclidGrad hab hφ_t hm_t (hbc t ht),
      integral_neg]
  linarith

end SpacetimeBox

/-! ### 4. Closed smooth Riemannian surface / manifold integration by parts -/

section ClosedManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Closed-manifold divergence theorem**: on a compact smooth boundaryless Riemannian manifold
`M` (`\partial M = \emptyset`), `\int_M \mathrm{div}\,m\,dV = 0` with no boundary condition. -/
theorem manifold_integral_divergence_eq_zero {m : (x : M) → TangentSpace I x}
    (hm : ContMDiff I I.tangent 1 (T% m)) :
    ∫ x, TauCeti.Manifold.divergence I m x ∂TauCeti.riemannianVolume I M = 0 :=
  TauCeti.Manifold.integral_divergence_eq_zero hm (HasCompactSupport.of_compactSpace m)

/-- **Closed-manifold spatial integration by parts**: on compact boundaryless `M`,
`\int_M \varphi (\mathrm{div}\,m)\,dV = -\int_M \langle m, \mathrm{grad}\,\varphi \rangle\,dV`
without any boundary condition. -/
theorem manifold_integral_mul_divergence_eq_neg_integral_inner_mgradient
    {φ : M → ℝ} {m : (x : M) → TangentSpace I x}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hm : ContMDiff I I.tangent 1 (T% m)) :
    ∫ x, φ x * TauCeti.Manifold.divergence I m x ∂TauCeti.riemannianVolume I M =
      -∫ x, ⟪m x, TauCeti.Manifold.mgradient I φ x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
  rw [TauCeti.Manifold.integral_mul_divergence hφ (HasCompactSupport.of_compactSpace φ) hm]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (TauCeti.Manifold.inner_mgradient_right (m x)).symm)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem continuous_uncurry_manifold_time_deriv {g : ℝ → M → ℝ}
    (hg : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) :=
  (hg.comp (contMDiff_snd.prodMk contMDiff_fst)).continuous_deriv_prodMk.comp continuous_swap

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem integrable_spacetimeManifold_of_continuous {T : ℝ} {F : ℝ × M → ℝ}
    (hF : Continuous F) :
    Integrable F ((volume.restrict (Set.Icc 0 T)).prod (TauCeti.riemannianVolume I M)) := by
  have hint : IntegrableOn F (Set.Icc 0 T ×ˢ (Set.univ : Set M))
      (volume.prod (TauCeti.riemannianVolume I M)) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **Temporal integration by parts** on `[0, T] \times M` against `TauCeti.riemannianVolume I M`
for a compact smooth boundaryless Riemannian manifold `M`. -/
theorem spacetimeManifold_time_ibp {T : ℝ} {ρ φ : ℝ → M → ℝ} (hT : 0 ≤ T)
    (hρ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ρ))
    (hφ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry φ)) :
    (∫ t in Set.Icc 0 T, ∫ x, deriv (fun s ↦ ρ s x) t * φ t x ∂TauCeti.riemannianVolume I M) =
      (∫ x, ρ T x * φ T x ∂TauCeti.riemannianVolume I M) -
        (∫ x, ρ 0 x * φ 0 x ∂TauCeti.riemannianVolume I M) -
        ∫ t in Set.Icc 0 T, ∫ x, ρ t x * deriv (fun s ↦ φ s x) t ∂TauCeti.riemannianVolume I M := by
  have hc₁ : Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x) :=
    (continuous_uncurry_manifold_time_deriv hρ).mul hφ.continuous
  have hc₂ : Continuous (Function.uncurry fun t x ↦ ρ t x * deriv (fun s ↦ φ s x) t) :=
    hρ.continuous.mul (continuous_uncurry_manifold_time_deriv hφ)
  have hslice (s : ℝ) : Integrable (fun x ↦ ρ s x * φ s x) (TauCeti.riemannianVolume I M) :=
    ((hρ.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact time_ibp_of_integrable hT
    (fun x ↦ (contMDiff_iff_contDiff.mp
      (hρ.comp (contMDiff_id.prodMk contMDiff_const))).differentiable one_ne_zero)
    (fun x ↦ (contMDiff_iff_contDiff.mp
      (hφ.comp (contMDiff_id.prodMk contMDiff_const))).differentiable one_ne_zero)
    (fun x ↦ (hc₁.add hc₂).comp (continuous_id.prodMk continuous_const))
    (integrable_spacetimeManifold_of_continuous (I := I) (T := T) hc₁)
    (integrable_spacetimeManifold_of_continuous (I := I) (T := T) hc₂)
    (integrable_spacetimeManifold_of_continuous (I := I) (T := T) (hc₁.add hc₂))
    (hslice T) (hslice 0)

/-- **Spacetime integration by parts on a closed smooth boundaryless Riemannian manifold**:
when `\partial M = \emptyset` and `M` is compact, for `0 ≤ T` and `C¹` spacetime fields `ρ, m, φ`,
no boundary condition is needed to integrate `(\partial_t \rho + \mathrm{div}\,m)\varphi` by parts
over `[0, T] \times M`. -/
theorem spacetimeManifold_ibp {T : ℝ} {ρ φ : ℝ → M → ℝ}
    {m : ℝ → (x : M) → TangentSpace I x} (hT : 0 ≤ T)
    (hρ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ρ))
    (hm : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, m p.1 p.2⟩ : TangentBundle I M)))
    (hφ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry φ)) :
    (∫ t in Set.Icc 0 T, ∫ x,
        (deriv (fun s ↦ ρ s x) t + TauCeti.Manifold.divergence I (m t) x) * φ t x
          ∂TauCeti.riemannianVolume I M) =
      (∫ x, ρ T x * φ T x ∂TauCeti.riemannianVolume I M) -
        (∫ x, ρ 0 x * φ 0 x ∂TauCeti.riemannianVolume I M) -
        (∫ t in Set.Icc 0 T, ∫ x, ρ t x * deriv (fun s ↦ φ s x) t ∂TauCeti.riemannianVolume I M) -
        ∫ t in Set.Icc 0 T, ∫ x,
          ⟪m t x, TauCeti.Manifold.mgradient I (φ t) x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
  have hc_time : Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ ρ s x) t * φ t x) :=
    (continuous_uncurry_manifold_time_deriv hρ).mul hφ.continuous
  have hc_grad : Continuous (Function.uncurry fun t x ↦
      ⟪m t x, TauCeti.Manifold.mgradient I (φ t) x⟫_ℝ) := by
    have hmv := hφ.contMDiffOn.contMDiffOn_mvfderiv_snd_apply isOpen_univ
      (hm.of_le zero_le_one).contMDiffOn (m := 0) (by norm_num)
    exact (contMDiffOn_univ.mp hmv).continuous.congr fun ⟨t, x⟩ ↦
      (TauCeti.Manifold.inner_mgradient_right (m t x)).symm
  have hinner_eq (t : ℝ) :
      (∫ x, (deriv (fun s ↦ ρ s x) t + TauCeti.Manifold.divergence I (m t) x) * φ t x
          ∂TauCeti.riemannianVolume I M) =
        (∫ x, deriv (fun s ↦ ρ s x) t * φ t x ∂TauCeti.riemannianVolume I M) -
          ∫ x, ⟪m t x, TauCeti.Manifold.mgradient I (φ t) x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
    have hφ_t : ContMDiff I 𝓘(ℝ) 1 (φ t) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
    have hm_t : ContMDiff I I.tangent 1 (T% (m t)) := hm.comp (contMDiff_const.prodMk contMDiff_id)
    have ht₁ : Integrable (fun x ↦ deriv (fun s ↦ ρ s x) t * φ t x)
        (TauCeti.riemannianVolume I M) :=
      (hc_time.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hdiv_c : Continuous (TauCeti.Manifold.divergence I (m t)) :=
      (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
        (by norm_num) (by rw [zero_add]; exact hm_t)).continuous
    have ht₂ : Integrable (fun x ↦ φ t x * TauCeti.Manifold.divergence I (m t) x)
        (TauCeti.riemannianVolume I M) :=
      (hφ_t.continuous.mul hdiv_c).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpt : (fun x ↦ (deriv (fun s ↦ ρ s x) t + TauCeti.Manifold.divergence I (m t) x) *
        φ t x) = fun x ↦ deriv (fun s ↦ ρ s x) t * φ t x +
          φ t x * TauCeti.Manifold.divergence I (m t) x := by ext x; ring
    rw [hpt, integral_add ht₁ ht₂,
      manifold_integral_mul_divergence_eq_neg_integral_inner_mgradient hφ_t hm_t, sub_eq_add_neg]
  simp_rw [hinner_eq]
  have hi_t : IntegrableOn
      (fun t ↦ ∫ x, deriv (fun s ↦ ρ s x) t * φ t x ∂TauCeti.riemannianVolume I M) (Set.Icc 0 T) :=
    (integrable_spacetimeManifold_of_continuous (I := I) (T := T) hc_time).integral_prod_left
  have hi_g : IntegrableOn
      (fun t ↦ ∫ x, ⟪m t x, TauCeti.Manifold.mgradient I (φ t) x⟫_ℝ
        ∂TauCeti.riemannianVolume I M) (Set.Icc 0 T) :=
    (integrable_spacetimeManifold_of_continuous (I := I) (T := T) hc_grad).integral_prod_left
  rw [integral_sub hi_t hi_g, spacetimeManifold_time_ibp hT hρ hφ]

end ClosedManifold
end Papers.arxiv_2404_01586
