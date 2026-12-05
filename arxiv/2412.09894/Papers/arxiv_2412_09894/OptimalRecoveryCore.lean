module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.MaximalProjection
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Projection

/-!
# Optimal Recovery Core, Extension Constant, and Scalar Optimal Recovery

This module formalizes the abstract optimal recovery definitions (`gwce`, `IsOptimalRecovery`,
`IsNearOptimalRecovery`, `symModelSet`, `infoLowerBound`), proves the general information lower
bound (`infoLowerBound_le_gwce`, `infoLowerBound_le_iInf_gwce`), identifies the operator extension
constant with `NormedSpace.projectionConstant` (`extensionConstant_eq_projectionConstant`), and
establishes unconditional affine and origin-symmetric linear optimal recovery for scalar-valued
quantities of interest (`propApp_scalar_affine`, `propApp_scalar_linear`) from Simon Foucart,
*Optimal Prediction of Multivalued Functions from Point Samples* (`arXiv:2412.09894`, v1), under
standard Lean axioms.

## Main declarations

- `gwce`, `IsOptimalRecovery`, `IsNearOptimalRecovery`, `symModelSet`, `infoLowerBound`,
  `infoLowerBound_le_gwce`, `infoLowerBound_le_iInf_gwce`: global worst-case error, optimal and
  near-optimal recovery predicates, symmetrized model set $(\mathcal{K} - \mathcal{K})/2$, and the
  information lower bound over $\ker(\Lambda) \cap \mathcal{K}_{\mathrm{sym}}$.
- `extensionConstant`, `extensionConstant_eq_projectionConstant`: exact equality of the operator
  extension constant of any real normed space $U$ and `NormedSpace.projectionConstant ℝ U`.
- `propApp_scalar_affine`, `propApp_scalar_linear`: unconditional affine (and origin-symmetric
  linear) optimal recovery for linear functionals $\Gamma : F \to \mathbb{R}$ on convex model sets.

## Source correspondence

Corresponds to `main.tex`:
- Equation `GWCE0` and Subsection `SSecOverviewOR`: `gwce`, `IsOptimalRecovery`,
  `IsNearOptimalRecovery`, `symModelSet`, `infoLowerBound`, `infoLowerBound_le_gwce`.
- Proposition `PropApp` (Appendix, extension constant and scalar case):
  `extensionConstant_eq_projectionConstant`, `propApp_scalar_affine`, `propApp_scalar_linear`.
-/

@[expose] public section

open Module Set Filter
open scoped ENNReal NNReal Pointwise

universe u v w

namespace Papers.arxiv_2412_09894

/-! ### 1. Global Worst-Case Error and Symmetrized Information Lower Bound -/

/-- Global worst-case error $\mathrm{gwce}(\Delta) = \sup_{f \in \mathcal{K}}
\|\Gamma(f) - \Delta(\Lambda(f))\|_Z \in [0, \infty]$ of a recovery map $\Delta : Y \to Z$
for estimating $\Gamma : F \to Z$ from observations $\Lambda : F \to Y$ over a model set
$\mathcal{K} \subseteq F$. -/
noncomputable def gwce {F Y Z : Type*} [SeminormedAddCommGroup Z]
    (K : Set F) (Λ : F → Y) (Γ : F → Z) (Δ : Y → Z) : ℝ≥0∞ :=
  ⨆ f ∈ K, ‖Γ f - Δ (Λ f)‖ₑ

/-- Defining formula for `gwce`. -/
theorem gwce_def {F Y Z : Type*} [SeminormedAddCommGroup Z]
    (K : Set F) (Λ : F → Y) (Γ : F → Z) (Δ : Y → Z) :
    gwce K Λ Γ Δ = ⨆ f ∈ K, ‖Γ f - Δ (Λ f)‖ₑ :=
  rfl

/-- Over the empty model set, every recovery map has global worst-case error `0`. -/
@[simp, grind =]
theorem gwce_empty {F Y Z : Type*} [SeminormedAddCommGroup Z]
    (Λ : F → Y) (Γ : F → Z) (Δ : Y → Z) :
    gwce (∅ : Set F) Λ Γ Δ = 0 := by
  simp [gwce]

/-- Pointwise error at any element of the model set is bounded above by `gwce`. -/
theorem le_gwce_of_mem {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {Δ : Y → Z} {f : F} (hf : f ∈ K) :
    ‖Γ f - Δ (Λ f)‖ₑ ≤ gwce K Λ Γ Δ :=
  le_iSup₂ (f := fun g _ ↦ ‖Γ g - Δ (Λ g)‖ₑ) f hf

/-- Upper-bound characterization of `gwce`: `gwce K Λ Γ Δ ≤ c` holds iff every `f ∈ K` has
pointwise recovery error at most `c`. -/
theorem gwce_le_iff {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {Δ : Y → Z} {c : ℝ≥0∞} :
    gwce K Λ Γ Δ ≤ c ↔ ∀ f ∈ K, ‖Γ f - Δ (Λ f)‖ₑ ≤ c :=
  iSup₂_le_iff

/-- Monotonicity of `gwce` with respect to inclusion of model sets. -/
theorem gwce_mono {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K₁ K₂ : Set F} (hK : K₁ ⊆ K₂) (Λ : F → Y) (Γ : F → Z) (Δ : Y → Z) :
    gwce K₁ Λ Γ Δ ≤ gwce K₂ Λ Γ Δ :=
  gwce_le_iff.2 fun _ hf ↦ le_gwce_of_mem (hK hf)

/-- A recovery map $\Delta_0 : Y \to Z$ is **optimal** over $\mathcal{K}$ if its global worst-case
error is minimal among all (possibly nonlinear) recovery maps $\Delta : Y \to Z$. -/
def IsOptimalRecovery {F Y Z : Type*} [SeminormedAddCommGroup Z]
    (K : Set F) (Λ : F → Y) (Γ : F → Z) (Δ₀ : Y → Z) : Prop :=
  ∀ Δ : Y → Z, gwce K Λ Γ Δ₀ ≤ gwce K Λ Γ Δ

/-- Unfolding characterization of `IsOptimalRecovery`. -/
@[simp, grind =]
theorem isOptimalRecovery_iff {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {Δ₀ : Y → Z} :
    IsOptimalRecovery K Λ Γ Δ₀ ↔ ∀ Δ : Y → Z, gwce K Λ Γ Δ₀ ≤ gwce K Λ Γ Δ :=
  Iff.rfl

/-- An optimal recovery map achieves the infimum of `gwce` over all recovery maps. -/
theorem gwce_eq_iInf_of_isOptimalRecovery {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {Δ₀ : Y → Z}
    (h : IsOptimalRecovery K Λ Γ Δ₀) :
    gwce K Λ Γ Δ₀ = ⨅ Δ : Y → Z, gwce K Λ Γ Δ :=
  le_antisymm (le_iInf h) (iInf_le _ Δ₀)

/-- Any recovery map whose worst-case error does not exceed the infimum over all recovery maps is
optimal. -/
theorem isOptimalRecovery_of_gwce_le_iInf {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {Δ₀ : Y → Z}
    (h : gwce K Λ Γ Δ₀ ≤ ⨅ Δ : Y → Z, gwce K Λ Γ Δ) :
    IsOptimalRecovery K Λ Γ Δ₀ :=
  fun Δ ↦ h.trans (iInf_le _ Δ)

/-- A recovery map $\Delta_0 : Y \to Z$ is **near-optimal** with factor $C \in [0, \infty]$ if
$\mathrm{gwce}(\Delta_0) \le C \, \mathrm{gwce}(\Delta)$ for every recovery map $\Delta : Y \to Z$.
-/
def IsNearOptimalRecovery {F Y Z : Type*} [SeminormedAddCommGroup Z]
    (K : Set F) (Λ : F → Y) (Γ : F → Z) (C : ℝ≥0∞) (Δ₀ : Y → Z) : Prop :=
  ∀ Δ : Y → Z, gwce K Λ Γ Δ₀ ≤ C * gwce K Λ Γ Δ

/-- Unfolding characterization of `IsNearOptimalRecovery`. -/
@[simp, grind =]
theorem isNearOptimalRecovery_iff {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {C : ℝ≥0∞} {Δ₀ : Y → Z} :
    IsNearOptimalRecovery K Λ Γ C Δ₀ ↔ ∀ Δ : Y → Z, gwce K Λ Γ Δ₀ ≤ C * gwce K Λ Γ Δ :=
  Iff.rfl

/-- Near-optimality with factor `1` coincides with exact optimality. -/
theorem isNearOptimalRecovery_one_iff {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {K : Set F} {Λ : F → Y} {Γ : F → Z} {Δ₀ : Y → Z} :
    IsNearOptimalRecovery K Λ Γ 1 Δ₀ ↔ IsOptimalRecovery K Λ Γ Δ₀ := by
  simp [IsNearOptimalRecovery, IsOptimalRecovery]

/-- The symmetrized model set $\mathcal{K}_{\mathrm{sym}} = \frac{1}{2}(\mathcal{K} - \mathcal{K})$
associated with $\mathcal{K} \subseteq F$. -/
noncomputable def symModelSet {F : Type*} [AddCommGroup F] [Module ℝ F] (K : Set F) : Set F :=
  (1 / 2 : ℝ) • (K - K)

/-- Defining formula for `symModelSet`. -/
theorem symModelSet_def {F : Type*} [AddCommGroup F] [Module ℝ F] (K : Set F) :
    symModelSet K = (1 / 2 : ℝ) • (K - K) :=
  rfl

/-- Membership characterization for `symModelSet`: $h \in \mathcal{K}_{\mathrm{sym}}$ iff
$h = \frac{1}{2}(f_1 - f_2)$ for some $f_1, f_2 \in \mathcal{K}$. -/
theorem mem_symModelSet_iff {F : Type*} [AddCommGroup F] [Module ℝ F] {K : Set F} {h : F} :
    h ∈ symModelSet K ↔ ∃ f₁ ∈ K, ∃ f₂ ∈ K, (1 / 2 : ℝ) • (f₁ - f₂) = h := by
  rw [symModelSet, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, rfl⟩
    exact ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    exact ⟨f₁ - f₂, Set.sub_mem_sub hf₁ hf₂, rfl⟩

/-- If $\mathcal{K}$ is convex, then $\mathcal{K}_{\mathrm{sym}}$ is convex. -/
theorem convex_symModelSet {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} (hK : Convex ℝ K) :
    Convex ℝ (symModelSet K) :=
  (hK.sub hK).smul (1 / 2 : ℝ)

/-- $\mathcal{K}_{\mathrm{sym}}$ is always symmetric about the origin. -/
theorem neg_mem_symModelSet {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} {h : F} (hh : h ∈ symModelSet K) :
    -h ∈ symModelSet K := by
  rcases mem_symModelSet_iff.1 hh with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  refine mem_symModelSet_iff.2 ⟨f₂, hf₂, f₁, hf₁, ?_⟩
  rw [← smul_neg, neg_sub]

/-- Any nonempty model set $\mathcal{K}$ has $0 \in \mathcal{K}_{\mathrm{sym}}$. -/
theorem zero_mem_symModelSet {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} (hK : K.Nonempty) :
    (0 : F) ∈ symModelSet K := by
  rcases hK with ⟨f, hf⟩
  exact mem_symModelSet_iff.2 ⟨f, hf, f, hf, by simp⟩

/-- A convex origin-symmetric set coincides with its symmetrized model set. -/
theorem symModelSet_eq_self {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} (hconv : Convex ℝ K) (hsym : ∀ f ∈ K, -f ∈ K) :
    symModelSet K = K := by
  ext x
  rw [mem_symModelSet_iff]
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have h := hconv hf₁ (hsym f₂ hf₂) (a := 1 / 2) (b := 1 / 2) (by positivity) (by positivity)
      (by norm_num)
    simpa [sub_eq_add_neg, smul_add] using h
  · intro hx
    refine ⟨x, hx, -x, hsym x hx, ?_⟩
    rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
    norm_num

/-- Half-diameter of information lower bound
$\mathrm{lb} = \sup \{ \|\Gamma(h)\|_Z : h \in \ker(\Lambda) \cap \mathcal{K}_{\mathrm{sym}} \}$.
-/
noncomputable def infoLowerBound {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set F) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] Z) : ℝ≥0∞ :=
  ⨆ h ∈ (LinearMap.ker Λ : Set F) ∩ symModelSet K, ‖Γ h‖ₑ

/-- Defining formula for `infoLowerBound`. -/
theorem infoLowerBound_def {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set F) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] Z) :
    infoLowerBound K Λ Γ = ⨆ h ∈ (LinearMap.ker Λ : Set F) ∩ symModelSet K, ‖Γ h‖ₑ :=
  rfl

/-- Fundamental information lower bound: for any model set $\mathcal{K}$, linear observation map
$\Lambda$, linear quantity of interest $\Gamma$, and arbitrary (possibly nonlinear) recovery map
$\Delta : Y \to Z$, `infoLowerBound K Λ Γ ≤ gwce K Λ Γ Δ`. -/
theorem infoLowerBound_le_gwce {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set F) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] Z) (Δ : Y → Z) :
    infoLowerBound K Λ Γ ≤ gwce K Λ Γ Δ := by
  rw [infoLowerBound_def]
  refine iSup₂_le fun h hh ↦ ?_
  rcases hh with ⟨hker, hsym⟩
  rcases mem_symModelSet_iff.1 hsym with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  have hΛ_sub : Λ (f₁ - f₂) = 0 := by
    have h0 : Λ ((1 / 2 : ℝ) • (f₁ - f₂)) = 0 := hker
    rw [map_smul, smul_eq_zero] at h0
    exact h0.resolve_left (by norm_num)
  have hΛ_eq : Λ f₁ = Λ f₂ := sub_eq_zero.1 (by rwa [← map_sub])
  have hnorm : ‖Γ ((1 / 2 : ℝ) • (f₁ - f₂))‖ ≤
      max ‖Γ f₁ - Δ (Λ f₁)‖ ‖Γ f₂ - Δ (Λ f₂)‖ := by
    have hrew : Γ ((1 / 2 : ℝ) • (f₁ - f₂)) =
        (1 / 2 : ℝ) • ((Γ f₁ - Δ (Λ f₁)) - (Γ f₂ - Δ (Λ f₂))) := by
      rw [hΛ_eq, map_smul, map_sub, sub_sub_sub_cancel_right]
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_le (Γ f₁ - Δ (Λ f₁)) (Γ f₂ - Δ (Λ f₂))
    have hm1 := le_max_left ‖Γ f₁ - Δ (Λ f₁)‖ ‖Γ f₂ - Δ (Λ f₂)‖
    have hm2 := le_max_right ‖Γ f₁ - Δ (Λ f₁)‖ ‖Γ f₂ - Δ (Λ f₂)‖
    linarith
  have henorm : ‖Γ ((1 / 2 : ℝ) • (f₁ - f₂))‖ₑ ≤
      max ‖Γ f₁ - Δ (Λ f₁)‖ₑ ‖Γ f₂ - Δ (Λ f₂)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal hnorm
  exact henorm.trans (max_le (le_gwce_of_mem hf₁) (le_gwce_of_mem hf₂))

/-- The information lower bound does not exceed the infimum of `gwce` over all recovery maps. -/
theorem infoLowerBound_le_iInf_gwce {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set F) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] Z) :
    infoLowerBound K Λ Γ ≤ ⨅ Δ : Y → Z, gwce K Λ Γ Δ :=
  le_iInf (infoLowerBound_le_gwce K Λ Γ)

/-! ### 2. Extension Constant and Appendix Optimal / Near-Optimal Recovery -/

/-- Operator **extension constant** of a real normed space `U : Type v`, defined as the infimum of
all factors `c : ℝ≥0∞` such that every continuous linear operator `T : V →L[ℝ] U` from a subspace
`V` of a real seminormed space `W : Type v` extends to `T' : W →L[ℝ] U` with `‖T'‖ₑ ≤ c * ‖T‖ₑ`. -/
noncomputable def extensionConstant (U : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∀ (W : Type v) [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (V : Submodule ℝ W) (T : V →L[ℝ] U),
    ∃ T' : W →L[ℝ] U, (∀ v : V, T' v = T v) ∧ ‖T'‖ₑ ≤ c * ‖T‖ₑ}

/-- Defining formula for `extensionConstant`. -/
theorem extensionConstant_def (U : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    extensionConstant U =
      sInf {c : ℝ≥0∞ | ∀ (W : Type v) [SeminormedAddCommGroup W] [NormedSpace ℝ W]
        (V : Submodule ℝ W) (T : V →L[ℝ] U),
        ∃ T' : W →L[ℝ] U, (∀ v : V, T' v = T v) ∧ ‖T'‖ₑ ≤ c * ‖T‖ₑ} :=
  rfl

/-- Canonical isometric embedding of any real normed space `U : Type v` into the `ℓ_∞` space over
its closed dual unit ball, residing in the same universe `Type v`. -/
private noncomputable def dualBallIsometry (U : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    U →ₗᵢ[ℝ] lp (fun _ : {φ : StrongDual ℝ U // ‖φ‖ ≤ 1} ↦ ℝ) ∞ := by
  let α : Type v := {φ : StrongDual ℝ U // ‖φ‖ ≤ 1}
  have hmem : ∀ u : U, Memℓp (fun φ : α ↦ φ.1 u) ∞ := fun u ↦ by
    refine memℓp_infty ⟨‖u‖, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact (φ.1.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) φ.2)
  let j_lin : U →ₗ[ℝ] lp (fun _ : α ↦ ℝ) ∞ :=
    { toFun := fun u ↦ ⟨fun φ ↦ φ.1 u, hmem u⟩
      map_add' := fun u₁ u₂ ↦ lp.ext (funext fun φ ↦ φ.1.map_add u₁ u₂)
      map_smul' := fun r u ↦ lp.ext (funext fun φ ↦ φ.1.map_smul r u) }
  refine { toLinearMap := j_lin, norm_map' := fun u ↦ le_antisymm ?_ ?_ }
  · refine lp.norm_le_of_forall_le (norm_nonneg u) fun φ ↦ ?_
    exact (φ.1.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) φ.2)
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [j_lin]
    · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.2 hu)
      let φ₀ : α := ⟨g, hg_norm.le⟩
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (j_lin u) φ₀
      change |g u| ≤ ‖j_lin u‖ at hle
      simpa [hg_val, abs_of_nonneg (norm_nonneg u)] using hle

/-- Cross-universe operator extension from `NormedSpace.projectionConstant ℝ U < c`: any continuous
linear operator `T : V →L[ℝ] U` from a subspace `V` of a seminormed space `W : Type w` extends to
`T' : W →L[ℝ] U` with `‖T'‖ₑ ≤ c * ‖T‖ₑ`. -/
theorem exists_extension_of_projectionConstant_lt {U : Type v} {W : Type w}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {c : ℝ≥0∞} (hc : NormedSpace.projectionConstant ℝ U < c)
    (V : Submodule ℝ W) (T : V →L[ℝ] U) :
    ∃ T' : W →L[ℝ] U, (∀ v : V, T' v = T v) ∧ ‖T'‖ₑ ≤ c * ‖T‖ₑ := by
  let j := dualBallIsometry U
  have hrel_lt : (LinearMap.range j.toLinearMap).relativeProjectionConstant < c :=
    (NormedSpace.relativeProjectionConstant_range_le_projectionConstant j).trans_lt hc
  obtain ⟨P, hP, hP_lt⟩ := Submodule.relativeProjectionConstant_lt_iff.1 hrel_lt
  obtain ⟨S, hS_ext, hS_norm⟩ :=
    Submodule.exists_extension_lp_top V (j.toContinuousLinearMap.comp T)
  let e := j.equivRange
  let T' : W →L[ℝ] U := e.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp S)
  refine ⟨T', fun v ↦ ?_, ?_⟩
  · change e.symm (P (S v)) = T v
    rw [hS_ext v]
    change e.symm (P (e (T v))) = T v
    rw [hP (e (T v)), e.symm_apply_apply]
  · have hS_le : ‖S‖ ≤ ‖T‖ := by
      rw [hS_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
      change ‖j (T v)‖ ≤ ‖T‖ * ‖v‖
      rw [j.norm_map]
      exact T.le_opNorm v
    have hT'_le : ‖T'‖ ≤ ‖P‖ * ‖T‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg P) (norm_nonneg T)) fun x ↦ ?_
      calc ‖T' x‖ = ‖e.symm (P (S x))‖ := rfl
        _ = ‖P (S x)‖ := e.symm.norm_map _
        _ ≤ ‖P‖ * ‖S x‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
        _ ≤ ‖P‖ * (‖T‖ * ‖x‖) := by gcongr
        _ = ‖P‖ * ‖T‖ * ‖x‖ := by ring
    have hPT_enorm : ‖T'‖ₑ ≤ ‖P‖ₑ * ‖T‖ₑ := by
      have hT'_en : ‖T'‖ₑ = ENNReal.ofReal ‖T'‖ := (ofReal_norm T').symm
      have hP_en : ‖P‖ₑ = ENNReal.ofReal ‖P‖ := (ofReal_norm P).symm
      have hT_en : ‖T‖ₑ = ENNReal.ofReal ‖T‖ := (ofReal_norm T).symm
      rw [hT'_en, hP_en, hT_en, ← ENNReal.ofReal_mul (norm_nonneg P)]
      exact ENNReal.ofReal_le_ofReal hT'_le
    exact hPT_enorm.trans (mul_le_mul_left hP_lt.le ‖T‖ₑ)

/-- Exact identity between the operator extension constant and the absolute projection constant of
any real normed space `U`. -/
theorem extensionConstant_eq_projectionConstant (U : Type v)
    [NormedAddCommGroup U] [NormedSpace ℝ U] :
    extensionConstant U = NormedSpace.projectionConstant ℝ U := by
  rw [extensionConstant_def]
  refine le_antisymm ?_ (le_sInf fun c hc ↦ ?_)
  · by_contra! hlt
    obtain ⟨c, hpc_lt, hc_lt⟩ := exists_between hlt
    have hc_mem : c ∈ {c : ℝ≥0∞ | ∀ (W : Type v) [SeminormedAddCommGroup W] [NormedSpace ℝ W]
        (V : Submodule ℝ W) (T : V →L[ℝ] U),
        ∃ T' : W →L[ℝ] U, (∀ v : V, T' v = T v) ∧ ‖T'‖ₑ ≤ c * ‖T‖ₑ} :=
      fun W _ _ V T ↦ exists_extension_of_projectionConstant_lt hpc_lt V T
    exact absurd (sInf_le hc_mem) (not_le_of_gt hc_lt)
  · rw [NormedSpace.projectionConstant_le_iff]
    intro X _ _ j
    let M : Submodule ℝ X := LinearMap.range j.toLinearMap
    let e : U ≃ₗᵢ[ℝ] M := j.equivRange
    obtain ⟨T', hT'_ext, hT'_norm⟩ := hc X M e.symm.toLinearIsometry.toContinuousLinearMap
    let P : X →L[ℝ] M := e.toLinearIsometry.toContinuousLinearMap.comp T'
    have hP : ∀ y : M, P y = y := fun y ↦ by
      change e (T' y) = y
      rw [hT'_ext y]
      exact e.apply_symm_apply y
    have hP_le : ‖P‖ₑ ≤ ‖T'‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T') fun x ↦ ?_)
      calc ‖P x‖ = ‖e (T' x)‖ := rfl
        _ = ‖T' x‖ := e.norm_map _
        _ ≤ ‖T'‖ * ‖x‖ := T'.le_opNorm x
    have he_le : ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    exact (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans
      (hP_le.trans (hT'_norm.trans (mul_le_of_le_one_right (OrderBot.bot_le _) he_le)))

/-- Helper establishing that the preimage of `symModelSet K` in its linear span is convex,
balanced, and absorbent whenever `K` is convex and nonempty. -/
theorem symModelSet_span_properties {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) :
    let S := symModelSet K
    let F₀ := Submodule.span ℝ S
    let S₀ : Set F₀ := {x : F₀ | (x : F) ∈ S}
    Convex ℝ S₀ ∧ Balanced ℝ S₀ ∧ Absorbent ℝ S₀ := by
  intro S F₀ S₀
  have hS_conv : Convex ℝ S := convex_symModelSet hK_conv
  have hS₀_conv : Convex ℝ S₀ := hS_conv.linear_preimage F₀.subtype
  have hS₀_bal : Balanced ℝ S₀ :=
    (balanced_iff_neg_mem hS₀_conv).2 fun x hx ↦ neg_mem_symModelSet hx
  have h0_mem : (0 : F₀) ∈ S₀ := zero_mem_symModelSet hK_ne
  have hS₀_abs : Absorbent ℝ S₀ := by
    intro ⟨y, hy⟩
    have h_ex : ∃ R : ℝ, 0 < R ∧ ∀ c : ℝ, R ≤ ‖c‖ → (⟨y, hy⟩ : F₀) ∈ c • S₀ := by
      refine Submodule.span_induction (p := fun y hy ↦
        ∃ R : ℝ, 0 < R ∧ ∀ c : ℝ, R ≤ ‖c‖ → (⟨y, hy⟩ : F₀) ∈ c • S₀) ?_ ?_ ?_ ?_ hy
      · intro z hz
        refine ⟨1, one_pos, fun c hc ↦ ?_⟩
        exact hS₀_bal.subset_smul hc hz
      · exact ⟨1, one_pos, fun c _ ↦ Set.zero_mem_smul_set h0_mem⟩
      · rintro u v hu hv ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩
        refine ⟨R₁ + R₂, add_pos hR₁ hR₂, fun c hc ↦ ?_⟩
        have hpos_sum : 0 < R₁ + R₂ := add_pos hR₁ hR₂
        have h1_mem : (⟨u, hu⟩ : F₀) ∈ (c * (R₁ / (R₁ + R₂))) • S₀ := by
          apply h₁
          rw [norm_mul, Real.norm_of_nonneg (div_nonneg hR₁.le hpos_sum.le)]
          calc R₁ = (R₁ + R₂) * (R₁ / (R₁ + R₂)) := by field_simp [hpos_sum.ne']
            _ ≤ ‖c‖ * (R₁ / (R₁ + R₂)) :=
                mul_le_mul_of_nonneg_right hc (div_nonneg hR₁.le hpos_sum.le)
        have h2_mem : (⟨v, hv⟩ : F₀) ∈ (c * (R₂ / (R₁ + R₂))) • S₀ := by
          apply h₂
          rw [norm_mul, Real.norm_of_nonneg (div_nonneg hR₂.le hpos_sum.le)]
          calc R₂ = (R₁ + R₂) * (R₂ / (R₁ + R₂)) := by field_simp [hpos_sum.ne']
            _ ≤ ‖c‖ * (R₂ / (R₁ + R₂)) :=
                mul_le_mul_of_nonneg_right hc (div_nonneg hR₂.le hpos_sum.le)
        rcases h1_mem with ⟨s₁, hs₁, eq₁⟩
        rcases h2_mem with ⟨s₂, hs₂, eq₂⟩
        refine ⟨(R₁ / (R₁ + R₂)) • s₁ + (R₂ / (R₁ + R₂)) • s₂,
          hS₀_conv hs₁ hs₂ (div_nonneg hR₁.le hpos_sum.le) (div_nonneg hR₂.le hpos_sum.le)
            (by field_simp [hpos_sum.ne']), ?_⟩
        ext
        have heq₁ : (c * (R₁ / (R₁ + R₂))) • (s₁ : F) = u := congrArg Subtype.val eq₁
        have heq₂ : (c * (R₂ / (R₁ + R₂))) • (s₂ : F) = v := congrArg Subtype.val eq₂
        change c • ((R₁ / (R₁ + R₂)) • (s₁ : F) + (R₂ / (R₁ + R₂)) • (s₂ : F)) = u + v
        rw [smul_add, smul_smul, smul_smul, heq₁, heq₂]
      · rintro a u hu ⟨R, hR, h⟩
        rcases eq_or_ne a 0 with rfl | ha
        · refine ⟨1, one_pos, fun c _ ↦ ?_⟩
          refine ⟨0, h0_mem, ?_⟩
          ext
          simp
        · have ha_pos : 0 < |a| := abs_pos.2 ha
          refine ⟨|a| * R, mul_pos ha_pos hR, fun c hc ↦ ?_⟩
          have hmem_u : (⟨u, hu⟩ : F₀) ∈ (c / a) • S₀ := by
            apply h
            rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, le_div_iff₀ ha_pos, mul_comm]
            simpa [Real.norm_eq_abs] using hc
          rcases hmem_u with ⟨s, hs, eqs⟩
          refine ⟨s, hs, ?_⟩
          have hca : a * (c / a) = c := mul_div_cancel₀ c ha
          ext
          change c • (s : F) = a • u
          have heq : (c / a) • (s : F) = u := congrArg Subtype.val eqs
          rw [← heq, smul_smul, hca]
    rcases h_ex with ⟨R, _, hR_mem⟩
    exact Absorbs.of_norm ⟨R, fun c hc ↦ Set.singleton_subset_iff.2 (hR_mem c hc)⟩
  exact ⟨hS₀_conv, hS₀_bal, hS₀_abs⟩

/-- Pointwise bound on `Γ` over `ker(Λ|_{span S})` in terms of `infoLowerBound` and the Minkowski
gauge of `symModelSet K`. -/
theorem norm_gamma_le_gauge_on_ker {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set F} (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] Z)
    {L : ℝ} (hL : infoLowerBound K Λ Γ = ENNReal.ofReal L) (hL_nn : 0 ≤ L)
    (hS₀_abs : Absorbent ℝ {x : Submodule.span ℝ (symModelSet K) | (x : F) ∈ symModelSet K})
    (x : Submodule.span ℝ (symModelSet K)) (hx_ker : Λ x.1 = 0) :
    ‖Γ x.1‖ ≤ L * gauge {y : Submodule.span ℝ (symModelSet K) | (y : F) ∈ symModelSet K} x := by
  let S := symModelSet K
  let F₀ := Submodule.span ℝ S
  let S₀ : Set F₀ := {y : F₀ | (y : F) ∈ S}
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set r : ℝ := gauge S₀ x + δ / (L + 1)
  have hr_gt : gauge S₀ x < r := lt_add_of_pos_right _ (div_pos hδ (by positivity))
  obtain ⟨b, hb_pos, hbr, hbx⟩ := exists_lt_of_gauge_lt hS₀_abs hr_gt
  rcases hbx with ⟨u, huS₀, rfl⟩
  have hu_ker : Λ u.1 = 0 := by
    rw [Submodule.coe_smul_of_tower, map_smul, smul_eq_zero] at hx_ker
    exact hx_ker.resolve_left hb_pos.ne'
  have hu_le : ‖Γ u.1‖ₑ ≤ ENNReal.ofReal L := by
    rw [← hL, infoLowerBound_def]
    exact le_iSup₂ (f := fun z _ ↦ ‖Γ z‖ₑ) u.1 ⟨hu_ker, huS₀⟩
  have hu_real : ‖Γ u.1‖ ≤ L := by
    rw [← ofReal_norm] at hu_le
    exact (ENNReal.ofReal_le_ofReal_iff hL_nn).1 hu_le
  have hcalc : ‖Γ (b • u : F₀).1‖ ≤ L * b := by
    rw [Submodule.coe_smul_of_tower, map_smul, norm_smul, Real.norm_of_nonneg hb_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_real hb_pos.le
  have hgap : L * (δ / (L + 1)) < δ := by
    calc L * (δ / (L + 1)) = δ * (L / (L + 1)) := by ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (lt_add_one L)) hδ
      _ = δ := mul_one δ
  calc ‖Γ (b • u : F₀).1‖ ≤ L * b := hcalc
    _ ≤ L * r := mul_le_mul_of_nonneg_left hbr.le hL_nn
    _ = L * gauge S₀ (b • u) + L * (δ / (L + 1)) := by ring
    _ < L * gauge S₀ (b • u) + δ := by linarith

/-- Linear factorization of a map `H₀ : F₀ →ₗ[ℝ] Z` vanishing on `ker (Λ|_{F₀})` through a fixed
complement `W_comp` of `F₀.map Λ` in `Y`. -/
noncomputable def factorThroughObs {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    {F₀ : Submodule ℝ F} (Λ : F →ₗ[ℝ] Y) (H₀ : F₀ →ₗ[ℝ] Z)
    (hker : LinearMap.ker (Λ.domRestrict F₀) ≤ LinearMap.ker H₀)
    {W_comp : Submodule ℝ Y} (hCompl : IsCompl (LinearMap.range (Λ.domRestrict F₀)) W_comp) :
    Y →ₗ[ℝ] Z :=
  let Λ₀ := Λ.domRestrict F₀
  let A₀ : LinearMap.range Λ₀ →ₗ[ℝ] Z :=
    ((LinearMap.ker Λ₀).liftQ H₀ hker).comp Λ₀.quotKerEquivRange.symm.toLinearMap
  LinearMap.ofIsCompl hCompl A₀ 0

/-- Evaluation of `factorThroughObs` on the range of `Λ|_{F₀}`. -/
theorem factorThroughObs_apply_obs {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    {F₀ : Submodule ℝ F} (Λ : F →ₗ[ℝ] Y) (H₀ : F₀ →ₗ[ℝ] Z)
    (hker : LinearMap.ker (Λ.domRestrict F₀) ≤ LinearMap.ker H₀)
    {W_comp : Submodule ℝ Y} (hCompl : IsCompl (LinearMap.range (Λ.domRestrict F₀)) W_comp)
    (x : F₀) :
    factorThroughObs Λ H₀ hker hCompl (Λ x.1) = H₀ x := by
  let Λ₀ := Λ.domRestrict F₀
  have hmem : Λ x.1 ∈ LinearMap.range Λ₀ := ⟨x, rfl⟩
  change LinearMap.ofIsCompl hCompl _ 0 (⟨Λ x.1, hmem⟩ : LinearMap.range Λ₀) = H₀ x
  rw [LinearMap.ofIsCompl_apply_left]
  change (LinearMap.ker Λ₀).liftQ H₀ hker (Λ₀.quotKerEquivRange.symm ⟨Λ₀ x, ⟨x, rfl⟩⟩) = H₀ x
  have hq : Λ₀.quotKerEquivRange.symm ⟨Λ₀ x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
    apply Λ₀.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hq, Submodule.liftQ_apply]

/-- Vanishing of `factorThroughObs` on the chosen complement `W_comp`. -/
theorem factorThroughObs_apply_compl {F Y Z : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    {F₀ : Submodule ℝ F} (Λ : F →ₗ[ℝ] Y) (H₀ : F₀ →ₗ[ℝ] Z)
    (hker : LinearMap.ker (Λ.domRestrict F₀) ≤ LinearMap.ker H₀)
    {W_comp : Submodule ℝ Y} (hCompl : IsCompl (LinearMap.range (Λ.domRestrict F₀)) W_comp)
    {w : Y} (hw : w ∈ W_comp) :
    factorThroughObs Λ H₀ hker hCompl w = 0 := by
  change LinearMap.ofIsCompl hCompl _ 0 (⟨w, hw⟩ : W_comp) = 0
  rw [LinearMap.ofIsCompl_apply_right, LinearMap.zero_apply]

/-- Unconditional affine optimal recovery for scalar-valued linear quantities of interest
$\Gamma : F \to \mathbb{R}$ over any convex model set $\mathcal{K} \subseteq F$. -/
theorem propApp_scalar_affine {F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    {K : Set F} (hK : Convex ℝ K) (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] ℝ) :
    ∃ Δ : (Fin M → ℝ) →ᵃ[ℝ] ℝ,
      IsOptimalRecovery K Λ Γ Δ ∧ gwce K Λ Γ Δ = infoLowerBound K Λ Γ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨0, fun _ ↦ by simp, ?_⟩
    have hsym_empty : symModelSet (∅ : Set F) = ∅ := by simp [symModelSet_def]
    simp [infoLowerBound_def, hsym_empty]
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · refine ⟨0, fun Δ ↦ ?_, ?_⟩
    · have h := infoLowerBound_le_gwce K Λ Γ Δ
      rw [htop] at h
      exact le_top.trans (top_le_iff.1 h).ge
    · refine le_antisymm ?_ (infoLowerBound_le_gwce K Λ Γ (0 : (Fin M → ℝ) →ᵃ[ℝ] ℝ))
      rw [htop]
      exact le_top
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  let S := symModelSet K
  let F₀ := Submodule.span ℝ S
  let S₀ : Set F₀ := {x : F₀ | (x : F) ∈ S}
  obtain ⟨hS₀_conv, hS₀_bal, hS₀_abs⟩ := symModelSet_span_properties hK hK_ne
  let pSem := gaugeSeminorm hS₀_bal hS₀_conv hS₀_abs
  let K₀ : Submodule ℝ F₀ := LinearMap.ker (Λ.domRestrict F₀)
  let f_part : F₀ →ₗ.[ℝ] ℝ := ⟨K₀, (Γ.domRestrict F₀).domRestrict K₀⟩
  have hf_le : ∀ x : f_part.domain, f_part x ≤ L * pSem x.1 := fun x ↦ by
    have hnorm := norm_gamma_le_gauge_on_ker Λ Γ hL_eq hL_nn hS₀_abs x.1 x.2
    exact (le_abs_self (Γ x.1.1)).trans (by simpa [Real.norm_eq_abs, pSem] using hnorm)
  obtain ⟨G₀, hG₀_ext, hG₀_le⟩ := exists_extension_of_le_sublinear f_part (fun x ↦ L * pSem x)
    (fun c hc x ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le]; ring)
    (fun x y ↦ by linarith [mul_le_mul_of_nonneg_left (map_add_le_add pSem x y) hL_nn])
    hf_le
  let H₀ : F₀ →ₗ[ℝ] ℝ := Γ.domRestrict F₀ - G₀
  have hker_le : K₀ ≤ LinearMap.ker H₀ := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (hG₀_ext ⟨x, hx⟩).symm
  obtain ⟨W_comp, hCompl⟩ := (LinearMap.range (Λ.domRestrict F₀)).exists_isCompl
  let A : (Fin M → ℝ) →ₗ[ℝ] ℝ := factorThroughObs Λ H₀ hker_le hCompl
  obtain ⟨f₀, hf₀⟩ := hK_ne
  have hsub_mem : ∀ f ∈ K, f - f₀ ∈ F₀ := fun f hf ↦ by
    have hhalf : (1 / 2 : ℝ) • (f - f₀) ∈ S := mem_symModelSet_iff.2 ⟨f, hf, f₀, hf₀, rfl⟩
    have hmem := F₀.smul_mem (2 : ℝ) (Submodule.subset_span hhalf)
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at hmem
  let φ : K → ℝ := fun f ↦ G₀ ⟨f.1 - f₀, hsub_mem f.1 f.2⟩
  have hφ_diff : ∀ a b : K, φ a - φ b ≤ 2 * L := fun a b ↦ by
    have hu_mem : (1 / 2 : ℝ) • (a.1 - b.1) ∈ S := mem_symModelSet_iff.2 ⟨a.1, a.2, b.1, b.2, rfl⟩
    let u : F₀ := ⟨(1 / 2 : ℝ) • (a.1 - b.1), Submodule.subset_span hu_mem⟩
    have hu_S₀ : u ∈ S₀ := hu_mem
    have hgu : pSem u ≤ 1 := gauge_le_one_of_mem hu_S₀
    have h2u :
        (⟨a.1 - f₀, hsub_mem a.1 a.2⟩ : F₀) - ⟨b.1 - f₀, hsub_mem b.1 b.2⟩ = (2 : ℝ) • u := by
      ext
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, u]
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, sub_sub_sub_cancel_right]
    calc φ a - φ b = G₀ (⟨a.1 - f₀, hsub_mem a.1 a.2⟩ - ⟨b.1 - f₀, hsub_mem b.1 b.2⟩) :=
          (G₀.map_sub _ _).symm
      _ = G₀ ((2 : ℝ) • u) := by rw [h2u]
      _ = 2 * G₀ u := by rw [G₀.map_smul, smul_eq_mul]
      _ ≤ 2 * (L * pSem u) := by linarith [hG₀_le u]
      _ ≤ 2 * (L * 1) := by gcongr
      _ = 2 * L := by ring
  let T_set : Set ℝ := Set.range φ
  have hT_ne : T_set.Nonempty := ⟨φ ⟨f₀, hf₀⟩, ⟨⟨f₀, hf₀⟩, rfl⟩⟩
  have hφ_f₀ : φ ⟨f₀, hf₀⟩ = 0 := by
    have hsub0 : (⟨f₀ - f₀, hsub_mem f₀ hf₀⟩ : F₀) = 0 := by ext; simp
    change G₀ ⟨f₀ - f₀, hsub_mem f₀ hf₀⟩ = 0
    rw [hsub0, map_zero]
  have hT_bddAbove : BddAbove T_set := by
    refine ⟨2 * L, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h := hφ_diff a ⟨f₀, hf₀⟩
    rwa [hφ_f₀, sub_zero] at h
  have hT_bddBelow : BddBelow T_set := by
    refine ⟨-(2 * L), ?_⟩
    rintro _ ⟨b, rfl⟩
    have h := hφ_diff ⟨f₀, hf₀⟩ b
    rw [hφ_f₀, zero_sub] at h
    linarith
  set S_sup : ℝ := sSup T_set
  set I_inf : ℝ := sInf T_set
  have hSI_le : S_sup - I_inf ≤ 2 * L := by
    rw [sub_le_iff_le_add]
    refine csSup_le hT_ne ?_
    rintro _ ⟨a, rfl⟩
    rw [← sub_le_iff_le_add]
    have hle_b : ∀ b ∈ T_set, φ a - 2 * L ≤ b := by
      rintro _ ⟨b, rfl⟩
      linarith [hφ_diff a b]
    linarith [le_csInf hT_ne hle_b]
  let c_mid : ℝ := (I_inf + S_sup) / 2
  let d_const : ℝ := Γ f₀ - A (Λ f₀) + c_mid
  let Δ : (Fin M → ℝ) →ᵃ[ℝ] ℝ := A.toAffineMap + AffineMap.const ℝ (Fin M → ℝ) d_const
  have hgwce_le : gwce K Λ Γ Δ ≤ infoLowerBound K Λ Γ := by
    rw [hL_eq, gwce_le_iff]
    intro f hf
    have hrew : Γ f - Δ (Λ f) = φ ⟨f, hf⟩ - c_mid := by
      have hA_sub : A (Λ f) - A (Λ f₀) = Γ (f - f₀) - φ ⟨f, hf⟩ := by
        rw [← A.map_sub, ← Λ.map_sub]
        exact factorThroughObs_apply_obs Λ H₀ hker_le hCompl ⟨f - f₀, hsub_mem f hf⟩
      have hΔ : Δ (Λ f) = A (Λ f) + d_const := rfl
      rw [hΔ]
      dsimp [d_const]
      have hΓ_sub : Γ (f - f₀) = Γ f - Γ f₀ := Γ.map_sub f f₀
      linarith
    have h_up : φ ⟨f, hf⟩ ≤ S_sup := le_csSup hT_bddAbove ⟨⟨f, hf⟩, rfl⟩
    have h_lo : I_inf ≤ φ ⟨f, hf⟩ := csInf_le hT_bddBelow ⟨⟨f, hf⟩, rfl⟩
    have habs : |Γ f - Δ (Λ f)| ≤ L := by
      rw [hrew, abs_le]
      dsimp [c_mid]
      constructor <;> linarith
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal habs
  have heq : gwce K Λ Γ Δ = infoLowerBound K Λ Γ :=
    le_antisymm hgwce_le (infoLowerBound_le_gwce K Λ Γ Δ)
  exact ⟨Δ, isOptimalRecovery_of_gwce_le_iInf (hgwce_le.trans (infoLowerBound_le_iInf_gwce K Λ Γ)),
    heq⟩

/-- Unconditional linear optimal recovery for scalar-valued linear quantities of interest
$\Gamma : F \to \mathbb{R}$ over any origin-symmetric convex model set $\mathcal{K} \subseteq F$. -/
theorem propApp_scalar_linear {F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    {K : Set F} (hK : Convex ℝ K) (hsym : ∀ f ∈ K, -f ∈ K)
    (Λ : F →ₗ[ℝ] (Fin M → ℝ)) (Γ : F →ₗ[ℝ] ℝ) :
    ∃ Δ : (Fin M → ℝ) →ₗ[ℝ] ℝ,
      IsOptimalRecovery K Λ Γ Δ ∧ gwce K Λ Γ Δ = infoLowerBound K Λ Γ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨0, fun _ ↦ by simp, ?_⟩
    have hsym_empty : symModelSet (∅ : Set F) = ∅ := by simp [symModelSet_def]
    simp [infoLowerBound_def, hsym_empty]
  by_cases htop : infoLowerBound K Λ Γ = ⊤
  · refine ⟨0, fun Δ ↦ ?_, ?_⟩
    · have h := infoLowerBound_le_gwce K Λ Γ Δ
      rw [htop] at h
      exact le_top.trans (top_le_iff.1 h).ge
    · refine le_antisymm ?_ (infoLowerBound_le_gwce K Λ Γ (0 : (Fin M → ℝ) →ₗ[ℝ] ℝ))
      rw [htop]
      exact le_top
  set L : ℝ := (infoLowerBound K Λ Γ).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : infoLowerBound K Λ Γ = ENNReal.ofReal L := (ENNReal.ofReal_toReal htop).symm
  have hS_eq : symModelSet K = K := symModelSet_eq_self hK hsym
  let S := symModelSet K
  let F₀ := Submodule.span ℝ S
  let S₀ : Set F₀ := {x : F₀ | (x : F) ∈ S}
  obtain ⟨hS₀_conv, hS₀_bal, hS₀_abs⟩ := symModelSet_span_properties hK hK_ne
  let pSem := gaugeSeminorm hS₀_bal hS₀_conv hS₀_abs
  let K₀ : Submodule ℝ F₀ := LinearMap.ker (Λ.domRestrict F₀)
  let f_part : F₀ →ₗ.[ℝ] ℝ := ⟨K₀, (Γ.domRestrict F₀).domRestrict K₀⟩
  have hf_le : ∀ x : f_part.domain, f_part x ≤ L * pSem x.1 := fun x ↦ by
    have hnorm := norm_gamma_le_gauge_on_ker Λ Γ hL_eq hL_nn hS₀_abs x.1 x.2
    exact (le_abs_self (Γ x.1.1)).trans (by simpa [Real.norm_eq_abs, pSem] using hnorm)
  obtain ⟨G₀, hG₀_ext, hG₀_le⟩ := exists_extension_of_le_sublinear f_part (fun x ↦ L * pSem x)
    (fun c hc x ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le]; ring)
    (fun x y ↦ by linarith [mul_le_mul_of_nonneg_left (map_add_le_add pSem x y) hL_nn])
    hf_le
  let H₀ : F₀ →ₗ[ℝ] ℝ := Γ.domRestrict F₀ - G₀
  have hker_le : K₀ ≤ LinearMap.ker H₀ := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (hG₀_ext ⟨x, hx⟩).symm
  obtain ⟨W_comp, hCompl⟩ := (LinearMap.range (Λ.domRestrict F₀)).exists_isCompl
  let A : (Fin M → ℝ) →ₗ[ℝ] ℝ := factorThroughObs Λ H₀ hker_le hCompl
  have hgwce_le : gwce K Λ Γ A ≤ infoLowerBound K Λ Γ := by
    rw [hL_eq, gwce_le_iff]
    intro f hf
    have hfS : f ∈ S := by
      change f ∈ symModelSet K
      rw [hS_eq]
      exact hf
    let x : F₀ := ⟨f, Submodule.subset_span hfS⟩
    have hxS₀ : x ∈ S₀ := hfS
    have hpx : pSem x ≤ 1 := gauge_le_one_of_mem hxS₀
    have hA : A (Λ f) = Γ f - G₀ x := factorThroughObs_apply_obs Λ H₀ hker_le hCompl x
    have habs : |Γ f - A (Λ f)| ≤ L := by
      have hrew : Γ f - A (Λ f) = G₀ x := by linarith
      rw [hrew, abs_le]
      have h1 : G₀ x ≤ L := (hG₀_le x).trans (mul_le_of_le_one_right hL_nn hpx)
      have h2 : -G₀ x ≤ L := by
        calc -G₀ x = G₀ (-x) := (G₀.map_neg x).symm
          _ ≤ L * pSem (-x) := hG₀_le (-x)
          _ = L * pSem x := by rw [map_neg_eq_map]
          _ ≤ L := mul_le_of_le_one_right hL_nn hpx
      exact ⟨by linarith, h1⟩
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal habs
  have heq : gwce K Λ Γ A = infoLowerBound K Λ Γ :=
    le_antisymm hgwce_le (infoLowerBound_le_gwce K Λ Γ A)
  exact ⟨A, isOptimalRecovery_of_gwce_le_iInf (hgwce_le.trans (infoLowerBound_le_iInf_gwce K Λ Γ)),
    heq⟩


end Papers.arxiv_2412_09894
