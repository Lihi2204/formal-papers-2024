module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Group.Torsor
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Papers.arxiv_2404_19305.VectorQuantities
import Mathlib.Algebra.Torsor.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Newtonian Theory of `N` Gravitating Point Particles

Reconstruction of the Newtonian theory `TN` of `N` gravitating point particles over affine position
and time spaces and fundamental quantity ranges `(ℒ, 𝒯, ℳ)` under standard Lean axioms:
origin-independent affine topology, the two orientations of the time axis, velocity sign flip and
acceleration invariance under time reversal, gravitational acceleration, maximal collision-free
intervals, Axiom `TN` 1, circular two-body orbit inhabitation, and uniqueness of the gravitational
constant `Γ`.

## Main declarations

* `Papers.arxiv_2404_19305.affineTopology` and
  `Papers.arxiv_2404_19305.affineTopology_indep_origin`: origin-independent affine topology.
* `Papers.arxiv_2404_19305.velocity` and `Papers.arxiv_2404_19305.accelerationOf`: time
  derivatives of affine trajectories over one-dimensional oriented time.
* `Papers.arxiv_2404_19305.gravSum` and `Papers.arxiv_2404_19305.gravAcc`: gravitational
  force-per-mass sum and acceleration `eom2`.
* `Papers.arxiv_2404_19305.SatisfiesGravAxiom` and
  `Papers.arxiv_2404_19305.NewtonianGravityModel`: Axiom `TN` 1 and structural models of `TN`.
* `Papers.arxiv_2404_19305.circularTwoBodyOrbit` and
  `Papers.arxiv_2404_19305.unique_gravitationalConstant`: model inhabitation and unconditional
  uniqueness of `Γ`.
* `Papers.arxiv_2404_19305.canonicalNewtonianGravityModel` and
  `Papers.arxiv_2404_19305.canonicalNewtonianGravityModel_twoBody_witness`: canonical model and
  unconditional non-vacuous two-body witness.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v1`), Section `sec:NGGA` (lines 1173–1391): equations
  `eom1`, `eom2`, `abseps`, `denrhs`, and Axiom `AxTN`.

## Formalization Notes

None.
-/
public section
namespace Papers.arxiv_2404_19305
universe u
open Module TensorProduct FiniteDimensional Filter Topology
open scoped Pointwise
/-! ### Origin-independent affine topology and the two arrows of time -/
theorem continuous_linearMap_modTop {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {τ₁ : TopologicalSpace E₁} {τ₂ : TopologicalSpace E₂}
    (h₁ : @IsModuleTopology ℝ _ E₁ _ _ τ₁) (h₂ : @IsModuleTopology ℝ _ E₂ _ _ τ₂)
    (L : E₁ →ₗ[ℝ] E₂) : @Continuous E₁ E₂ τ₁ τ₂ L :=
  @IsModuleTopology.continuous_of_linearMap ℝ _ _ E₁ _ _ τ₁ h₁ E₂ _ _ τ₂
    (@IsModuleTopology.toContinuousAdd ℝ _ E₂ _ _ τ₂ h₂)
    (@IsModuleTopology.toContinuousSMul ℝ _ E₂ _ _ τ₂ h₂) L
/-- Topology on an affine space `A` induced by the vector-space module topology around `a₀`. -/
@[instance_reducible] def affineTopology (V : Type*) {A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (a₀ : A) : TopologicalSpace A := .induced (· -ᵥ a₀) (moduleTopology ℝ V)
theorem affineTopology_def (V : Type*) {A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (a₀ : A) : affineTopology V a₀ = .induced (· -ᵥ a₀) (moduleTopology ℝ V) := by
  unfold affineTopology; rfl
/-- The affine topology transferred from `moduleTopology ℝ V` is independent of `a₀ : A`. -/
theorem affineTopology_indep_origin (V : Type*) {A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (a₀ a₁ : A) : affineTopology V a₀ = affineTopology V a₁ := by
  let τ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩; have := IsModuleTopology.toContinuousAdd ℝ V
  have hcont (v₀ : V) : Continuous (· + v₀) := continuous_id.add continuous_const
  have htr (v₀ : V) : TopologicalSpace.induced (· + v₀) τ = τ := le_antisymm (by
    have hid := @induced_compose V V V τ (· + v₀) (· + (-v₀))
    rw [show ((· + (-v₀)) ∘ (· + v₀) : V → V) = id by ext v; simp, induced_id] at hid
    have hle := @induced_mono V V τ _ (· + v₀) (hcont (-v₀)).le_induced; rwa [hid] at hle)
    (hcont v₀).le_induced
  unfold affineTopology; rw [show (· -ᵥ a₁ : A → V) = (· + (a₀ -ᵥ a₁)) ∘ (· -ᵥ a₀) by
    ext b; simp [vsub_add_vsub_cancel], ← induced_compose, htr]
/-- Canonical origin-independent affine topology on `A` over `V`. -/
@[instance_reducible] noncomputable def canonicalAffineTopology (V A : Type*) [AddCommGroup V]
    [Module ℝ V] [AddTorsor V A] : TopologicalSpace A := affineTopology V (Classical.arbitrary A)
theorem canonicalAffineTopology_eq_affineTopology (V : Type*) {A : Type*} [AddCommGroup V]
    [Module ℝ V] [AddTorsor V A] (a₀ : A) : canonicalAffineTopology V A = affineTopology V a₀ :=
  affineTopology_indep_origin V (Classical.arbitrary A) a₀
/-- Continuity of `+ᵥ : V × A → A` with respect to `moduleTopology ℝ V` and
`canonicalAffineTopology V A` (`SSPDRevision.tex`, L1215–1221). -/
theorem continuous_vadd_canonicalAffineTopology (V A : Type*) [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] :
    @Continuous (V × A) A (@instTopologicalSpaceProd V A (moduleTopology ℝ V)
      (canonicalAffineTopology V A)) (canonicalAffineTopology V A) (fun p ↦ p.1 +ᵥ p.2) := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  let _ : TopologicalSpace A := canonicalAffineTopology V A
  let a₀ : A := Classical.arbitrary A
  have : IsModuleTopology ℝ V := ⟨rfl⟩; have : ContinuousAdd V :=
    IsModuleTopology.toContinuousAdd ℝ V
  have hcont : Continuous (fun p : V × A ↦ p.1 + (p.2 -ᵥ a₀)) :=
    continuous_fst.add ((continuous_induced_dom : @Continuous A V (affineTopology V a₀)
      (moduleTopology ℝ V) (· -ᵥ a₀)).comp continuous_snd)
  rw [canonicalAffineTopology_eq_affineTopology V a₀, affineTopology_def, continuous_induced_rng]
  convert hcont using 1; ext ⟨v, b⟩; exact vadd_vsub_assoc v b a₀
/-- Continuity of `-ᵥ : A × A → V` with respect to `canonicalAffineTopology V A` and
`moduleTopology ℝ V` (`SSPDRevision.tex`, L1215–1221). -/
theorem continuous_vsub_canonicalAffineTopology (V A : Type*) [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] :
    @Continuous (A × A) V (@instTopologicalSpaceProd A A (canonicalAffineTopology V A)
      (canonicalAffineTopology V A)) (moduleTopology ℝ V) (fun p ↦ p.1 -ᵥ p.2) := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  let _ : TopologicalSpace A := canonicalAffineTopology V A
  let a₀ : A := Classical.arbitrary A
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have hsub : Continuous (· -ᵥ a₀ : A → V) := by
    change @Continuous A V (canonicalAffineTopology V A) (moduleTopology ℝ V) (· -ᵥ a₀)
    rw [canonicalAffineTopology_eq_affineTopology V a₀, affineTopology_def]
    exact continuous_induced_dom
  convert (hsub.comp continuous_fst).sub (hsub.comp continuous_snd) using 1
  ext ⟨a, b⟩; exact (vsub_sub_vsub_cancel_right a b a₀).symm
/-- Origin-independent topological affine space `IsTopologicalAddTorsor V A` over
`canonicalAffineTopology V A` and `moduleTopology ℝ V` (`L1215–1221`). -/
theorem isTopologicalAddTorsor_canonicalAffineTopology
    (V A : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V A] :
    @IsTopologicalAddTorsor V _ (moduleTopology ℝ V) A _ (canonicalAffineTopology V A) :=
  @IsTopologicalAddTorsor.mk V _ (moduleTopology ℝ V) A _ (canonicalAffineTopology V A)
    (@ContinuousVAdd.mk V A _ (moduleTopology ℝ V) (canonicalAffineTopology V A)
      (continuous_vadd_canonicalAffineTopology V A))
    (continuous_vsub_canonicalAffineTopology V A)
/-- Neighborhood filter on `P` in `canonicalAffineTopology W P`. -/
noncomputable abbrev affNhds (W P : Type*) [AddCommGroup W] [Module ℝ W] [AddTorsor W P] :=
  @nhds P (canonicalAffineTopology W P)
/-- Restricted neighborhood filter on `P` in `canonicalAffineTopology W P`. -/
noncomputable abbrev affNhdsW (W P : Type*) [AddCommGroup W] [Module ℝ W] [AddTorsor W P] :=
  @nhdsWithin P (canonicalAffineTopology W P)
section Orientations
variable {𝒯 T : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] {P𝒯 : Set 𝒯} [AddCommGroup T] [Module ℝ T]
theorem IsOneDimPosRay.neg {PT : Set T} (hPT : IsOneDimPosRay PT) : IsOneDimPosRay (-PT) := by
  obtain ⟨e, heP, he0, hgen⟩ := hPT.exists_generator
  refine ⟨hPT.finrank_eq_one, -e, Set.neg_mem_neg.mpr heP, neg_ne_zero.mpr he0, fun w ↦ ?_⟩
  rw [Set.mem_neg, hgen (-w)]; exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, by rw [smul_neg, ← h, neg_neg]⟩,
    fun ⟨c, hc, hw⟩ ↦ ⟨c, hc, by simp [hw]⟩⟩
theorem IsOneDimPosRay.neg_ne_self {PT : Set T} (hPT : IsOneDimPosRay PT) : -PT ≠ PT := fun h ↦
  let ⟨e, heP⟩ := hPT.nonempty
  hPT.zero_not_mem (add_neg_cancel e ▸ hPT.add_mem heP (h ▸ Set.neg_mem_neg.mpr heP))
/-- Every one-dimensional real vector space admits precisely two orientations: `PT` and `-PT`. -/
theorem isOneDimPosRay_iff_eq_or_eq_neg {PT : Set T} (hPT : IsOneDimPosRay PT) (P' : Set T) :
    IsOneDimPosRay P' ↔ P' = PT ∨ P' = -PT := by
  refine ⟨fun hP' ↦ ?_, fun h ↦ h.elim (· ▸ hPT) (· ▸ hPT.neg)⟩; obtain ⟨e', he'P⟩ := hP'.nonempty
  rcases hPT.mem_or_neg_mem_of_ne_zero (hP'.ne_zero_of_mem he'P) with h | h
  · left; ext w; rw [hP'.mem_iff_exists_pos_smul he'P, hPT.mem_iff_exists_pos_smul h]
  · right; ext w; rw [hP'.mem_iff_exists_pos_smul he'P,
      hPT.neg.mem_iff_exists_pos_smul (Set.mem_neg.mpr h)]
theorem exists_timeOrientation (ET : OneDimEuclideanSpace P𝒯 T) :
    ∃ PT : Set T, IsOneDimPosRay PT :=
  let ⟨e, he0⟩ := @exists_ne T (Module.nontrivial_of_finrank_eq_succ ET.finrank_V) 0
  ⟨{w | ∃ c : ℝ, 0 < c ∧ w = c • e}, ET.finrank_V, e, ⟨1, one_pos, (one_smul ℝ e).symm⟩, he0,
    fun _ ↦ Iff.rfl⟩
variable (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
/-- Positive time-difference vector in `PT` of dimensional duration `u𝒯 ∈ P𝒯`. -/
noncomputable def unitTimeVec {u𝒯} (_hu𝒯 : u𝒯 ∈ P𝒯) : T :=
  rayRatio ET.posRay_𝒱 (ET.dimNorm_mem_pos (hPT.ne_zero_of_mem hPT.nonempty.some_mem)) u𝒯 •
    hPT.nonempty.some
theorem unitTimeVec_mem {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) : unitTimeVec ET hPT hu𝒯 ∈ PT :=
  hPT.smul_mem (rayRatio_pos ET.posRay_𝒱 hu𝒯 _) hPT.nonempty.some_mem
@[simp] theorem dimNorm_unitTimeVec {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) :
    ET.dimNorm (unitTimeVec ET hPT hu𝒯) = u𝒯 := by
  unfold unitTimeVec; simp [ET.dimNorm_smul, abs_of_pos (rayRatio_pos ET.posRay_𝒱 hu𝒯 _)]
theorem unitTimeVec_eq_of_mem_of_dimNorm {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {ε : T} (hε : ε ∈ PT)
    (hn : ET.dimNorm ε = u𝒯) : ε = unitTimeVec ET hPT hu𝒯 := by
  obtain ⟨c, hc, rfl⟩ := (hPT.mem_iff_exists_pos_smul (unitTimeVec_mem ET hPT hu𝒯) ε).mp hε
  rw [show c = 1 from smul_left_injective ℝ (ET.posRay_𝒱.ne_zero_of_mem hu𝒯)
    (by simpa [ET.dimNorm_smul, abs_of_pos hc] using hn), one_smul]
theorem unitTimeVec_eq_smul_rayRatio {u₁ u₂} (hu₁ : u₁ ∈ P𝒯) (hu₂ : u₂ ∈ P𝒯) :
    unitTimeVec ET hPT hu₂ = rayRatio ET.posRay_𝒱 hu₁ u₂ • unitTimeVec ET hPT hu₁ :=
  (unitTimeVec_eq_of_mem_of_dimNorm ET hPT hu₂ (hPT.smul_mem (rayRatio_pos ET.posRay_𝒱 hu₂ hu₁)
    (unitTimeVec_mem ET hPT hu₁)) (by simp [ET.dimNorm_smul, abs_of_pos (rayRatio_pos
      ET.posRay_𝒱 hu₂ hu₁)])).symm
@[simp] theorem unitTimeVec_neg_orient {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) :
    unitTimeVec ET hPT.neg hu𝒯 = -unitTimeVec ET hPT hu𝒯 := (unitTimeVec_eq_of_mem_of_dimNorm ET
  hPT.neg hu𝒯 (Set.neg_mem_neg.mpr (unitTimeVec_mem ET hPT hu𝒯)) (by simp)).symm
/-- Time coordinate of `t` relative to `t₀` in units of `unitTimeVec ET hPT hu𝒯`. -/
noncomputable abbrev tCoord {mathsfT : Type*} [AddTorsor T mathsfT] {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    (t₀ t : mathsfT) : ℝ :=
  coordOfNonzero ET.finrank_V (hPT.ne_zero_of_mem (unitTimeVec_mem ET hPT hu𝒯)) (t -ᵥ t₀)
theorem tCoord_def {mathsfT : Type*} [AddTorsor T mathsfT] {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    (t₀ t : mathsfT) :
    tCoord ET hPT hu𝒯 t₀ t =
      coordOfNonzero ET.finrank_V (hPT.ne_zero_of_mem (unitTimeVec_mem ET hPT hu𝒯)) (t -ᵥ t₀) :=
  rfl
@[simp] theorem tCoord_self {mathsfT : Type*} [AddTorsor T mathsfT] {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    (t₀ : mathsfT) : tCoord ET hPT hu𝒯 t₀ t₀ = 0 := by
  rw [tCoord_def, vsub_self, map_zero]
@[simp] theorem tCoord_smul_vadd {mathsfT : Type*} [AddTorsor T mathsfT] {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    (t₀ : mathsfT) (s : ℝ) :
    tCoord ET hPT hu𝒯 t₀ (s • unitTimeVec ET hPT hu𝒯 +ᵥ t₀) = s := by
  rw [tCoord_def, vadd_vsub, map_smul, coordOfNonzero_self, smul_eq_mul, mul_one]
end Orientations
/-! ### Velocity, acceleration, and time-reflection variance -/
private lemma dualInv_eq_inv_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : finrank ℝ E = 1) {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (heq : w = c • u) : dualInv hdim w hw = c⁻¹ • dualInv hdim u hu := by
  subst heq; exact dualInv_smul hdim hu hc
section Kinematics
variable {𝒯 T mathsfT W P_sp V A : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] {P𝒯 : Set 𝒯}
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT] [AddCommGroup W] [Module ℝ W]
  [AddTorsor W P_sp] [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
section ExplicitWV
variable (W V)
/-- Linear equivalence `W ≃ₗ[ℝ] W ⊗[ℝ] Dual ℝ 𝒯` induced by a positive time unit `u𝒯 ∈ P𝒯`. -/
noncomputable def velUnitEquiv (hP𝒯 : IsOneDimPosRay P𝒯) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) :
    W ≃ₗ[ℝ] (W ⊗[ℝ] Dual ℝ 𝒯) := rTensorUnitEquiv W (by
  have := hP𝒯.finiteDimensional; rw [Subspace.dual_finrank_eq, hP𝒯.finrank_eq_one])
  (dualInv_ne_zero hP𝒯.finrank_eq_one u𝒯 (hP𝒯.ne_zero_of_mem hu𝒯))
@[simp] theorem velUnitEquiv_apply (hP𝒯 : IsOneDimPosRay P𝒯) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (w : W) :
    velUnitEquiv W hP𝒯 hu𝒯 w = w ⊗ₜ dualInv hP𝒯.finrank_eq_one u𝒯 (hP𝒯.ne_zero_of_mem hu𝒯) := by
  unfold velUnitEquiv; exact rTensorUnitEquiv_apply _ _ _ w
theorem velUnitEquiv_symm_apply_other (hP𝒯 : IsOneDimPosRay P𝒯) {u₁ u₂} (hu₁ : u₁ ∈ P𝒯)
    (hu₂ : u₂ ∈ P𝒯) (w : W) : (velUnitEquiv W hP𝒯 hu₂).symm (velUnitEquiv W hP𝒯 hu₁ w) =
      rayRatio hP𝒯 hu₁ u₂ • w := by
  have hc := (rayRatio_pos hP𝒯 hu₂ hu₁).ne'
  have hd := dualInv_eq_inv_smul hP𝒯.finrank_eq_one (hP𝒯.ne_zero_of_mem hu₁)
    (hP𝒯.ne_zero_of_mem hu₂) hc (rayRatio_smul_right hP𝒯 hu₁ u₂).symm
  apply (velUnitEquiv W hP𝒯 hu₂).injective; rw [LinearEquiv.apply_symm_apply, velUnitEquiv_apply,
    velUnitEquiv_apply, hd, smul_tmul_smul, mul_inv_cancel₀ hc, one_smul]
/-- Canonical linear equivalence `((V ⊗[ℝ] Dual ℝ 𝒯) ⊗[ℝ] Dual ℝ 𝒯) ≃ₗ[ℝ] V ⊗[ℝ] 𝒯^(-2)`. -/
noncomputable def dualSquareToIntPowNegTwo (hdim𝒯 : finrank ℝ 𝒯 = 1) :
    ((V ⊗[ℝ] Dual ℝ 𝒯) ⊗[ℝ] Dual ℝ 𝒯) ≃ₗ[ℝ] (V ⊗[ℝ] intTensorPow 𝒯 (-2)) :=
  TensorProduct.assoc ℝ V (Dual ℝ 𝒯) (Dual ℝ 𝒯) ≪≫ₗ TensorProduct.congr (.refl ℝ V)
    (TensorProduct.congr (intPowNegOneEquiv 𝒯).symm (intPowNegOneEquiv 𝒯).symm ≪≫ₗ
      cancelPow hdim𝒯 (-1) (-1))
@[simp] theorem dualSquareToIntPowNegTwo_tmul (hdim𝒯 : finrank ℝ 𝒯 = 1) (v : V) (g f : Dual ℝ 𝒯) :
    dualSquareToIntPowNegTwo V hdim𝒯 ((v ⊗ₜ g) ⊗ₜ f) = v ⊗ₜ cancelPow hdim𝒯 (-1) (-1)
      ((intPowNegOneEquiv 𝒯).symm g ⊗ₜ (intPowNegOneEquiv 𝒯).symm f) := by
  unfold dualSquareToIntPowNegTwo; simp
theorem dualSquareToIntPowNegTwo_tmul_dualInv (hdim𝒯 : finrank ℝ 𝒯 = 1) (v : V) {u𝒯 : 𝒯}
    (hu𝒯 : u𝒯 ≠ 0) : dualSquareToIntPowNegTwo V hdim𝒯
      ((v ⊗ₜ dualInv hdim𝒯 u𝒯 hu𝒯) ⊗ₜ dualInv hdim𝒯 u𝒯 hu𝒯) =
      v ⊗ₜ zpowQuantity hdim𝒯 u𝒯 hu𝒯 (-2) := by
  simp [(intPowNegOneEquiv 𝒯).injective (by simp : intPowNegOneEquiv 𝒯
    ((intPowNegOneEquiv 𝒯).symm (dualInv hdim𝒯 u𝒯 hu𝒯)) =
      intPowNegOneEquiv 𝒯 (zpowQuantity hdim𝒯 u𝒯 hu𝒯 (-1))),
    cancelPow_zpowQuantity hdim𝒯 hu𝒯 (-1) (-1)]
end ExplicitWV
theorem finiteDimensional_tensor_dual [FiniteDimensional ℝ W] (hP𝒯 : IsOneDimPosRay P𝒯) :
    FiniteDimensional ℝ (W ⊗[ℝ] Dual ℝ 𝒯) := ((Basis.ofVectorSpace ℝ W).map
  (velUnitEquiv W hP𝒯 hP𝒯.nonempty.some_mem)).finiteDimensional_of_finite
/-- Difference quotient `(x(ε +ᵥ t) -ᵥ x(t)) ⊗ₜ |ε|⁻¹` in `W ⊗[ℝ] Dual ℝ 𝒯`. -/
noncomputable def velocityDiffQuot (ET : OneDimEuclideanSpace P𝒯 T) (x : mathsfT → P_sp)
    (t : mathsfT) (ε : T) (hε : ε ≠ 0) : W ⊗[ℝ] Dual ℝ 𝒯 :=
  (x (ε +ᵥ t) -ᵥ x t) ⊗ₜ dualInv ET.posRay_𝒱.finrank_eq_one (ET.dimNorm ε)
    (ET.dimNorm_ne_zero_iff.mpr hε)
/-- Differentiability predicate for velocity `v ∈ W ⊗[ℝ] Dual ℝ 𝒯` at `t`. -/
def HasVelocityAt (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (x : mathsfT → P_sp) (t : mathsfT) (v : W ⊗[ℝ] Dual ℝ 𝒯) : Prop :=
  ∀ {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (φ : W →ₗ[ℝ] ℝ), HasDerivAt
    (fun s : ℝ ↦ φ (x (s • unitTimeVec ET hPT hu𝒯 +ᵥ t) -ᵥ x t))
    (φ ((velUnitEquiv W ET.posRay_𝒱 hu𝒯).symm v)) 0
theorem hasVelocityAt_def (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (x : mathsfT → P_sp) (t : mathsfT) (v : W ⊗[ℝ] Dual ℝ 𝒯) :
    HasVelocityAt ET hPT x t v ↔ ∀ {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (φ : W →ₗ[ℝ] ℝ), HasDerivAt
      (fun s : ℝ ↦ φ (x (s • unitTimeVec ET hPT hu𝒯 +ᵥ t) -ᵥ x t))
      (φ ((velUnitEquiv W ET.posRay_𝒱 hu𝒯).symm v)) 0 := by unfold HasVelocityAt; rfl
section ImplicitOrient
variable {ET : OneDimEuclideanSpace P𝒯 T} {PT : Set T} {hPT : IsOneDimPosRay PT}
  {x : mathsfT → P_sp} {t : mathsfT} {v : W ⊗[ℝ] Dual ℝ 𝒯}
theorem HasVelocityAt.tendsto_velocityDiffQuot_posRay [FiniteDimensional ℝ W]
    (hv : HasVelocityAt ET hPT x t v) : Tendsto (fun ε : T ↦
        by classical exact if hε : ε = 0 then 0 else velocityDiffQuot ET x t ε hε)
      (@nhdsWithin T (moduleTopology ℝ T) 0 PT)
      (@nhds (W ⊗[ℝ] Dual ℝ 𝒯) (moduleTopology ℝ (W ⊗[ℝ] Dual ℝ 𝒯)) v) := by
  classical obtain ⟨u𝒯, hu𝒯⟩ := ET.posRay_𝒱.nonempty; let Z := W ⊗[ℝ] Dual ℝ 𝒯
  let _ := moduleTopology ℝ T; let _ := moduleTopology ℝ Z
  have : IsModuleTopology ℝ T := ⟨rfl⟩; have : IsModuleTopology ℝ Z := ⟨rfl⟩
  set e := unitTimeVec ET hPT hu𝒯; have heP := unitTimeVec_mem ET hPT hu𝒯
  have he0 := hPT.ne_zero_of_mem heP; let σ := coordOfNonzero ET.finrank_V he0
  let b := Basis.ofVectorSpace ℝ W; let bZ : Basis _ ℝ Z := b.map (velUnitEquiv W ET.posRay_𝒱 hu𝒯)
  have hσ_pos (ε) (hεP : ε ∈ PT) : 0 < σ ε := by
    obtain ⟨c, hc, rfl⟩ := (hPT.mem_iff_exists_pos_smul heP ε).mp hεP; simpa [σ] using hc
  have hσ_tend : Tendsto σ (nhdsWithin 0 PT) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within σ
      (((continuous_linearMap_modTop ⟨rfl⟩ inferInstance σ).tendsto' 0 0 (map_zero σ)).mono_left
        nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε hεP ↦ (hσ_pos ε hεP).ne')
  have hcoord : Tendsto (fun s : ℝ ↦ fun k ↦ s⁻¹ * b.coord k (x (s • e +ᵥ t) -ᵥ x t))
      (nhdsWithin 0 {0}ᶜ) (nhds (bZ.equivFun v)) := tendsto_pi_nhds.mpr fun k ↦ by
    simpa [bZ, Basis.equivFun_apply, Basis.map_repr] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hv hu𝒯 (b.coord k))
  have hcomp := ((continuous_linearMap_modTop inferInstance ⟨rfl⟩
    bZ.equivFun.symm.toLinearMap).tendsto (bZ.equivFun v)).comp (hcoord.comp hσ_tend)
  rw [LinearEquiv.coe_coe, bZ.equivFun.symm_apply_apply] at hcomp
  refine hcomp.congr' (Filter.eventually_inf_principal.mpr (Eventually.of_forall fun ε hεP ↦ ?_))
  have hε0 := hPT.ne_zero_of_mem hεP; have hc := hσ_pos ε hεP
  have hε_eq : σ ε • e = ε := coordOfNonzero_smul_gen ET.finrank_V he0 ε
  have hd := dualInv_eq_inv_smul ET.posRay_𝒱.finrank_eq_one (ET.posRay_𝒱.ne_zero_of_mem hu𝒯)
    (ET.dimNorm_ne_zero_iff.mpr hε0) hc.ne'
    (by nth_rw 1 [← hε_eq]; simp [e, ET.dimNorm_smul, abs_of_pos hc])
  simp only [Function.comp_apply, Basis.equivFun_symm_apply, hε0, ↓reduceDIte, velocityDiffQuot,
    hd, tmul_smul, smul_tmul', bZ, Basis.map_apply, ← map_smul, ← map_sum]
  rw [← velUnitEquiv_apply W ET.posRay_𝒱 hu𝒯]; congr 1
  simp only [hε_eq, mul_smul, ← Finset.smul_sum, Basis.coord_apply, b.sum_repr]
private lemma vel_neg_aux {PT₁ PT₂ : Set T} {hPT₁ : IsOneDimPosRay PT₁}
    {hPT₂ : IsOneDimPosRay PT₂} (heq : PT₂ = -PT₁) (h : HasVelocityAt ET hPT₁ x t v) :
    HasVelocityAt ET hPT₂ x t (-v) := by
  subst heq; intro u𝒯 hu𝒯 φ
  convert (HasDerivAt.comp (0 : ℝ) (by simpa using h hu𝒯 φ) (hasDerivAt_id (0 : ℝ)).neg) using 1
  exacts [funext fun s ↦ by simp [unitTimeVec_neg_orient ET hPT₁ hu𝒯, neg_smul], by simp]
theorem HasVelocityAt.unique {v₁ v₂ : W ⊗[ℝ] Dual ℝ 𝒯}
    (h₁ : HasVelocityAt ET hPT x t v₁) (h₂ : HasVelocityAt ET hPT x t v₂) : v₁ = v₂ := by
  obtain ⟨u𝒯, hu𝒯⟩ := ET.posRay_𝒱.nonempty; let b := Basis.ofVectorSpace ℝ W
  exact (velUnitEquiv W ET.posRay_𝒱 hu𝒯).symm.injective
    (b.ext_elem fun k ↦ (h₁ hu𝒯 (b.coord k)).unique (h₂ hu𝒯 (b.coord k)))
/-- Velocity `dx/dt ∈ W ⊗[ℝ] Dual ℝ 𝒯` of `x : mathsfT → P_sp` at `t` along time orientation
`PT`. -/
noncomputable def velocity (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (x : mathsfT → P_sp) (t : mathsfT) : W ⊗[ℝ] Dual ℝ 𝒯 := by
  classical exact if h : ∃ v, HasVelocityAt ET hPT x t v then Classical.choose h else 0
theorem HasVelocityAt.velocity_eq (hv : HasVelocityAt ET hPT x t v) :
    velocity ET hPT x t = v := by
  unfold velocity; have hex : ∃ w, HasVelocityAt ET hPT x t w := ⟨v, hv⟩
  simp only [hex, ↓reduceDIte]; exact HasVelocityAt.unique (Classical.choose_spec hex) hv
theorem velocity_eq_zero_of_not_exists (h : ¬ ∃ v, HasVelocityAt ET hPT x t v) :
    velocity ET hPT x t = 0 := by unfold velocity; simp [h]
private lemma vel_eq_neg {PT₁ PT₂ : Set T} {hPT₁ : IsOneDimPosRay PT₁} {hPT₂ : IsOneDimPosRay PT₂}
    {x₁ x₂ : mathsfT → P_sp}
    (hiff : ∀ v, HasVelocityAt ET hPT₁ x₁ t v ↔ HasVelocityAt ET hPT₂ x₂ t (-v)) :
    velocity ET hPT₁ x₁ t = -velocity ET hPT₂ x₂ t := by
  classical by_cases hex : ∃ v, HasVelocityAt ET hPT₂ x₂ t v
  · obtain ⟨v, hv⟩ := hex; rw [HasVelocityAt.velocity_eq hv,
      HasVelocityAt.velocity_eq ((hiff (-v)).mpr (by rwa [neg_neg]))]
  · rw [velocity_eq_zero_of_not_exists hex, velocity_eq_zero_of_not_exists fun ⟨w, hw⟩ ↦
      hex ⟨-w, (hiff w).mp hw⟩, neg_zero]
end ImplicitOrient
variable (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
theorem hasVelocityAt_neg_orient_iff (x : mathsfT → P_sp) (t : mathsfT) (v : W ⊗[ℝ] Dual ℝ 𝒯) :
    HasVelocityAt ET hPT.neg x t v ↔ HasVelocityAt ET hPT x t (-v) :=
  ⟨vel_neg_aux (neg_neg PT).symm, fun h ↦ neg_neg v ▸ vel_neg_aux rfl h⟩
@[simp] theorem velocity_neg_orient (x : mathsfT → P_sp) (t : mathsfT) :
    velocity ET hPT.neg x t = -velocity ET hPT x t :=
  vel_eq_neg (hasVelocityAt_neg_orient_iff ET hPT x t)
private lemma vel_neg_fun (f : mathsfT → W) (t : mathsfT) :
    velocity ET hPT (fun s ↦ -f s) t = -velocity ET hPT f t :=
  vel_eq_neg fun _ ↦ ⟨fun h _ hu𝒯 φ ↦ by simpa [sub_neg_eq_add, add_comm] using h hu𝒯 (-φ),
    fun h _ hu𝒯 φ ↦ by simpa [neg_sub', sub_eq_add_neg, add_comm] using h hu𝒯 (-φ)⟩
/-- Second time derivative `d²x/dt² ∈ V ⊗[ℝ] 𝒯^(-2)` of `x : mathsfT → A` along orientation
`PT`. -/
noncomputable def acceleration (x : mathsfT → A) (t : mathsfT) : V ⊗[ℝ] intTensorPow 𝒯 (-2) :=
  dualSquareToIntPowNegTwo V ET.posRay_𝒱.finrank_eq_one
    (velocity (P_sp := V ⊗[ℝ] Dual ℝ 𝒯) ET hPT (velocity ET hPT x) t)
theorem acceleration_def (x : mathsfT → A) (t : mathsfT) : acceleration ET hPT x t =
    dualSquareToIntPowNegTwo V ET.posRay_𝒱.finrank_eq_one
      (velocity (P_sp := V ⊗[ℝ] Dual ℝ 𝒯) ET hPT (velocity ET hPT x) t) := by
  unfold acceleration; rfl
@[simp] theorem acceleration_neg_orient (x : mathsfT → A) (t : mathsfT) :
    acceleration ET hPT.neg x t = acceleration ET hPT x t := by
  unfold acceleration
  rw [funext (velocity_neg_orient ET hPT x), vel_neg_fun ET hPT.neg (velocity ET hPT x) t,
    velocity_neg_orient (P_sp := V ⊗[ℝ] Dual ℝ 𝒯) ET hPT (velocity ET hPT x) t, neg_neg]
theorem acceleration_indep_orient {PT₁ PT₂ : Set T}
    (hPT₁ : IsOneDimPosRay PT₁) (hPT₂ : IsOneDimPosRay PT₂) (x : mathsfT → A) (t : mathsfT) :
    acceleration ET hPT₁ x t = acceleration ET hPT₂ x t := by
  rcases (isOneDimPosRay_iff_eq_or_eq_neg hPT₂ PT₁).mp hPT₁ with rfl | rfl
  exacts [rfl, acceleration_neg_orient ET hPT₂ x t]
/-- Orientation-independent second time derivative `d²x/dt² ∈ V ⊗[ℝ] 𝒯^(-2)`. -/
noncomputable def accelerationOf (x : mathsfT → A) (t : mathsfT) : V ⊗[ℝ] intTensorPow 𝒯 (-2) :=
  acceleration ET (Classical.choose_spec (exists_timeOrientation ET)) x t
@[simp] theorem acceleration_eq_accelerationOf (x : mathsfT → A)
    (t : mathsfT) : acceleration ET hPT x t = accelerationOf ET x t :=
  acceleration_indep_orient ET hPT (Classical.choose_spec (exists_timeOrientation ET)) x t
private lemma vel_vadd_coord {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (t₀ : mathsfT)
    (p₀ : P_sp) (g g' : ℝ → W)
    (hg : ∀ (τ : ℝ) (φ : W →ₗ[ℝ] ℝ), HasDerivAt (fun r ↦ φ (g r)) (φ (g' τ)) τ) (t : mathsfT) :
    velocity ET hPT (fun t' ↦ g (tCoord ET hPT hu𝒯 t₀ t') +ᵥ p₀) t =
      velUnitEquiv W ET.posRay_𝒱 hu𝒯 (g' (tCoord ET hPT hu𝒯 t₀ t)) := by
  apply HasVelocityAt.velocity_eq; intro u𝒯' hu𝒯' φ
  set s := tCoord ET hPT hu𝒯 t₀; set c := rayRatio ET.posRay_𝒱 hu𝒯 u𝒯'
  have hs_lin (r : ℝ) : s (r • unitTimeVec ET hPT hu𝒯' +ᵥ t) = s t + c * r := by
    dsimp [s, tCoord]; rw [unitTimeVec_eq_smul_rayRatio ET hPT hu𝒯 hu𝒯', smul_smul,
      vadd_vsub_assoc, map_add, map_smul, coordOfNonzero_self, smul_eq_mul, mul_one, add_comm,
      mul_comm]
  have haff : HasDerivAt (fun r ↦ s t + c * r) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add (s t)
  have h0 : HasDerivAt (fun r ↦ φ (g r)) (φ (g' (s t))) (s t + c * 0) := by simpa using hg (s t) φ
  convert (h0.comp (0 : ℝ) haff).sub_const (φ (g (s t))) using 1
  · ext r; simp [Function.comp_apply, hs_lin r, vadd_vsub_vadd_cancel_right]
  · rw [velUnitEquiv_symm_apply_other W ET.posRay_𝒱 hu𝒯 hu𝒯', map_smul, smul_eq_mul, mul_comm]
end Kinematics
/-! ### Gravitational force-per-mass-per-`Γ` sum and gravitational acceleration -/
/-- Fundamental quantity ranges `(ℒ, 𝒯, ℳ)` indexed by `Fin 3`. -/
abbrev mechRanges (ℒ 𝒯 ℳ : Type u) : Fin 3 → Type u | 0 => ℒ | 1 => 𝒯 | 2 => ℳ
instance instAddCommGroupMechRanges (ℒ 𝒯 ℳ : Type u) [AddCommGroup ℒ] [AddCommGroup 𝒯]
    [AddCommGroup ℳ] : ∀ i, AddCommGroup (mechRanges ℒ 𝒯 ℳ i) | 0 | 1 | 2 => inferInstance
instance instModuleMechRanges (ℒ 𝒯 ℳ : Type u) [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯]
    [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ] : ∀ i, Module ℝ (mechRanges ℒ 𝒯 ℳ i)
  | 0 | 1 | 2 => inferInstance
/-- Positive rays `(Pℒ, P𝒯, Pℳ)` indexed by `Fin 3` over `mechRanges ℒ 𝒯 ℳ`. -/
abbrev mechPos {ℒ 𝒯 ℳ : Type u} (Pℒ : Set ℒ) (P𝒯 : Set 𝒯) (Pℳ : Set ℳ) :
    ∀ i, Set (mechRanges ℒ 𝒯 ℳ i) | 0 => Pℒ | 1 => P𝒯 | 2 => Pℳ
/-- Triple of fundamental quantities `(qℒ, q𝒯, qℳ)` indexed by `Fin 3`. -/
abbrev mechTriple {ℒ 𝒯 ℳ : Type u} (qℒ : ℒ) (q𝒯 : 𝒯) (qℳ : ℳ) :
    ∀ i, mechRanges ℒ 𝒯 ℳ i | 0 => qℒ | 1 => q𝒯 | 2 => qℳ
/-- Dimensional exponent vector `(3, -2, -1)` of the gravitational constant `Γ`. -/
abbrev gammaDim : Fin 3 → ℤ := ![(3 : ℤ), -2, -1]
/-- Dimensional exponent vector `(-3, 0, 1)` of the pairwise gravitational sum factor
`m_j / |x_j - x_i|³`. -/
abbrev gravSumDim : Fin 3 → ℤ := ![(-3 : ℤ), 0, 1]
@[simp] theorem gammaDim_zero : gammaDim 0 = 3 := rfl
@[simp] theorem gammaDim_one : gammaDim 1 = -2 := rfl
@[simp] theorem gammaDim_two : gammaDim 2 = -1 := rfl
@[simp] theorem gravSumDim_zero : gravSumDim 0 = -3 := rfl
@[simp] theorem gravSumDim_one : gravSumDim 1 = 0 := rfl
@[simp] theorem gravSumDim_two : gravSumDim 2 = 1 := rfl
theorem mechTriple_ne_zero {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [AddCommGroup 𝒯] [AddCommGroup ℳ]
    {qℒ : ℒ} {q𝒯 : 𝒯} {qℳ : ℳ} (hℒ : qℒ ≠ 0) (h𝒯 : q𝒯 ≠ 0) (hℳ : qℳ ≠ 0) :
    ∀ i, mechTriple qℒ q𝒯 qℳ i ≠ 0 | 0 => hℒ | 1 => h𝒯 | 2 => hℳ
theorem mechTriple_mem_mechPos {ℒ 𝒯 ℳ : Type u} {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ} {qℒ} {q𝒯}
    {qℳ} (hℒ : qℒ ∈ Pℒ) (h𝒯 : q𝒯 ∈ P𝒯) (hℳ : qℳ ∈ Pℳ) :
    ∀ i, mechTriple qℒ q𝒯 qℳ i ∈ mechPos Pℒ P𝒯 Pℳ i | 0 => hℒ | 1 => h𝒯 | 2 => hℳ
theorem dm_congr {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, finrank ℝ (R i) = 1) {r₁ r₂ : ∀ i, R i}
    (hr₁ : ∀ i, r₁ i ≠ 0) (hr₂ : ∀ i, r₂ i ≠ 0) (heq : r₁ = r₂) (d : Fin N → ℤ) :
    derivedMonomial hdim r₁ hr₁ d = derivedMonomial hdim r₂ hr₂ d := by subst heq; rfl
section GravitationalForce
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
theorem isOneDimPosRay_mechPos (hℒ : IsOneDimPosRay Pℒ) (h𝒯 : IsOneDimPosRay P𝒯)
    (hℳ : IsOneDimPosRay Pℳ) : ∀ i, IsOneDimPosRay (mechPos Pℒ P𝒯 Pℳ i)
  | 0 => hℒ | 1 => h𝒯 | 2 => hℳ
theorem finrank_mechRanges (hℒ : IsOneDimPosRay Pℒ) (h𝒯 : IsOneDimPosRay P𝒯)
    (hℳ : IsOneDimPosRay Pℳ) (i : Fin 3) : finrank ℝ (mechRanges ℒ 𝒯 ℳ i) = 1 :=
  (isOneDimPosRay_mechPos hℒ h𝒯 hℳ i).finrank_eq_one
/-- Derived monomial formed from fundamental positive units `(uℒ, u𝒯, uℳ)` at exponent `d`. -/
noncomputable abbrev mechUnitMonomial (hℒ : IsOneDimPosRay Pℒ) (h𝒯 : IsOneDimPosRay P𝒯)
    (hℳ : IsOneDimPosRay Pℳ) {uℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ} (huℳ : uℳ ∈ Pℳ) :=
  derivedMonomial (finrank_mechRanges hℒ h𝒯 hℳ) (mechTriple uℒ u𝒯 uℳ) (mechTriple_ne_zero
    (hℒ.ne_zero_of_mem huℒ) (h𝒯.ne_zero_of_mem hu𝒯) (hℳ.ne_zero_of_mem huℳ))
theorem mechUnitMonomial_def (hℒ : IsOneDimPosRay Pℒ) (h𝒯 : IsOneDimPosRay P𝒯)
    (hℳ : IsOneDimPosRay Pℳ) {uℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ} (huℳ : uℳ ∈ Pℳ)
    (d : Fin 3 → ℤ) :
    mechUnitMonomial hℒ h𝒯 hℳ huℒ hu𝒯 huℳ d =
      derivedMonomial (finrank_mechRanges hℒ h𝒯 hℳ) (mechTriple uℒ u𝒯 uℳ)
        (mechTriple_ne_zero (hℒ.ne_zero_of_mem huℒ) (h𝒯.ne_zero_of_mem hu𝒯)
          (hℳ.ne_zero_of_mem huℳ)) d :=
  rfl
theorem mechUnitMonomial_mem (hℒ : IsOneDimPosRay Pℒ) (h𝒯 : IsOneDimPosRay P𝒯)
    (hℳ : IsOneDimPosRay Pℳ) {uℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ} (huℳ : uℳ ∈ Pℳ)
    (d : Fin 3 → ℤ) : mechUnitMonomial hℒ h𝒯 hℳ huℒ hu𝒯 huℳ d ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) d :=
  derivedMonomial_mem_derivedPos (isOneDimPosRay_mechPos hℒ h𝒯 hℳ)
    (mechTriple_mem_mechPos huℒ hu𝒯 huℳ) d
/-- Positive real ratio of a mechanical derived quantity relative to `mechUnitMonomial`. -/
noncomputable abbrev mechRayRatio (hℒ : IsOneDimPosRay Pℒ) (h𝒯 : IsOneDimPosRay P𝒯)
    (hℳ : IsOneDimPosRay Pℳ) {uℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ} (huℳ : uℳ ∈ Pℳ)
    {d : Fin 3 → ℤ} := rayRatio (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hℒ h𝒯 hℳ) d)
  (mechUnitMonomial_mem hℒ h𝒯 hℳ huℒ hu𝒯 huℳ d)
section MechHelpers
variable (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯) (hPℳ : IsOneDimPosRay Pℳ)
theorem derivedMonomial_mechTriple_smul {uℒ : ℒ} (huℒ : uℒ ≠ 0) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ≠ 0) {uℳ : ℳ}
    (huℳ : uℳ ≠ 0) {cℒ c𝒯 cℳ : ℝ} (hcℒ : cℒ ≠ 0) (hc𝒯 : c𝒯 ≠ 0) (hcℳ : cℳ ≠ 0) (d : Fin 3 → ℤ) :
    derivedMonomial (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple (cℒ • uℒ) (c𝒯 • u𝒯) (cℳ • uℳ))
      (mechTriple_ne_zero (smul_ne_zero hcℒ huℒ) (smul_ne_zero hc𝒯 hu𝒯) (smul_ne_zero hcℳ huℳ))
      d = (cℒ ^ d 0 * c𝒯 ^ d 1 * cℳ ^ d 2) • derivedMonomial (finrank_mechRanges hPℒ hP𝒯 hPℳ)
        (mechTriple uℒ u𝒯 uℳ) (mechTriple_ne_zero huℒ hu𝒯 huℳ) d := by
  have h := derivedMonomial_smul (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple uℒ u𝒯 uℳ)
    (mechTriple_ne_zero huℒ hu𝒯 huℳ) (c := ![cℒ, c𝒯, cℳ])
    (fun i ↦ by fin_cases i <;> assumption) d
  simpa [Fin.prod_univ_three, mul_assoc] using
    (dm_congr _ _ _ (by ext i; fin_cases i <;> rfl) d).trans h
theorem mechUnitMonomial_change_units {uℒ uℒ' : ℒ} (huℒ : uℒ ∈ Pℒ) (huℒ' : uℒ' ∈ Pℒ)
    {u𝒯 u𝒯' : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (hu𝒯' : u𝒯' ∈ P𝒯) {uℳ uℳ' : ℳ} (huℳ : uℳ ∈ Pℳ)
    (huℳ' : uℳ' ∈ Pℳ) (d : Fin 3 → ℤ) :
    mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ' hu𝒯' huℳ' d =
      (rayRatio hPℒ huℒ uℒ' ^ d 0 * rayRatio hP𝒯 hu𝒯 u𝒯' ^ d 1 *
          rayRatio hPℳ huℳ uℳ' ^ d 2) •
        mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ d := by
  have hcℒ := (rayRatio_pos hPℒ huℒ' huℒ).ne'
  have hc𝒯 := (rayRatio_pos hP𝒯 hu𝒯' hu𝒯).ne'
  have hcℳ := (rayRatio_pos hPℳ huℳ' huℳ).ne'
  have h := derivedMonomial_mechTriple_smul hPℒ hP𝒯 hPℳ (hPℒ.ne_zero_of_mem huℒ)
    (hP𝒯.ne_zero_of_mem hu𝒯) (hPℳ.ne_zero_of_mem huℳ) hcℒ hc𝒯 hcℳ d
  have heq : mechTriple (rayRatio hPℒ huℒ uℒ' • uℒ) (rayRatio hP𝒯 hu𝒯 u𝒯' • u𝒯)
      (rayRatio hPℳ huℳ uℳ' • uℳ) = mechTriple uℒ' u𝒯' uℳ' := by
    ext i; fin_cases i <;> exact rayRatio_smul_right _ _ _
  exact (dm_congr _ _ _ heq.symm d).trans h
theorem rayRatio_change_base {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {u u' : W} (hu : u ∈ P) (hu' : u' ∈ P) (w : W) :
    rayRatio hP hu' w = rayRatio hP hu w / rayRatio hP hu u' := by
  have hc := rayRatio_pos hP hu' hu
  have hbase := rayRatio_smul_base hP hu hc w
  have heq : rayRatio hP hu u' • u = u' := rayRatio_smul_right hP hu u'
  have h_congr : ∀ {x y : W} (hx : x ∈ P) (hy : y ∈ P), x = y →
      rayRatio hP hx w = rayRatio hP hy w := by rintro x y hx hy rfl; rfl
  exact (h_congr hu' _ heq.symm).trans hbase
theorem mechRayRatio_change_units {uℒ uℒ' : ℒ} (huℒ : uℒ ∈ Pℒ) (huℒ' : uℒ' ∈ Pℒ)
    {u𝒯 u𝒯' : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (hu𝒯' : u𝒯' ∈ P𝒯) {uℳ uℳ' : ℳ} (huℳ : uℳ ∈ Pℳ)
    (huℳ' : uℳ' ∈ Pℳ) {d : Fin 3 → ℤ} (q : derivedRange (mechRanges ℒ 𝒯 ℳ) d) :
    mechRayRatio hPℒ hP𝒯 hPℳ huℒ' hu𝒯' huℳ' q =
      mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ q /
        (rayRatio hPℒ huℒ uℒ' ^ d 0 * rayRatio hP𝒯 hu𝒯 u𝒯' ^ d 1 *
          rayRatio hPℳ huℳ uℳ' ^ d 2) := by
  have hcℒ := rayRatio_pos hPℒ huℒ' huℒ; have hc𝒯 := rayRatio_pos hP𝒯 hu𝒯' hu𝒯
  have hcℳ := rayRatio_pos hPℳ huℳ' huℳ
  have hpos : 0 < rayRatio hPℒ huℒ uℒ' ^ d 0 * rayRatio hP𝒯 hu𝒯 u𝒯' ^ d 1 *
      rayRatio hPℳ huℳ uℳ' ^ d 2 :=
    mul_pos (mul_pos (zpow_pos hcℒ _) (zpow_pos hc𝒯 _)) (zpow_pos hcℳ _)
  have hunit := mechUnitMonomial_change_units hPℒ hP𝒯 hPℳ huℒ huℒ' hu𝒯 hu𝒯' huℳ huℳ' d
  have hbase := rayRatio_smul_base (isOneDimPosRay_derivedPos
    (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) d) (mechUnitMonomial_mem hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ d)
    hpos q
  have h_congr : ∀ {x y : derivedRange (mechRanges ℒ 𝒯 ℳ) d}
      (hx : x ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) d) (hy : y ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) d),
      x = y → rayRatio (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) d) hx q =
        rayRatio (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) d) hy q := by
    rintro x y hx hy rfl; rfl
  exact (h_congr (mechUnitMonomial_mem hPℒ hP𝒯 hPℳ huℒ' hu𝒯' huℳ' d) _ hunit).trans hbase
/-- Canonical scalar contraction multiplying a `Γ`-quantity with a `gravSumDim`-quantity to yield
a scalar quantity in `𝒯^(-2)`. -/
noncomputable def contractGammaScalar (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    derivedRange (mechRanges ℒ 𝒯 ℳ) gravSumDim →ₗ[ℝ] intTensorPow 𝒯 (-2) :=
  let hdim := finrank_mechRanges hPℒ hP𝒯 hPℳ; let hu𝒯 := hP𝒯.ne_zero_of_mem hP𝒯.nonempty.some_mem
  let hu := mechTriple_ne_zero (hPℒ.ne_zero_of_mem hPℒ.nonempty.some_mem) hu𝒯
    (hPℳ.ne_zero_of_mem hPℳ.nonempty.some_mem)
  ((basisDerivedRange hdim _ hu gammaDim).repr Γ ()) • ((basisDerivedRange hdim _ hu
    gravSumDim).equiv (basisIntTensorPow hP𝒯.finrank_eq_one hu𝒯 (-2)) (.refl Unit)).toLinearMap
@[simp] theorem contractGammaScalar_derivedMonomial (vℒ : ℒ) (hvℒ : vℒ ≠ 0) (v𝒯 : 𝒯)
    (hv𝒯 : v𝒯 ≠ 0) (vℳ : ℳ) (hvℳ : vℳ ≠ 0) : contractGammaScalar hPℒ hP𝒯 hPℳ
      (derivedMonomial (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple vℒ v𝒯 vℳ)
        (mechTriple_ne_zero hvℒ hv𝒯 hvℳ) gammaDim)
      (derivedMonomial (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple vℒ v𝒯 vℳ)
        (mechTriple_ne_zero hvℒ hv𝒯 hvℳ) gravSumDim) =
      zpowQuantity hP𝒯.finrank_eq_one v𝒯 hv𝒯 (-2) := by
  unfold contractGammaScalar; have huℒ := hPℒ.ne_zero_of_mem hPℒ.nonempty.some_mem
  have hu𝒯 := hP𝒯.ne_zero_of_mem hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.ne_zero_of_mem hPℳ.nonempty.some_mem
  obtain ⟨cℒ, rfl⟩ := exists_smul_eq_of_finrank_eq_one hPℒ.finrank_eq_one huℒ vℒ
  obtain ⟨c𝒯, rfl⟩ := exists_smul_eq_of_finrank_eq_one hP𝒯.finrank_eq_one hu𝒯 v𝒯
  obtain ⟨cℳ, rfl⟩ := exists_smul_eq_of_finrank_eq_one hPℳ.finrank_eq_one huℳ vℳ
  have hcℒ := left_ne_zero_of_smul hvℒ; have hcℳ := left_ne_zero_of_smul hvℳ
  rw [derivedMonomial_mechTriple_smul hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ hcℒ (left_ne_zero_of_smul hv𝒯)
      hcℳ gammaDim, derivedMonomial_mechTriple_smul hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ hcℒ
      (left_ne_zero_of_smul hv𝒯) hcℳ gravSumDim,
    zpowQuantity_smul hP𝒯.finrank_eq_one hu𝒯 (left_ne_zero_of_smul hv𝒯) (-2)]
  simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, LinearEquiv.coe_coe,
    ← basisDerivedRange_apply (finrank_mechRanges hPℒ hP𝒯 hPℳ) _ _ _, Basis.repr_self,
    Finsupp.single_eq_same, Basis.equiv_apply, Equiv.refl_apply, basisIntTensorPow_apply,
    smul_eq_mul, mul_one, smul_smul]; congr 1; simp [gammaDim, gravSumDim]; field_simp [hcℒ, hcℳ]
@[simp] theorem contractGammaScalar_smul_gamma (c : ℝ)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    contractGammaScalar hPℒ hP𝒯 hPℳ (c • Γ) = c • contractGammaScalar hPℒ hP𝒯 hPℳ Γ := by
  unfold contractGammaScalar; ext q; simp [mul_smul]
end MechHelpers
variable (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯) (hPℳ : IsOneDimPosRay Pℳ)
  (mass : Particles → {m : ℳ // m ∈ Pℳ})
/-- Gravitational sum `∑_{j ≠ i} m_j (x_j(t) - x_i(t)) / ‖x_j(t) - x_i(t)‖³` in
`V ⊗[ℝ] derivedRange (mechRanges ℒ 𝒯 ℳ) gravSumDim`. -/
noncomputable def gravSum {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT)
    (i : Fin N) : V ⊗[ℝ] derivedRange (mechRanges ℒ 𝒯 ℳ) gravSumDim := by
  classical
  exact ∑ j ∈ Finset.univ.erase i, if h : x j t = x i t then 0 else (x j t -ᵥ x i t) ⊗ₜ
    mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ (EV.dimNorm_mem_pos (vsub_ne_zero.mpr h))
      hP𝒯.nonempty.some_mem (mass (P j)).2 gravSumDim
/-- Gravitational acceleration `Γ · gravSum` on particle `i` at time `t` in `V ⊗[ℝ] 𝒯^(-2)`. -/
noncomputable def gravAcc (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ}
    (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT)
    (i : Fin N) : V ⊗[ℝ] intTensorPow 𝒯 (-2) :=
  TensorProduct.map .id (contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ)
    (gravSum EV hP𝒯 hPℳ mass P x t i)
theorem gravAcc_def (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) : gravAcc EV hP𝒯 hPℳ mass Γ P x t i =
      TensorProduct.map .id (contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ)
        (gravSum EV hP𝒯 hPℳ mass P x t i) := by unfold gravAcc; rfl
@[simp] theorem gravAcc_smul_gamma (c : ℝ) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ}
    (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravAcc EV hP𝒯 hPℳ mass (c • Γ) P x t i = c • gravAcc EV hP𝒯 hPℳ mass Γ P x t i := by
  unfold gravAcc; rw [contractGammaScalar_smul_gamma, show TensorProduct.map (LinearMap.id :
      V →ₗ[ℝ] V) (c • contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ) =
    c • TensorProduct.map .id (contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ) from
      TensorProduct.ext' fun _ _ ↦ by simp [tmul_smul], LinearMap.smul_apply]
theorem gravSum_eq_sum_units {uℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ} (huℳ : uℳ ∈ Pℳ)
    {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravSum EV hP𝒯 hPℳ mass P x t i = (by
      classical
      exact (∑ j ∈ Finset.univ.erase i, if x j t = x i t then (0 : V) else
        (rayRatio hPℳ huℳ (mass (P j)).1 * (rayRatio EV.posRay_𝒱 huℒ
          (EV.dimNorm (x j t -ᵥ x i t))) ^ (-3 : ℤ)) • (x j t -ᵥ x i t)) ⊗ₜ
        mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gravSumDim) := by
  classical
  unfold gravSum; rw [sum_tmul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hne; · simp
  · set r := EV.dimNorm (x j t -ᵥ x i t); have hrP := EV.dimNorm_mem_pos (vsub_ne_zero.mpr hne)
    have hsm := derivedMonomial_mechTriple_smul EV.posRay_𝒱 hP𝒯 hPℳ
      (EV.posRay_𝒱.ne_zero_of_mem huℒ) (hP𝒯.ne_zero_of_mem hu𝒯) (hPℳ.ne_zero_of_mem huℳ)
      (rayRatio_pos EV.posRay_𝒱 hrP huℒ).ne' (rayRatio_pos hP𝒯 hP𝒯.nonempty.some_mem hu𝒯).ne'
      (rayRatio_pos hPℳ (mass (P j)).2 huℳ).ne' gravSumDim
    have htr : mechTriple r hP𝒯.nonempty.some (mass (P j)).1 =
        mechTriple (rayRatio EV.posRay_𝒱 huℒ r • uℒ) (rayRatio hP𝒯 hu𝒯 hP𝒯.nonempty.some • u𝒯)
          (rayRatio hPℳ huℳ (mass (P j)).1 • uℳ) := by
      ext k; fin_cases k; exacts [(rayRatio_smul_right EV.posRay_𝒱 huℒ r).symm,
        (rayRatio_smul_right hP𝒯 hu𝒯 _).symm, (rayRatio_smul_right hPℳ huℳ (mass (P j)).1).symm]
    dsimp only [mechUnitMonomial]; rw [(dm_congr _ _ _ htr gravSumDim).trans hsm, tmul_smul,
      smul_tmul']; congr 2; simp [gravSumDim, mul_comm]
theorem gravAcc_eq_with_units {uℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ} (huℳ : uℳ ∈ Pℳ)
    (γ : ℝ) {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N)
    (hcoll : ∀ j, j ≠ i → x j t ≠ x i t) :
    gravAcc EV hP𝒯 hPℳ mass (γ • mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gammaDim)
        P x t i = (γ • ∑ j ∈ Finset.univ.erase i, (rayRatio hPℳ huℳ (mass (P j)).1 *
          (rayRatio EV.posRay_𝒱 huℒ (EV.dimNorm (x j t -ᵥ x i t))) ^ (-3 : ℤ)) •
            (x j t -ᵥ x i t)) ⊗ₜ
        zpowQuantity hP𝒯.finrank_eq_one u𝒯 (hP𝒯.ne_zero_of_mem hu𝒯) (-2) := by
  rw [gravAcc_smul_gamma, gravAcc_def, gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ P x t i,
    TensorProduct.map_tmul, LinearMap.id_apply, contractGammaScalar_derivedMonomial EV.posRay_𝒱
      hP𝒯 hPℳ uℒ (EV.posRay_𝒱.ne_zero_of_mem huℒ) u𝒯 (hP𝒯.ne_zero_of_mem hu𝒯) uℳ
      (hPℳ.ne_zero_of_mem huℳ), smul_tmul']; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hcoll j (Finset.mem_erase.mp hj).1]
end GravitationalForce
/-! ### Open maximal collision-free trajectory intervals, Axiom TN 1, and uniqueness of `Γ` -/
/-- Reverses an upper endpoint `WithTop α` to a lower endpoint `WithBot α`. -/
abbrev swapTopToBot {α : Type*} : WithTop α → WithBot α | ⊤ => ⊥ | (x : α) => (x : WithBot α)
/-- Reverses a lower endpoint `WithBot α` to an upper endpoint `WithTop α`. -/
abbrev swapBotToTop {α : Type*} : WithBot α → WithTop α | ⊥ => ⊤ | (x : α) => (x : WithTop α)
section TrajectoryIntervals
variable {T mathsfT : Type*} [AddCommGroup T] [AddTorsor T mathsfT]
/-- Open interval `(a, b) ⊂ mathsfT` determined by the positive time cone `PT`. -/
def openTimeInterval (PT : Set T) (a : WithBot mathsfT) (b : WithTop mathsfT) : Set mathsfT :=
  {t | (match a with | ⊥ => True | (t_a : mathsfT) => t -ᵥ t_a ∈ PT) ∧
       (match b with | ⊤ => True | (t_b : mathsfT) => t_b -ᵥ t ∈ PT)}
theorem mem_openTimeInterval_iff (PT : Set T) (a : WithBot mathsfT) (b : WithTop mathsfT)
    (t : mathsfT) : t ∈ openTimeInterval PT a b ↔
      (match a with | ⊥ => True | (t_a : mathsfT) => t -ᵥ t_a ∈ PT) ∧
      (match b with | ⊤ => True | (t_b : mathsfT) => t_b -ᵥ t ∈ PT) := by
  unfold openTimeInterval; rfl
theorem openTimeInterval_neg_orient (PT : Set T) (a : WithBot mathsfT) (b : WithTop mathsfT) :
    openTimeInterval (-PT) (swapTopToBot b) (swapBotToTop a) = openTimeInterval PT a b := by
  ext t; cases a <;> cases b <;> simp [openTimeInterval, neg_vsub_eq_vsub_rev, and_comm]
variable {V A : Type*} [Module ℝ T] [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
variable (T) in
/-- Predicate characterizing nonempty open intervals of the affine time axis `mathsfT`
independently of orientation. -/
def IsOpenTimeInterval (I : Set mathsfT) : Prop := ∃ PT : Set T, IsOneDimPosRay PT ∧ I.Nonempty ∧
  ∃ (a : WithBot mathsfT) (b : WithTop mathsfT), I = openTimeInterval PT a b
theorem isOpenTimeInterval_def (I : Set mathsfT) :
    IsOpenTimeInterval T I ↔ ∃ PT : Set T, IsOneDimPosRay PT ∧ I.Nonempty ∧
      ∃ (a : WithBot mathsfT) (b : WithTop mathsfT), I = openTimeInterval PT a b := by
  unfold IsOpenTimeInterval; rfl
theorem isOpenTimeInterval_iff_of_orient {PT : Set T} (hPT : IsOneDimPosRay PT)
    (I : Set mathsfT) : IsOpenTimeInterval T I ↔ I.Nonempty ∧
      ∃ (a : WithBot mathsfT) (b : WithTop mathsfT), I = openTimeInterval PT a b := by
  refine ⟨fun ⟨_, h, hne, a, b, hI⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, a, b, hI⟩ ↦ ⟨PT, hPT, hne, a, b, hI⟩⟩
  rcases (isOneDimPosRay_iff_eq_or_eq_neg hPT _).mp h with rfl | rfl; · exact ⟨a, b, hI⟩
  · exact ⟨swapTopToBot b, swapBotToTop a,
      hI.trans (by simpa using (openTimeInterval_neg_orient (-PT) a b).symm)⟩
variable (mathsfT) in
theorem isOpenTimeInterval_univ {𝒯 : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] {P𝒯 : Set 𝒯}
    (ET : OneDimEuclideanSpace P𝒯 T) : IsOpenTimeInterval T (Set.univ : Set mathsfT) :=
  let ⟨PT, hPT⟩ := exists_timeOrientation ET
  ⟨PT, hPT, Set.univ_nonempty, ⊥, ⊤, by ext t; simp [openTimeInterval]⟩
variable (T V) in
/-- `C^n`-regularity of an affine trajectory `y : mathsfT → A` on `I ⊆ mathsfT`. -/
def IsContDiffTrajectoryOn (n : WithTop ℕ∞) (I : Set mathsfT) (y : mathsfT → A) : Prop :=
  ∀ (t₀ : mathsfT) (a₀ : A) (e : T), e ≠ 0 → ∀ (b : Basis (Fin 3) ℝ V),
    ContDiffOn ℝ n (fun s : ℝ ↦ b.equivFun (y (s • e +ᵥ t₀) -ᵥ a₀)) {s : ℝ | s • e +ᵥ t₀ ∈ I}
theorem isContDiffTrajectoryOn_iff (hdimT : finrank ℝ T = 1) (t₀ : mathsfT) (a₀ : A)
    {e : T} (he : e ≠ 0) (b : Basis (Fin 3) ℝ V) (n : WithTop ℕ∞) (I : Set mathsfT)
    (y : mathsfT → A) : IsContDiffTrajectoryOn T V n I y ↔ ContDiffOn ℝ n
      (fun s : ℝ ↦ b.equivFun (y (s • e +ᵥ t₀) -ᵥ a₀)) {s : ℝ | s • e +ᵥ t₀ ∈ I} := by
  refine ⟨fun h ↦ h t₀ a₀ e he b, fun hchart t₁ a₁ e₁ _ b₁ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdimT he e₁
  obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one hdimT he (t₁ -ᵥ t₀)
  let L := (b.equivFun.symm.trans b₁.equivFun).toLinearMap.toContinuousLinearMap
  have hvadd (s : ℝ) : (c * s + d) • e +ᵥ t₀ = s • (c • e) +ᵥ t₁ := by
    rw [add_smul, mul_comm, ← smul_smul, add_vadd, hd, vsub_vadd]
  refine ((L.contDiff.comp_contDiffOn (hchart.comp
    (((contDiff_const (c := c)).mul contDiff_id).add (contDiff_const (c := d))).contDiffOn
      fun s hs ↦ by change (c * s + d) • e +ᵥ t₀ ∈ I; rwa [hvadd s])).add
        (contDiffOn_const (c := b₁.equivFun (a₀ -ᵥ a₁)))).congr fun s _ ↦ ?_
  ext k; symm; change (b.equivFun.symm.trans b₁.equivFun)
    (b.equivFun (y ((c * s + d) • e +ᵥ t₀) -ᵥ a₀)) k + b₁.equivFun (a₀ -ᵥ a₁) k =
    b₁.equivFun (y (s • (c • e) +ᵥ t₁) -ᵥ a₁) k
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← Pi.add_apply,
    ← LinearEquiv.map_add, hvadd s, vsub_add_vsub_cancel]
variable (T V)
/-- Pairwise collision limit at a finite time endpoint `t_e`. -/
def EndpointCollisionAt {N : ℕ} (I : Set mathsfT) (x : Fin N → mathsfT → A)
    (t_e : mathsfT) : Prop := ∃ i j : Fin N, i ≠ j ∧ ∃ p : A,
  Tendsto (x i) (affNhdsW T mathsfT t_e I) (affNhds V A p) ∧
    Tendsto (x j) (affNhdsW T mathsfT t_e I) (affNhds V A p)
theorem endpointCollisionAt_def {N : ℕ} (I : Set mathsfT) (x : Fin N → mathsfT → A)
    (t_e : mathsfT) : EndpointCollisionAt T V I x t_e ↔ ∃ i j : Fin N, i ≠ j ∧ ∃ p : A,
      Tendsto (x i) (affNhdsW T mathsfT t_e I) (affNhds V A p) ∧
        Tendsto (x j) (affNhdsW T mathsfT t_e I) (affNhds V A p) := by
  unfold EndpointCollisionAt; rfl
/-- Maximality of a collision-free time interval `I`: every finite endpoint exhibits a pairwise
collision limit. -/
def IsMaximalCollisionFree {N : ℕ} (I : Set mathsfT) (x : Fin N → mathsfT → A) : Prop :=
  ∀ (PT : Set T), IsOneDimPosRay PT → ∀ (a : WithBot mathsfT) (b : WithTop mathsfT),
    I = openTimeInterval PT a b →
      (match a with | ⊥ => True | (t_a : mathsfT) => EndpointCollisionAt T V I x t_a) ∧
      (match b with | ⊤ => True | (t_b : mathsfT) => EndpointCollisionAt T V I x t_b)
theorem isMaximalCollisionFree_def {N : ℕ} (I : Set mathsfT) (x : Fin N → mathsfT → A) :
    IsMaximalCollisionFree T V I x ↔ ∀ (PT : Set T), IsOneDimPosRay PT →
      ∀ (a : WithBot mathsfT) (b : WithTop mathsfT), I = openTimeInterval PT a b →
        (match a with | ⊥ => True | (t_a : mathsfT) => EndpointCollisionAt T V I x t_a) ∧
        (match b with | ⊤ => True | (t_b : mathsfT) => EndpointCollisionAt T V I x t_b) := by
  unfold IsMaximalCollisionFree; rfl
theorem isMaximalCollisionFree_univ {N : ℕ} (x : Fin N → mathsfT → A) :
    IsMaximalCollisionFree T V (Set.univ : Set mathsfT) x := fun _ hPT a b hI ↦ by
  cases a with
  | bot => cases b with
    | top => exact ⟨trivial, trivial⟩
    | coe t_b => exact absurd (vsub_self t_b ▸ (hI ▸ Set.mem_univ t_b).2) hPT.zero_not_mem
  | coe t_a => exact absurd (vsub_self t_a ▸ (hI ▸ Set.mem_univ t_a).1) hPT.zero_not_mem
end TrajectoryIntervals
/-- Trajectory experiment `(N, P, I, x)` for `N` gravitating particles over time interval `I`. -/
structure GravitationalExperiment (Particles mathsfT A : Type*) where
  /-- Number of particles in the system. -/
  numParticles : ℕ
  /-- Particle assignment `Fin numParticles → Particles`. -/
  particles : Fin numParticles → Particles
  /-- Time interval of the trajectory. -/
  timeDomain : Set mathsfT
  /-- Trajectory map `i ↦ t ↦ x_i(t) ∈ A`. -/
  trajectory : Fin numParticles → mathsfT → A
section AxiomAndUniqueness
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
/-- Planar unit rotation vector `cos θ • b₀ + sin θ • b₁` in `V`. -/
noncomputable def rotVec (b : Basis (Fin 3) ℝ V) (θ : ℝ) : V :=
  Real.cos θ • b 0 + Real.sin θ • b 1
theorem rotVec_def (b : Basis (Fin 3) ℝ V) (θ : ℝ) :
    rotVec b θ = Real.cos θ • b 0 + Real.sin θ • b 1 := by
  unfold rotVec; rfl
@[simp] theorem rotVec_zero (b : Basis (Fin 3) ℝ V) : rotVec b 0 = b 0 := by
  rw [rotVec_def, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
theorem dimNorm_rotVec (EV : ThreeDimEuclideanSpace Pℒ V) (b : Basis (Fin 3) ℝ V)
    {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) (horth : ∀ i j, i ≠ j → EV.inner (b i) (b j) = 0)
    (hnorm : ∀ i, EV.dimNorm (b i) = uℒ) (θ : ℝ) : EV.dimNorm (rotVec b θ) = uℒ := by
  have hvv : EV.inner (rotVec b θ) (rotVec b θ) = uℒ ⊗ₜ[ℝ] uℒ := by
    simp only [rotVec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      horth 0 1 (by decide), horth 1 0 (by decide), ← EV.dimNorm_tmul_self, hnorm, smul_zero,
      add_zero, zero_add, smul_smul, ← add_smul]
    rw [show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by
      simpa [sq] using Real.cos_sq_add_sin_sq θ, one_smul]
  have hv_ne : rotVec b θ ≠ 0 := fun hv0 ↦ (isOneDimPosRay_tensorPos EV.posRay_𝒱
    EV.posRay_𝒱).ne_zero_of_mem (tmul_mem_tensorPos huℒ huℒ) (by simpa [hv0] using hvv.symm)
  exact (EV.dimNorm_of_ne_zero hv_ne).trans
    (sqrtQuantity_eq_of_tmul_self EV.posRay_𝒱 (EV.inner_self_mem _ hv_ne) huℒ hvv.symm)
theorem hasDerivAt_plane (w₀ w₁ : V) (p q ω τ : ℝ) (φ : V →ₗ[ℝ] ℝ) :
    HasDerivAt (fun s ↦ φ ((p * Real.cos (ω * s)) • w₀ + (q * Real.sin (ω * s)) • w₁))
      (φ (((-p * ω) * Real.sin (ω * τ)) • w₀ + ((q * ω) * Real.cos (ω * τ)) • w₁)) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
  convert (((Real.hasDerivAt_cos (ω * τ)).comp τ hlin).const_mul (p * φ w₀)).add
    (((Real.hasDerivAt_sin (ω * τ)).comp τ hlin).const_mul (q * φ w₁)) using 1
  · ext s; simp only [Pi.add_apply, Function.comp_apply, map_add, map_smul, smul_eq_mul]; ring
  · simp only [map_add, map_smul, smul_eq_mul]; ring
theorem acc_rotVec (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T}
    (hPT : IsOneDimPosRay PT) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (b : Basis (Fin 3) ℝ V) (o : A)
    (t₀ : mathsfT) (c ω : ℝ) (t : mathsfT) :
    accelerationOf ET (fun t' ↦ (c • rotVec b (ω * tCoord ET hPT hu𝒯 t₀ t')) +ᵥ o) t =
      ((-(c * ω ^ 2)) • rotVec b (ω * tCoord ET hPT hu𝒯 t₀ t)) ⊗ₜ
        zpowQuantity ET.posRay_𝒱.finrank_eq_one u𝒯 (ET.posRay_𝒱.ne_zero_of_mem hu𝒯) (-2) := by
  rw [← acceleration_eq_accelerationOf ET hPT, acceleration_def]
  let hT := ET.posRay_𝒱; let eqv :=
    velUnitEquiv V hT hu𝒯
  let v₁ (τ : ℝ) : V := ((-c * ω) * Real.sin (ω * τ)) • b 0 + ((c * ω) * Real.cos (ω * τ)) • b 1
  have hv₁ : velocity ET hPT (fun t' ↦ (c • rotVec b (ω * tCoord ET hPT hu𝒯 t₀ t')) +ᵥ o) =
      fun t' ↦ eqv (v₁ (tCoord ET hPT hu𝒯 t₀ t')) +ᵥ (0 : V ⊗[ℝ] _) := funext fun t' ↦ by
    simp only [vadd_eq_add, add_zero, rotVec, smul_add, smul_smul]
    exact vel_vadd_coord ET hPT hu𝒯 t₀ o _ v₁ (fun τ ↦ hasDerivAt_plane (b 0) (b 1) c c ω τ) t'
  rw [hv₁, vel_vadd_coord (P_sp := V ⊗[ℝ] Module.Dual ℝ 𝒯) ET hPT hu𝒯 t₀ 0 (fun τ ↦ eqv (v₁ τ))
    (fun τ ↦ eqv ((-(c * ω ^ 2)) • rotVec b (ω * τ))) (fun τ φ ↦ by
      convert hasDerivAt_plane (b 1) (b 0) (c * ω) (-c * ω) ω τ (φ.comp eqv.toLinearMap) using 1
      · ext r; simp only [v₁, LinearMap.comp_apply, LinearEquiv.coe_coe, add_comm]
      · simp only [rotVec, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_smul,
          smul_eq_mul]; ring) t, velUnitEquiv_apply,
    show eqv _ = _ from velUnitEquiv_apply _ _ _ _, dualSquareToIntPowNegTwo_tmul_dualInv]
section FixedMetrics
variable (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
  (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
/-- Predicate characterizing valid gravitational solutions for gravitational constant `Γ` according
to Axiom `TN` 1. -/
def SatisfiesGravAxiom (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) : Prop :=
  1 < exp.numParticles ∧ IsOpenTimeInterval T exp.timeDomain ∧
    (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) exp.timeDomain (exp.trajectory i)) ∧
    (∀ t ∈ exp.timeDomain, ∀ i j, i ≠ j → exp.trajectory i t ≠ exp.trajectory j t) ∧
    (∀ t ∈ exp.timeDomain, ∀ i, accelerationOf ET (exp.trajectory i) t =
      gravAcc EV ET.posRay_𝒱 hPℳ mass Γ exp.particles exp.trajectory t i) ∧
    IsMaximalCollisionFree T V exp.timeDomain exp.trajectory
theorem satisfiesGravAxiom_def (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ exp ↔ 1 < exp.numParticles ∧
      IsOpenTimeInterval T exp.timeDomain ∧
      (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) exp.timeDomain (exp.trajectory i)) ∧
      (∀ t ∈ exp.timeDomain, ∀ i j, i ≠ j → exp.trajectory i t ≠ exp.trajectory j t) ∧
      (∀ t ∈ exp.timeDomain, ∀ i, accelerationOf ET (exp.trajectory i) t =
        gravAcc EV ET.posRay_𝒱 hPℳ mass Γ exp.particles exp.trajectory t i) ∧
      IsMaximalCollisionFree T V exp.timeDomain exp.trajectory := by
  unfold SatisfiesGravAxiom; rfl
/-- Smooth circular two-body orbit solving the gravitational equations for `Γ`. -/
noncomputable def circularTwoBodyOrbit (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (p₀ p₁ : Particles) : GravitationalExperiment Particles mathsfT A :=
  have : FiniteDimensional ℝ V := EV.finiteDimensional_of_pos (by decide)
  let huℒ := EV.posRay_𝒱.nonempty.some_mem; let hu𝒯 := ET.posRay_𝒱.nonempty.some_mem
  let huℳ := hPℳ.nonempty.some_mem; let μ₀ := rayRatio hPℳ huℳ (mass p₀).1
  let μ₁ := rayRatio hPℳ huℳ (mass p₁).1
  let s := tCoord ET (Classical.choose_spec (exists_timeOrientation ET)) hu𝒯
    (Classical.arbitrary mathsfT)
  let ω := Real.sqrt (mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ * (μ₀ + μ₁))
  ⟨2, ![p₀, p₁], Set.univ, fun i t ↦ ((![μ₁ / (μ₀ + μ₁), -(μ₀ / (μ₀ + μ₁))] i) •
    rotVec (Classical.choose (EV.exists_orthogonal_basis_of_equal_norm huℒ)) (ω * s t)) +ᵥ
      Classical.arbitrary A⟩
@[simp] theorem circularTwoBodyOrbit_numParticles (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (p₀ p₁ : Particles) :
    (circularTwoBodyOrbit (A := A) (mathsfT := mathsfT) EV ET hPℳ mass Γ p₀ p₁).numParticles =
      2 := by unfold circularTwoBodyOrbit; rfl
theorem circularTwoBodyOrbit_particles (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (p₀ p₁ : Particles) (i : Fin 2) :
    (circularTwoBodyOrbit (A := A) (mathsfT := mathsfT) EV ET hPℳ mass Γ p₀ p₁).particles
      (i.cast (circularTwoBodyOrbit_numParticles (A := A) (mathsfT := mathsfT)
        EV ET hPℳ mass Γ p₀ p₁).symm) = ![p₀, p₁] i := by
  unfold circularTwoBodyOrbit; rfl
@[simp] theorem circularTwoBodyOrbit_timeDomain (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (p₀ p₁ : Particles) :
    (circularTwoBodyOrbit (A := A) (mathsfT := mathsfT) EV ET hPℳ mass Γ p₀ p₁).timeDomain =
      Set.univ := by unfold circularTwoBodyOrbit; rfl
/-- The circular two-body orbit satisfies all clauses of `SatisfiesGravAxiom` for `Γ`. -/
theorem satisfiesGravAxiom_circularTwoBodyOrbit (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) (p₀ p₁ : Particles) :
    SatisfiesGravAxiom (A := A) (mathsfT := mathsfT) EV ET hPℳ mass Γ
      (circularTwoBodyOrbit EV ET hPℳ mass Γ p₀ p₁) := by
  have : FiniteDimensional ℝ V := EV.finiteDimensional_of_pos (by decide)
  unfold SatisfiesGravAxiom circularTwoBodyOrbit; dsimp only
  let hL := EV.posRay_𝒱; let hT := ET.posRay_𝒱; have huℳ := hPℳ.nonempty.some_mem
  have huℒ := hL.nonempty.some_mem; have hu𝒯 := hT.nonempty.some_mem
  have hPT := Classical.choose_spec (exists_timeOrientation ET)
  set b := Classical.choose (EV.exists_orthogonal_basis_of_equal_norm huℒ)
  obtain ⟨horth, hnorm⟩ := Classical.choose_spec (EV.exists_orthogonal_basis_of_equal_norm huℒ)
  have hnorm_u := dimNorm_rotVec EV b huℒ horth hnorm
  set o : A := Classical.arbitrary A; set t₀ : mathsfT := Classical.arbitrary mathsfT
  set γ := mechRayRatio hL hT hPℳ huℒ hu𝒯 huℳ Γ; have hγ : 0 < γ := rayRatio_pos _ hΓ _
  have hΓ_eq := (rayRatio_smul_right (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hL hT hPℳ)
    gammaDim) (mechUnitMonomial_mem hL hT hPℳ huℒ hu𝒯 huℳ gammaDim) Γ).symm
  set μ₀ := rayRatio hPℳ huℳ (mass p₀).1; set μ₁ := rayRatio hPℳ huℳ (mass p₁).1
  have hμ : 0 < μ₀ + μ₁ := add_pos (rayRatio_pos hPℳ (mass p₀).2 huℳ)
    (rayRatio_pos hPℳ (mass p₁).2 huℳ)
  set coeff : Fin 2 → ℝ := ![μ₁ / (μ₀ + μ₁), -(μ₀ / (μ₀ + μ₁))]; set s := tCoord ET hPT hu𝒯 t₀
  set ω := Real.sqrt (γ * (μ₀ + μ₁)); have hω_sq := Real.sq_sqrt (mul_pos hγ hμ).le
  set x : Fin 2 → mathsfT → A := fun i t ↦ (coeff i • rotVec b (ω * s t)) +ᵥ o
  have hdiff10 (t) : x 1 t -ᵥ x 0 t = -rotVec b (ω * s t) := by
    dsimp [x, coeff]; rw [vadd_vsub_vadd_cancel_right, ← sub_smul,
      show -(μ₀ / (μ₀ + μ₁)) - μ₁ / (μ₀ + μ₁) = -1 by have := hμ.ne'; field_simp; ring,
      neg_one_smul]
  have h10_ne (t) : x 1 t ≠ x 0 t := fun h ↦ hL.ne_zero_of_mem huℒ
    (by rw [← hnorm_u (ω * s t), ← EV.dimNorm_neg, ← hdiff10 t, h, vsub_self, EV.dimNorm_zero])
  have hcoll (t) (i j : Fin 2) (hij : i ≠ j) : x i t ≠ x j t := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    exacts [absurd rfl hij, (h10_ne t).symm, h10_ne t, absurd rfl hij]
  refine ⟨by decide, isOpenTimeInterval_univ mathsfT ET, fun i ↦ ?_, fun t _ ↦ hcoll t,
    fun t _ i ↦ ?_, isMaximalCollisionFree_univ T V x⟩
  · rw [isContDiffTrajectoryOn_iff ET.finrank_V t₀ o
      (hPT.ne_zero_of_mem (unitTimeVec_mem ET hPT hu𝒯)) b]
    have hcω : ContDiff ℝ (2 : WithTop ℕ∞) (fun τ : ℝ ↦ ω * τ) := contDiff_const.mul contDiff_id
    refine (ContDiff.contDiffOn (contDiff_pi.mpr fun k ↦ ((contDiff_const (c :=
      coeff i * b.equivFun (b 0) k)).mul (Real.contDiff_cos.comp hcω)).add ((contDiff_const (c :=
        coeff i * b.equivFun (b 1) k)).mul (Real.contDiff_sin.comp hcω)))).congr fun τ _ ↦ ?_
    ext k; have hsτ : s (τ • unitTimeVec ET hPT hu𝒯 +ᵥ t₀) = τ :=
      tCoord_smul_vadd ET hPT hu𝒯 t₀ τ
    simp only [rotVec, vadd_vsub, hsτ, map_smul, map_add, Pi.smul_apply, Pi.add_apply,
      Function.comp_apply, smul_eq_mul]; ring
  · change accelerationOf ET (x i) t = gravAcc EV hT hPℳ mass Γ ![p₀, p₁] x t i
    rw [acc_rotVec ET hPT hu𝒯 b o t₀ (coeff i) ω t, hΓ_eq, gravAcc_eq_with_units EV hT hPℳ mass
      huℒ hu𝒯 huℳ γ ![p₀, p₁] x t i (fun j hj ↦ hcoll t j i hj),
      show Finset.univ.erase i = {1 - i} by revert i; decide, Finset.sum_singleton]; congr 1
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [show (1 - 0 : Fin 2) = 1 from rfl, hdiff10 t, EV.dimNorm_neg, hnorm_u, rayRatio_self]
      simp only [coeff, Matrix.cons_val_one, Matrix.cons_val_zero, one_zpow, mul_one, smul_neg,
        neg_smul, smul_smul, show ω ^ 2 = _ from hω_sq]; congr 2
      change μ₁ / (μ₀ + μ₁) * (γ * (μ₀ + μ₁)) = γ * μ₁; have := hμ.ne'; field_simp
    · rw [show (1 - 1 : Fin 2) = 0 from rfl, show x 0 t -ᵥ x 1 t = rotVec b (ω * s t) by
        rw [← neg_vsub_eq_vsub_rev, hdiff10 t, neg_neg], hnorm_u, rayRatio_self]
      simp only [coeff, Matrix.cons_val_one, Matrix.cons_val_zero, one_zpow, mul_one, neg_mul,
        neg_neg, smul_smul, show ω ^ 2 = _ from hω_sq]; congr 1
      change μ₀ / (μ₀ + μ₁) * (γ * (μ₀ + μ₁)) = γ * μ₀; have := hμ.ne'; field_simp
/-- Any two-body gravitational experiment uniquely determines `Γ`. -/
theorem eq_of_satisfiesGravAxiom_numParticles_two
    {Γ₁ Γ₂ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    {exp : GravitationalExperiment Particles mathsfT A} (hN : exp.numParticles = 2)
    (h₁ : SatisfiesGravAxiom EV ET hPℳ mass Γ₁ exp)
    (h₂ : SatisfiesGravAxiom EV ET hPℳ mass Γ₂ exp) : Γ₁ = Γ₂ := by
  revert hN h₁ h₂; rcases exp with ⟨N, P, I, x⟩; dsimp only; rintro rfl h₁ h₂
  obtain ⟨_, ⟨_, _, ⟨t₀, ht₀⟩, _⟩, _, hcoll, heom₁, _⟩ := h₁; obtain ⟨_, _, _, _, heom₂, _⟩ := h₂
  have heq := (heom₁ t₀ ht₀ 0).symm.trans (heom₂ t₀ ht₀ 0)
  have h10 : x 1 t₀ ≠ x 0 t₀ := hcoll t₀ ht₀ 1 0 one_ne_zero; have hv_ne := vsub_ne_zero.mpr h10
  let hL := EV.posRay_𝒱; let hT := ET.posRay_𝒱; obtain ⟨uℳ, huℳ⟩ := hPℳ.nonempty
  obtain ⟨uℒ, huℒ⟩ := hL.nonempty; obtain ⟨u𝒯, hu𝒯⟩ := hT.nonempty
  have hP := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hL hT hPℳ) gammaDim
  have hu := mechUnitMonomial_mem hL hT hPℳ huℒ hu𝒯 huℳ gammaDim
  have hΓ₁ := (rayRatio_smul_right hP hu Γ₁).symm; have hΓ₂ := (rayRatio_smul_right hP hu Γ₂).symm
  have hcoll_all (j : Fin 2) (hj : j ≠ 0) : x j t₀ ≠ x 0 t₀ := by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl; exacts [absurd rfl hj, h10]
  rw [hΓ₁, hΓ₂, gravAcc_eq_with_units EV hT hPℳ mass huℒ hu𝒯 huℳ _ P x t₀ 0 hcoll_all,
    gravAcc_eq_with_units EV hT hPℳ mass huℒ hu𝒯 huℳ _ P x t₀ 0 hcoll_all,
    show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton] at heq
  let w := (rayRatio hPℳ huℳ (mass (P 1)).1 * (rayRatio hL huℒ (EV.dimNorm (x 1 t₀ -ᵥ x 0 t₀))) ^
      (-3 : ℤ)) • (x 1 t₀ -ᵥ x 0 t₀)
  have hw_ne : w ≠ 0 := smul_ne_zero (mul_ne_zero (rayRatio_pos hPℳ (mass (P 1)).2 huℳ).ne'
    (zpow_ne_zero (-3) (rayRatio_pos hL (EV.dimNorm_mem_pos hv_ne) huℒ).ne')) hv_ne
  let eqv := rTensorUnitEquiv V (finrank_intTensorPow hT.finrank_eq_one (-2))
    (zpowQuantity_ne_zero hT.finrank_eq_one (hT.ne_zero_of_mem hu𝒯) (-2))
  have hc_eq : mechRayRatio hL hT hPℳ huℒ hu𝒯 huℳ Γ₁ = mechRayRatio hL hT hPℳ huℒ hu𝒯 huℳ Γ₂ :=
    smul_left_injective ℝ hw_ne (eqv.injective
      (by simp only [eqv, rTensorUnitEquiv_apply]; exact heq))
  exact hΓ₁.trans (by rw [show rayRatio _ _ Γ₁ = rayRatio _ _ Γ₂ from hc_eq]; exact hΓ₂.symm)
end FixedMetrics
variable (Pℒ P𝒯 Pℳ V A T mathsfT Particles) in
/-- Model of the Newtonian theory `TN` of gravitating point particles satisfying Axiom `TN` 1. -/
structure NewtonianGravityModel where
  /-- Positive ray structure on the mass range `ℳ`. -/
  posRay_ℳ : IsOneDimPosRay Pℳ
  /-- Three-dimensional Euclidean position vector space over `ℒ`. -/
  spaceMetric : ThreeDimEuclideanSpace Pℒ V
  /-- One-dimensional Euclidean time vector space over `𝒯`. -/
  timeMetric : OneDimEuclideanSpace P𝒯 T
  /-- Bijective positive mass assignment on particles. -/
  mass : Particles → {m : ℳ // m ∈ Pℳ}
  /-- Every positive mass value is realized by a unique particle representative. -/
  mass_bijective : Function.Bijective mass
  /-- Set of gravitationally valid particle experiments. -/
  experiments : Set (GravitationalExperiment Particles mathsfT A)
  /-- Axiom `TN` 1 characterizing `experiments` via some positive gravitational constant `Γ`. -/
  axTN : ∃ Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim, ∀ exp,
    exp ∈ experiments ↔ SatisfiesGravAxiom spaceMetric timeMetric posRay_ℳ mass Γ exp
/-- **Unconditional uniqueness of the gravitational constant `Γ`**: in every
`NewtonianGravityModel`, at most one positive derived quantity `Γ` satisfies Axiom `AxTN`. -/
theorem unique_gravitationalConstant (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    {Γ₁ Γ₂ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ₁ : Γ₁ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax₁ : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₁ exp)
    (hax₂ : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₂ exp) : Γ₁ = Γ₂ := by
  obtain ⟨m₀, hm₀⟩ := M.posRay_ℳ.nonempty; obtain ⟨p₀, _⟩ := M.mass_bijective.2 ⟨m₀, hm₀⟩
  have hsat₁ := satisfiesGravAxiom_circularTwoBodyOrbit (A := A) (mathsfT := mathsfT)
    M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₁ hΓ₁ p₀ p₀
  exact eq_of_satisfiesGravAxiom_numParticles_two M.spaceMetric M.timeMetric M.posRay_ℳ M.mass
    (circularTwoBodyOrbit_numParticles _ _ _ _ _ _ _) hsat₁ ((hax₂ _).mp ((hax₁ _).mpr hsat₁))
end AxiomAndUniqueness
/-- Concrete instantiation of `NewtonianGravityModel` on `(Fin 3 → ℝ)` and `(Fin 1 → ℝ)`. -/
noncomputable def canonicalNewtonianGravityModel : NewtonianGravityModel (posRay ℝ) (posRay ℝ)
    (posRay ℝ) (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ) {m : ℝ // m ∈ posRay ℝ} :=
  let hP := isOneDimPosRay_posRay ℝ; let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
  let EV := DimEuclideanSpace.ofFin 3 hP hu; let ET := DimEuclideanSpace.ofFin 1 hP hu
  ⟨hP, EV, ET, id, Function.bijective_id, {exp | SatisfiesGravAxiom EV ET hP id
    (mechUnitMonomial hP hP hP hu hu hu gammaDim) exp}, mechUnitMonomial hP hP hP hu hu hu
      gammaDim, mechUnitMonomial_mem hP hP hP hu hu hu gammaDim, fun _ ↦ Iff.rfl⟩

theorem canonicalNewtonianGravityModel_posRay_ℳ :
    canonicalNewtonianGravityModel.posRay_ℳ = isOneDimPosRay_posRay ℝ := by
  unfold canonicalNewtonianGravityModel; rfl

@[simp] theorem canonicalNewtonianGravityModel_spaceMetric :
    canonicalNewtonianGravityModel.spaceMetric =
      DimEuclideanSpace.ofFin 3 (isOneDimPosRay_posRay ℝ) (mem_posRay_iff.mpr one_pos) := by
  unfold canonicalNewtonianGravityModel; rfl

@[simp] theorem canonicalNewtonianGravityModel_timeMetric :
    canonicalNewtonianGravityModel.timeMetric =
      DimEuclideanSpace.ofFin 1 (isOneDimPosRay_posRay ℝ) (mem_posRay_iff.mpr one_pos) := by
  unfold canonicalNewtonianGravityModel; rfl

@[simp] theorem canonicalNewtonianGravityModel_mass :
    canonicalNewtonianGravityModel.mass = id := by
  unfold canonicalNewtonianGravityModel; rfl

@[simp] theorem canonicalNewtonianGravityModel_mem_experiments
    (exp : GravitationalExperiment {m : ℝ // m ∈ posRay ℝ} (Fin 1 → ℝ) (Fin 3 → ℝ)) :
    exp ∈ canonicalNewtonianGravityModel.experiments ↔
      SatisfiesGravAxiom canonicalNewtonianGravityModel.spaceMetric
        canonicalNewtonianGravityModel.timeMetric canonicalNewtonianGravityModel.posRay_ℳ
        canonicalNewtonianGravityModel.mass
        (mechUnitMonomial (isOneDimPosRay_posRay ℝ) (isOneDimPosRay_posRay ℝ)
          (isOneDimPosRay_posRay ℝ) (mem_posRay_iff.mpr one_pos) (mem_posRay_iff.mpr one_pos)
          (mem_posRay_iff.mpr one_pos) gammaDim) exp := by
  unfold canonicalNewtonianGravityModel; rfl
/-- Any gravitational constant witnessing Axiom `TN` 1 in `canonicalNewtonianGravityModel` equals
the canonical unit monomial `mechUnitMonomial ... gammaDim`. -/
theorem canonicalNewtonianGravityModel_eq_gamma
    {Γ : derivedRange (mechRanges ℝ ℝ ℝ) gammaDim}
    (hax : ∀ exp, exp ∈ canonicalNewtonianGravityModel.experiments ↔
      SatisfiesGravAxiom canonicalNewtonianGravityModel.spaceMetric
        canonicalNewtonianGravityModel.timeMetric canonicalNewtonianGravityModel.posRay_ℳ
        canonicalNewtonianGravityModel.mass Γ exp) :
    Γ = mechUnitMonomial (isOneDimPosRay_posRay ℝ) (isOneDimPosRay_posRay ℝ)
      (isOneDimPosRay_posRay ℝ) (mem_posRay_iff.mpr one_pos) (mem_posRay_iff.mpr one_pos)
      (mem_posRay_iff.mpr one_pos) gammaDim := by
  let hP := isOneDimPosRay_posRay ℝ; let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
  exact (unique_gravitationalConstant canonicalNewtonianGravityModel
    (mechUnitMonomial_mem hP hP hP hu hu hu gammaDim) (fun _ ↦ Iff.rfl) hax).symm
/-- Non-vacuity of `canonicalNewtonianGravityModel`: its experiment set is nonempty via
`circularTwoBodyOrbit`. -/
theorem canonicalNewtonianGravityModel_experiments_nonempty :
    canonicalNewtonianGravityModel.experiments.Nonempty := by
  let hP := isOneDimPosRay_posRay ℝ; let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
  let Γ₀ := mechUnitMonomial hP hP hP hu hu hu gammaDim
  let p₀ : {m : ℝ // m ∈ posRay ℝ} := ⟨1, hu⟩
  exact ⟨circularTwoBodyOrbit canonicalNewtonianGravityModel.spaceMetric
    canonicalNewtonianGravityModel.timeMetric canonicalNewtonianGravityModel.posRay_ℳ
    canonicalNewtonianGravityModel.mass Γ₀ p₀ p₀,
    satisfiesGravAxiom_circularTwoBodyOrbit canonicalNewtonianGravityModel.spaceMetric
      canonicalNewtonianGravityModel.timeMetric canonicalNewtonianGravityModel.posRay_ℳ
      canonicalNewtonianGravityModel.mass Γ₀ (mechUnitMonomial_mem hP hP hP hu hu hu gammaDim)
      p₀ p₀⟩
/-- Unconditional non-vacuous two-body witness on `canonicalNewtonianGravityModel` with two
distinct particles `p₀ ≠ p₁`, exhibiting circular-orbit membership, velocity sign flip and
acceleration invariance under time-orientation reversal, and uniqueness of `Γ₀`. -/
theorem canonicalNewtonianGravityModel_twoBody_witness :
    let M := canonicalNewtonianGravityModel
    let hP := isOneDimPosRay_posRay ℝ
    let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let Γ₀ := mechUnitMonomial hP hP hP hu hu hu gammaDim
    let p₀ : {m : ℝ // m ∈ posRay ℝ} := ⟨1, hu⟩
    let p₁ : {m : ℝ // m ∈ posRay ℝ} := ⟨2, mem_posRay_iff.mpr (by norm_num)⟩
    let exp : GravitationalExperiment {m : ℝ // m ∈ posRay ℝ} (Fin 1 → ℝ) (Fin 3 → ℝ) :=
      circularTwoBodyOrbit M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₀ p₀ p₁
    let hNe : NeZero exp.numParticles := ⟨by rw [circularTwoBodyOrbit_numParticles]; decide⟩
    let hPT : IsOneDimPosRay finOnePosRay := isOneDimPosRay_finOnePosRay
    p₀ ≠ p₁ ∧
      exp ∈ M.experiments ∧
      exp.numParticles = 2 ∧
      exp.particles 0 ≠ exp.particles 1 ∧
      velocity M.timeMetric hPT.neg (exp.trajectory 0) 0 =
        -velocity M.timeMetric hPT (exp.trajectory 0) 0 ∧
      acceleration M.timeMetric hPT.neg (exp.trajectory 0) 0 =
        acceleration M.timeMetric hPT (exp.trajectory 0) 0 ∧
      (∀ Γ : derivedRange (mechRanges ℝ ℝ ℝ) gammaDim,
        (∀ e, e ∈ M.experiments ↔
          SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ e) → Γ = Γ₀) := by
  intro M hP hu Γ₀ p₀ p₁ exp hNe hPT
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have h12 : (1 : ℝ) = 2 := congrArg Subtype.val h
    norm_num at h12
  have hpart : exp.particles 0 ≠ exp.particles 1 := by
    change p₀ ≠ p₁
    exact hp01
  refine ⟨hp01, ?_, ?_, hpart, ?_, ?_, fun _ hax ↦ canonicalNewtonianGravityModel_eq_gamma hax⟩
  · exact (canonicalNewtonianGravityModel_mem_experiments exp).mpr
      (satisfiesGravAxiom_circularTwoBodyOrbit M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₀
        (mechUnitMonomial_mem hP hP hP hu hu hu gammaDim) p₀ p₁)
  · exact circularTwoBodyOrbit_numParticles M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₀ p₀ p₁
  · exact velocity_neg_orient M.timeMetric hPT (exp.trajectory 0) 0
  · exact acceleration_neg_orient M.timeMetric hPT (exp.trajectory 0) 0
end Papers.arxiv_2404_19305
