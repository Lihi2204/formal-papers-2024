module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Ludwig, "Quotient Modules of Finite
   Length and Their Relation to Fredholm Elements in Semiprime Rings", arXiv:2404.09224 (v2),
   https://arxiv.org/abs/2404.09224v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Excision
public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Ideal.Maximal
public import Papers.arxiv_2404_09224.Defs
public import Papers.arxiv_2404_09224.IdealOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.Hereditary
import PaperLib.Analysis.CStarAlgebra.Irreducible
import PaperLib.Analysis.LocallyConvex.ConeSeparation
import PaperLib.Analysis.Matrix.LinearPerturbation
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.Topology.Algebra.Ring.Ideal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Semiprimeness of $C^*$-Algebras and Pure-State Characterization of Closed Left Ideals

Formalizes the foundational $C^*$-algebra ideal-theoretic results supporting Section 5 of Niklas
Ludwig, *"Quotient Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime
Rings"*, `arXiv:2404.09224v2`:

1. Every unital $C^*$-algebra is a semiprime ring.
2. Every maximal left ideal (and every intersection of maximal left ideals) in a unital Banach
   algebra is norm-closed.
3. For a pure state $\varphi$ on a unital $C^*$-algebra $A$, the GNS cyclic orbit
   $a \mapsto \pi_\varphi(a)\xi_\varphi$ is algebraically surjective onto $\mathcal{H}_\varphi$,
   and the left kernel $L_\varphi = \{x \in A : \varphi(x^* x) = 0\}$ is a maximal left ideal.
4. Murphy (2014), Theorems 5.3.2 and 5.3.3: every closed left ideal $L \subseteq A$ is an
   intersection of pure-state left kernels, and a left ideal of $A$ is closed if and only if it is
   semi-maximal (an intersection of maximal left ideals; Remark L434).

## Main declarations

- `Papers.arxiv_2404_09224.isSemiprimeRing_of_cstarAlgebra`
- `Papers.arxiv_2404_09224.isClosed_of_isMaximal`
- `Papers.arxiv_2404_09224.isClosed_of_eq_iInf_isMaximal`
- `Papers.arxiv_2404_09224.surjective_gnsStarAlgHom_gnsVector`
- `Papers.arxiv_2404_09224.leftKernelIdeal`
- `Papers.arxiv_2404_09224.isMaximal_leftKernel`
- `Papers.arxiv_2404_09224.exists_pureState_leftKernelIdeal_ge_not_mem`
- `Papers.arxiv_2404_09224.isClosed_iff_exists_iInf_isMaximal`
- `Papers.arxiv_2404_09224.isSemiMaximal_iff_isClosed`
- `Papers.arxiv_2404_09224.isClosed_iff_isSemiMaximal`

## Source correspondence

- `article.tex` (`arXiv:2404.09224v2`): Section 5 (`L430-L436`),
  Remark L434 citing Murphy (2014), Theorems 5.3.2 and 5.3.3.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_09224

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace

public section

section Semiprime

/-- Every unital $C^*$-algebra is a semiprime ring. -/
theorem isSemiprimeRing_of_cstarAlgebra (A : Type*) [CStarAlgebra A] : IsSemiprimeRing A := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have h1 : (star a * a) * (star a * a) = 0 := by
    calc
      (star a * a) * (star a * a) = star a * (a * star a * a) := by simp only [mul_assoc]
      _ = star a * 0 := by rw [ha (star a)]
      _ = 0 := mul_zero _
  have h2 : star (star a * a) * (star a * a) = 0 := by
    rwa [(IsSelfAdjoint.star_mul_self a).star_eq]
  have hnorm1 : ‖star a * a‖ = 0 := by
    have hsq : ‖star a * a‖ * ‖star a * a‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h2, norm_zero]
    exact mul_self_eq_zero.mp hsq
  have hnorm2 : ‖a‖ = 0 := by
    have hsq : ‖a‖ * ‖a‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hnorm1]
    exact mul_self_eq_zero.mp hsq
  exact norm_eq_zero.mp hnorm2

end Semiprime

section MaximalClosed

variable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]

/-- Every maximal left ideal in a complete unital normed ring with `‖1‖ = 1` is closed. -/
theorem isClosed_of_isMaximal (m : Ideal A) (hm : m.IsMaximal) : IsClosed (m : Set A) := by
  have hball_disj : ∀ x ∈ Metric.ball (1 : A) 1, x ∉ m := by
    intro x hx hxm
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
    have hx_unit : IsUnit x := (NormedRing.isUnit_and_norm_inverse_le_of_norm_one_sub_lt hx).1
    exact hm.ne_top (m.eq_top_of_isUnit_mem hxm hx_unit)
  have h1_not_closure : (1 : A) ∉ closure (m : Set A) := by
    intro hcl
    obtain ⟨y, hym, hy_ball⟩ := Metric.mem_closure_iff.mp hcl 1 zero_lt_one
    exact hball_disj y (by simpa [Metric.mem_ball, dist_comm] using hy_ball) hym
  have hne_top : m.closure ≠ ⊤ := (Ideal.ne_top_iff_one m.closure).mpr (by
    change (1 : A) ∉ (m.closure : Set A)
    rw [Ideal.coe_closure]
    exact h1_not_closure)
  have hle : m ≤ m.closure := fun x hx ↦ by
    change x ∈ (m.closure : Set A)
    rw [Ideal.coe_closure]
    exact subset_closure hx
  have heq : m = m.closure := hm.eq_of_le hne_top hle
  rw [← SetLike.coe_set_eq, Ideal.coe_closure] at heq
  rw [heq]
  exact isClosed_closure

/-- Every intersection of maximal left ideals in a complete unital normed ring with `‖1‖ = 1` is
closed. -/
theorem isClosed_sInf_of_isMaximal {S : Set (Ideal A)} (hS : ∀ m ∈ S, m.IsMaximal) :
    IsClosed ((sInf S : Ideal A) : Set A) := by
  have hcoe : ((sInf S : Ideal A) : Set A) = ⋂ m ∈ S, (m : Set A) := by simp
  rw [hcoe]
  exact isClosed_biInter fun m hm ↦ isClosed_of_isMaximal m (hS m hm)

/-- Any left ideal equal to an infimum of maximal left ideals in a complete unital normed ring with
`‖1‖ = 1` is closed. -/
theorem isClosed_of_eq_iInf_isMaximal {L : Ideal A} {S : Set (Ideal A)}
    (hS : ∀ m ∈ S, m.IsMaximal) (hL : L = sInf S) : IsClosed (L : Set A) :=
  hL ▸ isClosed_sInf_of_isMaximal hS

end MaximalClosed

section PureStateGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma gnsStarAlgHom_inr_one_gnsVector {φ : WeakDual ℂ A}
    (hf : φ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    (CStarAlgebra.unitizationGNS hf.1).gnsStarAlgHom ((1 : A) : Unitization ℂ A)
      (CStarAlgebra.unitizationGNS hf.1).gnsVector =
      (CStarAlgebra.unitizationGNS hf.1).gnsVector := by
  let ω₁ := CStarAlgebra.unitizationGNS hf.1
  let e : Unitization ℂ A := 1 - ((1 : A) : Unitization ℂ A)
  have he_star : star e = e := by
    simp [e, ← Unitization.inr_star]
  have he_mul : e * e = e := by
    simp [e, sub_mul, mul_sub, ← Unitization.inr_mul]
  have he_val : ω₁ (star e * e) = 0 := by
    rw [he_star, he_mul]
    change CStarAlgebra.unitizationExtend φ (1 - ((1 : A) : Unitization ℂ A)) = 0
    change (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend φ))
      (1 - ((1 : A) : Unitization ℂ A)) = 0
    rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      CStarAlgebra.unitizationExtend_one, CStarAlgebra.unitizationExtend_inr,
      TauCeti.map_one_of_mem_stateSpace hf.1, sub_self]
  have hv0 : ω₁.gnsStarAlgHom e ω₁.gnsVector = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have hinner := ω₁.inner_gnsStarAlgHom_gnsVector e e
    rw [he_val] at hinner
    exact hinner
  have hsub : ω₁.gnsStarAlgHom e ω₁.gnsVector =
      ω₁.gnsVector - ω₁.gnsStarAlgHom ((1 : A) : Unitization ℂ A) ω₁.gnsVector := by
    dsimp [e]
    rw [map_sub, map_one, sub_apply, one_apply_eq_self]
  rw [hsub, sub_eq_zero] at hv0
  exact hv0.symm

private lemma surjective_unitizationGNS_inr {φ : WeakDual ℂ A}
    (hf : φ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    Function.Surjective (fun a : A ↦
      (CStarAlgebra.unitizationGNS hf.1).gnsStarAlgHom (a : Unitization ℂ A)
        (CStarAlgebra.unitizationGNS hf.1).gnsVector) := by
  let ω₁ := CStarAlgebra.unitizationGNS hf.1
  intro η
  have hξ_norm : ‖ω₁.gnsVector‖ = 1 :=
    ω₁.norm_gnsVector (CStarAlgebra.unitizationExtend_one φ)
  have hξ_inner : ⟪ω₁.gnsVector, ω₁.gnsVector⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ_norm]
    simp
  let z : ℂ := ((⟪ω₁.gnsVector, η⟫_ℂ).im : ℂ) * Complex.I
  let η' : ω₁.GNS := η - z • ω₁.gnsVector
  have hη'_im : (⟪ω₁.gnsVector, η'⟫_ℂ).im = 0 := by
    have hval : ⟪ω₁.gnsVector, η'⟫_ℂ = ⟪ω₁.gnsVector, η⟫_ℂ - z := by
      rw [inner_sub_right, inner_smul_right, hξ_inner, mul_one]
    rw [hval, Complex.sub_im]
    simp [z]
  obtain ⟨a₀, _, ha₀⟩ := CStarAlgebra.exists_isSelfAdjoint_gnsStarAlgHom_apply_eq hf η' hη'_im
  have ha₀' : ω₁.gnsStarAlgHom (a₀ : Unitization ℂ A) ω₁.gnsVector = η' := ha₀
  have h1' : ω₁.gnsStarAlgHom ((1 : A) : Unitization ℂ A) ω₁.gnsVector = ω₁.gnsVector :=
    gnsStarAlgHom_inr_one_gnsVector hf
  refine ⟨a₀ + z • (1 : A), ?_⟩
  change ω₁.gnsStarAlgHom ((a₀ + z • (1 : A) : A) : Unitization ℂ A) ω₁.gnsVector = η
  rw [Unitization.inr_add, Unitization.inr_smul, map_add, map_smul,
    add_apply, smul_apply, ha₀', h1']
  exact sub_add_cancel η (z • ω₁.gnsVector)

/-- For a pure state $\varphi$ on a unital $C^*$-algebra $A$, the GNS cyclic map
$a \mapsto \pi_\varphi(a)\xi_\varphi$ is algebraically surjective onto $\mathcal{H}_\varphi$. -/
theorem surjective_gnsStarAlgHom_gnsVector {φ : WeakDual ℂ A}
    (hf : φ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    Function.Surjective (fun a : A ↦
      (TauCeti.stateToPositiveLinearMap φ hf.1).gnsStarAlgHom a
        (TauCeti.stateToPositiveLinearMap φ hf.1).gnsVector) := by
  let ω := TauCeti.stateToPositiveLinearMap φ hf.1
  let ω₁ := CStarAlgebra.unitizationGNS hf.1
  let π_res : A →⋆ₙₐ[ℂ] (ω₁.GNS →L[ℂ] ω₁.GNS) :=
    ω₁.gnsStarAlgHom.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hirr : π_res.IsIrreducible := CStarAlgebra.isIrreducible_gnsStarAlgHom_comp_inr hf
  have hξ₁_ne : ω₁.gnsVector ≠ 0 := by
    intro h0
    have hn : ‖ω₁.gnsVector‖ = 1 :=
      ω₁.norm_gnsVector (CStarAlgebra.unitizationExtend_one φ)
    simp [h0] at hn
  have hcyc : DenseRange (fun a : A ↦ π_res a ω₁.gnsVector) :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hirr).2
      ω₁.gnsVector hξ₁_ne
  have hinner : ∀ a : A, ⟪ω₁.gnsVector, π_res a ω₁.gnsVector⟫_ℂ = ω a := by
    intro a
    change ⟪ω₁.gnsVector, ω₁.gnsNonUnitalStarAlgHom (a : Unitization ℂ A) ω₁.gnsVector⟫_ℂ = φ a
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector,
      PositiveLinearMap.inner_gnsVector_coe]
    exact CStarAlgebra.unitizationExtend_inr φ a
  let U : ω.GNS ≃ₗᵢ[ℂ] ω₁.GNS := ω.gnsEquiv π_res ω₁.gnsVector hcyc hinner
  have hU_vec : U ω.gnsVector = ω₁.gnsVector := by
    rw [ω.gnsVector_def, ω.gnsEquiv_apply_coe π_res ω₁.gnsVector hcyc hinner 1]
    exact gnsStarAlgHom_inr_one_gnsVector hf
  intro v
  obtain ⟨a, ha⟩ := surjective_unitizationGNS_inr hf (U v)
  refine ⟨a, U.injective ?_⟩
  change U (ω.gnsNonUnitalStarAlgHom a ω.gnsVector) = U v
  rw [ω.gnsEquiv_intertwines π_res ω₁.gnsVector hcyc hinner a ω.gnsVector, hU_vec]
  exact ha

/-- The left kernel $\{x \in A : \varphi(x^* x) = 0\}$ of a state $\varphi$, bundled as a left
ideal `Ideal A`. -/
@[expose] noncomputable def leftKernelIdeal (φ : WeakDual ℂ A) (hf : φ ∈ TauCeti.stateSpace A) :
    Ideal A where
  carrier := (CStarAlgebra.leftKernel φ hf : Set A)
  add_mem' := (CStarAlgebra.leftKernel φ hf).add_mem
  zero_mem' := (CStarAlgebra.leftKernel φ hf).zero_mem
  smul_mem' c _ hx := (CStarAlgebra.isClosedLeftIdeal_leftKernel φ hf).mul_mem c hx

/-- Underlying set of `leftKernelIdeal φ hf`. -/
@[simp]
theorem coe_leftKernelIdeal (φ : WeakDual ℂ A) (hf : φ ∈ TauCeti.stateSpace A) :
    ((leftKernelIdeal φ hf : Ideal A) : Set A) = {x : A | φ (star x * x) = 0} := rfl

/-- Membership characterization of `leftKernelIdeal φ hf`. -/
@[simp, grind =]
theorem mem_leftKernelIdeal_iff (φ : WeakDual ℂ A) (hf : φ ∈ TauCeti.stateSpace A) {x : A} :
    x ∈ leftKernelIdeal φ hf ↔ φ (star x * x) = 0 := Iff.rfl

/-- Membership in `leftKernelIdeal φ hf` coincides with membership in
`CStarAlgebra.leftKernel φ hf`. -/
theorem mem_leftKernelIdeal_iff_mem_leftKernel (φ : WeakDual ℂ A)
    (hf : φ ∈ TauCeti.stateSpace A) {x : A} :
    x ∈ leftKernelIdeal φ hf ↔ x ∈ CStarAlgebra.leftKernel φ hf := Iff.rfl

/-- The left ideal `leftKernelIdeal φ hf` is norm-closed in $A$. -/
theorem isClosed_leftKernelIdeal (φ : WeakDual ℂ A) (hf : φ ∈ TauCeti.stateSpace A) :
    IsClosed ((leftKernelIdeal φ hf : Ideal A) : Set A) :=
  (CStarAlgebra.isClosedLeftIdeal_leftKernel φ hf).isClosed

private lemma mem_leftKernelIdeal_iff_gns_apply_eq_zero (φ : WeakDual ℂ A)
    (hf : φ ∈ TauCeti.stateSpace A) {x : A} :
    x ∈ leftKernelIdeal φ hf ↔
      (TauCeti.stateToPositiveLinearMap φ hf).gnsStarAlgHom x
        (TauCeti.stateToPositiveLinearMap φ hf).gnsVector = 0 := by
  let ω := TauCeti.stateToPositiveLinearMap φ hf
  have hinner := ω.inner_gnsStarAlgHom_gnsVector x x
  rw [TauCeti.stateToPositiveLinearMap_apply] at hinner
  rw [mem_leftKernelIdeal_iff, ← hinner, inner_self_eq_zero]

/-- For every pure state $\varphi \in \mathrm{ext}\, S(A)$, the left kernel
`leftKernelIdeal φ hf.1` is a maximal left ideal of $A$. -/
theorem isMaximal_leftKernel (φ : WeakDual ℂ A)
    (hf : φ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    (leftKernelIdeal φ hf.1).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J b hLJ hb_not hbJ ↦ ?_⟩
  · rw [mem_leftKernelIdeal_iff, star_one, one_mul,
      TauCeti.map_one_of_mem_stateSpace hf.1] at h1
    exact one_ne_zero h1
  · let ω := TauCeti.stateToPositiveLinearMap φ hf.1
    let π := ω.gnsStarAlgHom
    let ξ := ω.gnsVector
    let η₀ : ω.GNS := π b ξ
    have hη₀_ne : η₀ ≠ 0 := by
      intro h0
      exact hb_not ((mem_leftKernelIdeal_iff_gns_apply_eq_zero φ hf.1).mpr h0)
    let r : ℝ := ‖η₀‖⁻¹
    let u : ω.GNS := (r : ℂ) • η₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg η₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη₀_ne)]
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    let ψ_pos : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
      { toFun := fun a ↦ ⟪u, π a u⟫_ℂ
        map_add' := fun a₁ a₂ ↦ by simp [map_add]
        map_smul' := fun c a ↦ by simp [map_smul] }
      fun a ha ↦ by
        obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
        change 0 ≤ ⟪u, π (star c * c) u⟫_ℂ
        rw [map_mul, map_star, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        positivity
    have hψ1 : ψ_pos 1 = 1 := by
      change ⟪u, π 1 u⟫_ℂ = 1
      rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    have hirr : π.IsIrreducible :=
      (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hf.1).mp hf
    obtain ⟨_, hcyc_all⟩ :=
      NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hirr
    have hcyc : DenseRange (fun a : A ↦ π a u) := hcyc_all u hu_ne
    let U : ψ_pos.GNS ≃ₗᵢ[ℂ] ω.GNS :=
      ψ_pos.gnsEquiv π.toNonUnitalStarAlgHom u hcyc (fun _ ↦ rfl)
    have hψ_irr : ψ_pos.gnsStarAlgHom.IsIrreducible := by
      rw [StarAlgHom.isIrreducible_iff,
        NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange]
      refine ⟨U.symm.injective.nontrivial, fun v hv ↦ ?_⟩
      have hUv : U v ≠ 0 := fun h0 ↦ hv (U.injective (h0.trans (map_zero U).symm))
      have hcomp : (fun a : A ↦ ψ_pos.gnsStarAlgHom a v) =
          U.symm ∘ (fun a : A ↦ π a (U v)) := by
        funext a
        change ψ_pos.gnsStarAlgHom a v = U.symm (π a (U v))
        rw [ψ_pos.gnsEquiv_symm_intertwines_unital π u hcyc (fun _ ↦ rfl) a (U v),
          U.symm_apply_apply]
      change DenseRange (fun a : A ↦ ψ_pos.gnsStarAlgHom a v)
      rw [hcomp]
      exact (U.symm.surjective.denseRange).comp (hcyc_all (U v) hUv) U.symm.continuous
    have hψ_pure : ψ_pos.toWeakDual ∈ extremePoints ℝ (TauCeti.stateSpace A) :=
      (PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible hψ1).mpr hψ_irr
    let ω₂ := TauCeti.stateToPositiveLinearMap ψ_pos.toWeakDual hψ_pure.1
    let U₂ : ω₂.GNS ≃ₗᵢ[ℂ] ω.GNS :=
      ω₂.gnsEquiv π.toNonUnitalStarAlgHom u hcyc (fun a ↦ by
        rw [TauCeti.stateToPositiveLinearMap_apply]
        rfl)
    obtain ⟨a₀, ha₀⟩ := surjective_gnsStarAlgHom_gnsVector hψ_pure (U₂.symm ξ)
    have ha₀_eq : π a₀ u = ξ := by
      have happly := congrArg U₂ ha₀
      have hinter : U₂ (ω₂.gnsStarAlgHom a₀ ω₂.gnsVector) = π a₀ u := by
        calc
          U₂ (ω₂.gnsStarAlgHom a₀ ω₂.gnsVector)
            = π a₀ (U₂ ω₂.gnsVector) :=
                ω₂.gnsEquiv_intertwines_unital π u hcyc (fun a ↦ by
                  rw [TauCeti.stateToPositiveLinearMap_apply]; rfl) a₀ ω₂.gnsVector
          _ = π a₀ u := by
                rw [ω₂.gnsEquiv_apply_gnsVector π u hcyc (fun a ↦ by
                  rw [TauCeti.stateToPositiveLinearMap_apply]; rfl)]
      rw [hinter, U₂.apply_symm_apply] at happly
      exact happly
    let a : A := (r : ℂ) • a₀
    have ha_eq : π a η₀ = ξ := by
      calc
        π a η₀ = (r : ℂ) • π a₀ η₀ := by
          change π ((r : ℂ) • a₀) η₀ = (r : ℂ) • π a₀ η₀
          rw [map_smul, smul_apply]
        _ = π a₀ u := by
          change (r : ℂ) • π a₀ η₀ = π a₀ ((r : ℂ) • η₀)
          rw [map_smul]
        _ = ξ := ha₀_eq
    have hdiff_ker : 1 - a * b ∈ leftKernelIdeal φ hf.1 := by
      rw [mem_leftKernelIdeal_iff_gns_apply_eq_zero]
      change π (1 - a * b) ξ = 0
      rw [map_sub, map_one, map_mul, sub_apply,
        one_apply_eq_self, mul_apply_eq_comp, ha_eq, sub_self]
    have h1 : (1 - a * b) + a * b = 1 := sub_add_cancel 1 (a * b)
    exact h1 ▸ J.add_mem (hLJ hdiff_ker) (J.mul_mem_left a hbJ)

end PureStateGNS

section Murphy532And533

private noncomputable def sandwichCLM {A : Type*} [NonUnitalCStarAlgebra A] (u : A) :
    A →L[ℂ] A where
  toFun y := u * y * u
  map_add' y z := by rw [mul_add, add_mul]
  map_smul' c y := by simp [mul_smul_comm, smul_mul_assoc]
  cont := (continuous_const.mul continuous_id).mul continuous_const

private lemma exists_state_sandwich_of_not_mem {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {L : Ideal A} {b c : A} (hb : b ∉ L) (hc0 : 0 ≤ c)
    (hcc : c * c = star b * b) (hd : 0 < Metric.infDist c (L : Set A))
    {e : A} (heL : e ∈ L) (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) :
    ∃ φ ∈ TauCeti.stateSpace A,
      Metric.infDist c (L : Set A) ^ 2 ≤ (φ (star b * b)).re ∧
        ∀ y : A, ‖φ y‖ ≤
          (‖b‖ ^ 2 / Metric.infDist c (L : Set A) ^ 2) * ‖(1 - e) * y * (1 - e)‖ := by
  let d : ℝ := Metric.infDist c (L : Set A)
  have hb0 : b ≠ 0 := fun h0 ↦ hb (h0 ▸ L.zero_mem)
  have hc_sa : IsSelfAdjoint c := hc0.isSelfAdjoint
  have he_sa : IsSelfAdjoint e := he0.isSelfAdjoint
  let u : A := 1 - e
  have hu_sa : IsSelfAdjoint u := (IsSelfAdjoint.one A).sub he_sa
  have he_icc : e ∈ Set.Icc (0 : A) 1 := CStarAlgebra.mem_Icc_iff_norm_le_one.mpr ⟨he0, he1⟩
  have hu_icc : u ∈ Set.Icc (0 : A) 1 := Set.sub_mem_Icc_zero_iff_right.mpr he_icc
  have hu_norm : ‖u‖ ≤ 1 := (CStarAlgebra.mem_Icc_iff_norm_le_one.mp hu_icc).2
  let x : A := star (u * c)
  have hce_mem : c * e ∈ L := L.mul_mem_left c heL
  have hd_le_x : d ≤ ‖x‖ := by
    have hstar_x : x = c - c * e := by
      dsimp [x, u]
      rw [star_mul, hc_sa.star_eq, star_sub, star_one, he_sa.star_eq, mul_sub, mul_one]
    have hdist : dist c (c * e) = ‖x‖ := by rw [hstar_x, dist_eq_norm]
    exact hdist ▸ Metric.infDist_le_dist_of_mem hce_mem
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hd.trans_le hd_le_x)
  obtain ⟨ψ, hψ_state, hψ_val⟩ := TauCeti.exists_mem_stateSpace_star_mul_self hx0
  have hxx : star x * x = u * (star b * b) * u := by
    calc
      star x * x = (u * c) * star (u * c) := by simp [x]
      _ = (u * c) * (c * u) := by rw [star_mul, hc_sa.star_eq, hu_sa.star_eq]
      _ = u * (c * c) * u := by simp only [mul_assoc]
      _ = u * (star b * b) * u := by rw [hcc]
  let ω : WeakDual ℂ A :=
    StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp (sandwichCLM u))
  have hω_apply (y : A) : ω y = ψ (u * y * u) :=
    congrFun (StrongDual.coe_toWeakDual _) y
  have hω_pos : ∀ y : A, 0 ≤ y → 0 ≤ ω y := fun y hy ↦ by
    rw [hω_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hψ_state (hu_sa.conjugate_nonneg hy)
  have hω_bb : ω (star b * b) = (‖x‖ ^ 2 : ℂ) := by
    rw [hω_apply, ← hxx, hψ_val]
  have hω_1_nonneg : 0 ≤ ω 1 := hω_pos 1 zero_le_one
  let t : ℝ := (ω 1).re
  have hω_1_eq : ω 1 = (t : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hω_1_nonneg).2.symm
  have ht_nonneg : 0 ≤ t := (Complex.nonneg_iff.mp hω_1_nonneg).1
  have ht_le_one : t ≤ 1 := by
    have hre : t ≤ ‖ω 1‖ := Complex.re_le_norm (ω 1)
    have hnorm : ‖ω 1‖ ≤ 1 := by
      rw [hω_apply, mul_one]
      exact (TauCeti.norm_apply_le_of_mem_stateSpace hψ_state (u * u)).trans
        ((norm_mul_le u u).trans (by nlinarith [norm_nonneg u]))
    exact hre.trans hnorm
  have hle_alg : star b * b ≤ algebraMap ℝ A (‖b‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq b
  have hω_le : ω (star b * b) ≤ (‖b‖ ^ 2 : ℂ) * ω 1 := by
    have hmono := WeakDual.monotone_toStrongDual_of_map_nonneg hω_pos hle_alg
    change ω (star b * b) ≤ ω (algebraMap ℝ A (‖b‖ ^ 2)) at hmono
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, Complex.ofReal_pow] at hmono
    have hsmul : ω ((‖b‖ ^ 2 : ℂ) • (1 : A)) = (‖b‖ ^ 2 : ℂ) * ω 1 := by
      change (WeakDual.toStrongDual ω) ((‖b‖ ^ 2 : ℂ) • (1 : A)) = _
      rw [map_smul, WeakDual.toStrongDual_apply, smul_eq_mul]
    exact hmono.trans_eq hsmul
  have hre_le : d ^ 2 ≤ ‖b‖ ^ 2 * t := by
    have hd_sq : d ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hd_le_x, hd]
    have hsub : 0 ≤ ((‖b‖ ^ 2 : ℂ) * ω 1 - ω (star b * b)).re :=
      (Complex.nonneg_iff.mp (sub_nonneg.mpr hω_le)).1
    rw [hω_1_eq, hω_bb, Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hsub
    linarith
  have hb_sq_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb0)
  have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  have ht_ge : d ^ 2 / ‖b‖ ^ 2 ≤ t := (div_le_iff₀ hb_sq_pos).mpr (by linarith)
  have ht_pos : 0 < t := (div_pos hd_sq_pos hb_sq_pos).trans_le ht_ge
  let φ : WeakDual ℂ A := t⁻¹ • ω
  have hφ_apply (y : A) : φ y = ((t⁻¹ : ℝ) : ℂ) * ω y := rfl
  have hφ_pos : ∀ y : A, 0 ≤ y → 0 ≤ φ y := fun y hy ↦ by
    rw [hφ_apply]
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr ht_pos.le)) (hω_pos y hy)
  have hφ_1 : φ 1 = 1 := by
    rw [hφ_apply, hω_1_eq, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]
  refine ⟨φ, TauCeti.mem_stateSpace_iff_map_one.mpr ⟨hφ_pos, hφ_1⟩, ?_, fun y ↦ ?_⟩
  · have ht_inv_ge : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht_le_one
    have hbb_re : (φ (star b * b)).re = t⁻¹ * ‖x‖ ^ 2 := by
      rw [hφ_apply, hω_bb, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hd_sq : d ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hd_le_x, hd]
    rw [hbb_re]
    calc
      d ^ 2 = 1 * d ^ 2 := (one_mul _).symm
      _ ≤ t⁻¹ * ‖x‖ ^ 2 := mul_le_mul ht_inv_ge hd_sq hd_sq_pos.le (inv_nonneg.mpr ht_pos.le)
  · have ht_inv_le : t⁻¹ ≤ ‖b‖ ^ 2 / d ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ ht_pos]
      have hmul := mul_le_mul_of_nonneg_left ht_ge (div_nonneg hb_sq_pos.le hd_sq_pos.le)
      calc
        (1 : ℝ) = (‖b‖ ^ 2 / d ^ 2) * (d ^ 2 / ‖b‖ ^ 2) := by
          rw [div_mul_div_cancel₀ hd_sq_pos.ne', div_self hb_sq_pos.ne']
        _ ≤ (‖b‖ ^ 2 / d ^ 2) * t := hmul
    rw [hφ_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), hω_apply]
    exact mul_le_mul ht_inv_le (TauCeti.norm_apply_le_of_mem_stateSpace hψ_state _)
      (norm_nonneg _) (div_nonneg hb_sq_pos.le hd_sq_pos.le)

private lemma isExtreme_stateSpace_inter_ker {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) :
    IsExtreme ℝ (TauCeti.stateSpace A) {ψ ∈ TauCeti.stateSpace A | ∀ y ∈ B, ψ y = 0} := by
  refine ⟨sep_subset _ _, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψ ⟨u, v, hu, hv, _, hcomb⟩ ↦ ?_⟩
  subst hcomb
  refine ⟨hψ₁, fun y hyB ↦ ?_⟩
  have hpos_zero : ∀ z ∈ B, 0 ≤ z → ψ₁ z = 0 := fun z hzB hz0 ↦ by
    have h1 : 0 ≤ ψ₁ z := TauCeti.map_nonneg_of_mem_stateSpace hψ₁ hz0
    have h2 : 0 ≤ ψ₂ z := TauCeti.map_nonneg_of_mem_stateSpace hψ₂ hz0
    have hsum : (u • ψ₁ + v • ψ₂) z = 0 := hψ.2 z hzB
    have hsum_re : u * (ψ₁ z).re + v * (ψ₂ z).re = 0 := by
      have := congrArg Complex.re hsum
      simpa [WeakDual.real_smul_apply, Complex.zero_re] using this
    have hre1 : 0 ≤ (ψ₁ z).re := (Complex.nonneg_iff.mp h1).1
    have hre2 : 0 ≤ (ψ₂ z).re := (Complex.nonneg_iff.mp h2).1
    have hre_zero : (ψ₁ z).re = 0 := by nlinarith
    exact Complex.ext hre_zero (Complex.nonneg_iff.mp h1).2.symm
  have hstar_zero : ψ₁ (star y * y) = 0 :=
    hpos_zero (star y * y) (B.mul_mem (B.star_mem' hyB) hyB) (star_mul_self_nonneg y)
  exact CStarAlgebra.map_eq_zero_of_mem_leftKernel hψ₁
    ((CStarAlgebra.mem_leftKernel_iff ψ₁ hψ₁).mpr hstar_zero)

/-- **Murphy (2014), Theorem 5.3.2**: for every closed left ideal $L \subseteq A$ of a unital
$C^*$-algebra and every $b \notin L$, there exists a pure state
$\varphi \in \mathrm{ext}\, S(A)$ such that $L \subseteq L_\varphi$ and $b \notin L_\varphi$. -/
theorem exists_pureState_leftKernelIdeal_ge_not_mem {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {L : Ideal A} (hL : IsClosed (L : Set A)) {b : A} (hb : b ∉ L) :
    ∃ (φ : WeakDual ℂ A) (hf : φ ∈ extremePoints ℝ (TauCeti.stateSpace A)),
      L ≤ leftKernelIdeal φ hf.1 ∧ b ∉ leftKernelIdeal φ hf.1 := by
  classical
  have hb0 : b ≠ 0 := fun h0 ↦ hb (h0 ▸ L.zero_mem)
  have : Nontrivial A := ⟨⟨b, 0, hb0⟩⟩
  let L_sub : Submodule ℂ A :=
    { carrier := (L : Set A)
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      smul_mem' := fun c _ hx ↦ by rw [Algebra.smul_def]; exact L.mul_mem_left _ hx }
  have hL_cli : L_sub.IsClosedLeftIdeal := ⟨hL, fun a _ hx ↦ L.mul_mem_left a hx⟩
  let B : NonUnitalStarSubalgebra ℂ A := hL_cli.symmetricCore
  have : IsClosed (B : Set A) := hL_cli.isClosed_symmetricCore
  have hB_not_mem : star b * b ∉ B := by
    intro hmem
    have hb_sub : b ∈ L_sub := by
      rw [← hL_cli.associatedLeftIdeal_symmetricCore]
      exact hmem
    exact hb hb_sub
  let c : A := CFC.sqrt (star b * b)
  have hc0 : 0 ≤ c := CFC.sqrt_nonneg _
  have hcc : c * c = star b * b := CFC.sqrt_mul_sqrt_self (star b * b) (star_mul_self_nonneg b)
  have hc_not_mem : c ∉ L := by
    intro hcL
    have hbbL : star b * b ∈ L := by rw [← hcc]; exact L.mul_mem_left c hcL
    have hbb_star : star (star b * b) ∈ L := by simpa using hbbL
    exact hB_not_mem ⟨hbbL, hbb_star⟩
  let d : ℝ := Metric.infDist c (L : Set A)
  have hd : 0 < d := by
    rw [← Metric.infDist_pos_iff_notMem_closure ⟨0, L.zero_mem⟩, hL.closure_eq]
    exact hc_not_mem
  obtain ⟨φ_fallback, hφ_fallback⟩ := TauCeti.stateSpace_nonempty (A := A)
  let l : Filter B := CStarAlgebra.approximateUnit B
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  let Φ : B → WeakDual ℂ A := fun e ↦
    if he : 0 ≤ e ∧ ‖(e : A)‖ ≤ 1 then
      (exists_state_sandwich_of_not_mem hb hc0 hcc hd e.2.1 he.1 he.2).choose
    else φ_fallback
  have hΦ_eq {e : B} (he0 : 0 ≤ e) (he1 : ‖(e : A)‖ ≤ 1) :
      Φ e = (exists_state_sandwich_of_not_mem hb hc0 hcc hd e.2.1 he0 he1).choose := by
    dsimp only [Φ]
    split_ifs with h
    · rfl
    · exact absurd ⟨he0, he1⟩ h
  have hΦ_mem : ∀ e : B, Φ e ∈ TauCeti.stateSpace A := fun e ↦ by
    dsimp only [Φ]
    split_ifs with he
    · exact (exists_state_sandwich_of_not_mem hb hc0 hcc hd e.2.1 he.1 he.2).choose_spec.1
    · exact hφ_fallback
  obtain ⟨φ, hφ_state, hφ_clust⟩ := TauCeti.isCompact_stateSpace.exists_mapClusterPt
    (f := l) (u := Φ) (Filter.tendsto_principal.mpr (Eventually.of_forall hΦ_mem))
  have hΦ_zero : ∀ y : B, Tendsto (fun e : B ↦ Φ e (y : A)) l (𝓝 0) := fun y ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmul : Tendsto (fun e : B ↦ ‖(y : A) - (e : A) * (y : A)‖) l (𝓝 0) := by
      have ht := tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right y)
      exact ht.congr fun e ↦ by rw [norm_sub_rev]; rfl
    have hconst : Tendsto (fun e : B ↦ (‖b‖ ^ 2 / d ^ 2) * ‖(y : A) - (e : A) * (y : A)‖)
        l (𝓝 0) := by
      simpa only [mul_zero] using hmul.const_mul (‖b‖ ^ 2 / d ^ 2)
    refine squeeze_zero_norm' ?_ hconst
    filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
    have hspec :=
      (exists_state_sandwich_of_not_mem hb hc0 hcc hd e.2.1 he0 he1).choose_spec.2.2 (y : A)
    have hu1 : ‖1 - (e : A)‖ ≤ 1 := by
      have he_icc : (e : A) ∈ Set.Icc (0 : A) 1 :=
        CStarAlgebra.mem_Icc_iff_norm_le_one.mpr ⟨he0, he1⟩
      exact (CStarAlgebra.mem_Icc_iff_norm_le_one.mp
        (Set.sub_mem_Icc_zero_iff_right.mpr he_icc)).2
    have hbound : ‖(1 - (e : A)) * (y : A) * (1 - (e : A))‖ ≤
        ‖(y : A) - (e : A) * (y : A)‖ := by
      have hsub : (1 - (e : A)) * (y : A) = (y : A) - (e : A) * (y : A) := by rw [sub_mul, one_mul]
      calc
        ‖(1 - (e : A)) * (y : A) * (1 - (e : A))‖
          ≤ ‖(1 - (e : A)) * (y : A)‖ * ‖1 - (e : A)‖ := norm_mul_le _ _
        _ ≤ ‖(y : A) - (e : A) * (y : A)‖ * 1 := by
            rw [hsub]
            exact mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
        _ = ‖(y : A) - (e : A) * (y : A)‖ := mul_one _
    rw [sub_zero, norm_norm]
    calc
      ‖Φ e (y : A)‖ ≤ (‖b‖ ^ 2 / d ^ 2) * ‖(1 - (e : A)) * (y : A) * (1 - (e : A))‖ :=
          hΦ_eq he0 he1 ▸ hspec
      _ ≤ (‖b‖ ^ 2 / d ^ 2) * ‖(y : A) - (e : A) * (y : A)‖ :=
          mul_le_mul_of_nonneg_left hbound (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hφ_B : ∀ y ∈ B, φ y = 0 := fun y hyB ↦ by
    let yB : B := ⟨y, hyB⟩
    have hcl : MapClusterPt (φ y) l (fun e : B ↦ Φ e y) :=
      (WeakDual.eval_continuous y).continuousAt.mapClusterPt hφ_clust
    have hle : ∀ ε : ℝ, 0 < ε → ‖φ y‖ ≤ ε := fun ε hε ↦ by
      have hev : ∀ᶠ e : B in l, Φ e y ∈ Metric.closedBall (0 : ℂ) ε :=
        (Metric.tendsto_nhds.mp (hΦ_zero yB) ε hε).mono fun _ h ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using h.le
      have hmem := Metric.isClosed_closedBall.mem_of_mapClusterPt hcl hev
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using hle ε hε) (norm_nonneg _))
  have hφ_bb : d ^ 2 ≤ (φ (star b * b)).re := by
    have hcont : Continuous (fun ψ : WeakDual ℂ A ↦ (ψ (star b * b)).re) :=
      Complex.continuous_re.comp (WeakDual.eval_continuous (star b * b))
    have hcl : MapClusterPt (φ (star b * b)).re l (fun e : B ↦ (Φ e (star b * b)).re) :=
      hcont.continuousAt.mapClusterPt hφ_clust
    have hev : ∀ᶠ e : B in l, (Φ e (star b * b)).re ∈ Set.Ici (d ^ 2) := by
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
      exact hΦ_eq he0 he1 ▸
        (exists_state_sandwich_of_not_mem hb hc0 hcc hd e.2.1 he0 he1).choose_spec.2.1
    exact isClosed_Ici.mem_of_mapClusterPt hcl hev
  let K : Set (WeakDual ℂ A) := {ψ ∈ TauCeti.stateSpace A | ∀ y ∈ B, ψ y = 0}
  have hK_ne : K.Nonempty := ⟨φ, hφ_state, hφ_B⟩
  have hK_closed : IsClosed K := by
    have hB_closed : IsClosed {ψ : WeakDual ℂ A | ∀ y ∈ B, ψ y = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (WeakDual.eval_continuous y) continuous_const
    exact TauCeti.isClosed_stateSpace.inter hB_closed
  have hK_cpt : IsCompact K := TauCeti.isCompact_stateSpace.of_isClosed_subset hK_closed
    (sep_subset _ _)
  let obj : WeakDual ℂ A →L[ℝ] ℝ :=
    { toFun := fun ψ ↦ (ψ (star b * b)).re
      map_add' := fun ψ₁ ψ₂ ↦ by simp
      map_smul' := fun r ψ ↦ by simp
      cont := Complex.continuous_re.comp (WeakDual.eval_continuous (star b * b)) }
  obtain ⟨φ₀, hφ₀_extK, hφ₀_max⟩ := hK_cpt.exists_mem_extremePoints_isMaxOn hK_ne obj
  have hφ₀_pure : φ₀ ∈ extremePoints ℝ (TauCeti.stateSpace A) :=
    (isExtreme_stateSpace_inter_ker B).extremePoints_subset_extremePoints hφ₀_extK
  refine ⟨φ₀, hφ₀_pure, fun x hxL ↦ ?_, fun hbx ↦ ?_⟩
  · have hxx_mem : star x * x ∈ B := by
      have hx_sub : x ∈ L_sub := hxL
      rwa [← hL_cli.associatedLeftIdeal_symmetricCore] at hx_sub
    exact (mem_leftKernelIdeal_iff φ₀ hφ₀_pure.1).mpr (hφ₀_extK.1.2 (star x * x) hxx_mem)
  · have hmax : (φ (star b * b)).re ≤ (φ₀ (star b * b)).re :=
      hφ₀_max (z := φ) (⟨hφ_state, hφ_B⟩ : φ ∈ K)
    have hpos : 0 < (φ₀ (star b * b)).re := (sq_pos_of_pos hd).trans_le (hφ_bb.trans hmax)
    rw [mem_leftKernelIdeal_iff] at hbx
    simp [hbx] at hpos

/-- **Murphy (2014), Theorem 5.3.3**: a left ideal $L$ of a unital $C^*$-algebra $A$ is norm-closed
if and only if $L$ is an intersection of maximal left ideals. -/
theorem isClosed_iff_exists_iInf_isMaximal {A : Type*} [CStarAlgebra A] (L : Ideal A) :
    IsClosed (L : Set A) ↔
      ∃ S : Set (Ideal A), (∀ m ∈ S, m.IsMaximal) ∧ L = sInf S := by
  constructor
  · intro hL
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    refine ⟨{m : Ideal A | m.IsMaximal ∧ L ≤ m}, fun _ hm ↦ hm.1, le_antisymm ?_ ?_⟩
    · exact le_sInf fun _ hm ↦ hm.2
    · intro b hb
      by_contra hnb
      obtain ⟨φ, hf, hLle, hbn⟩ := exists_pureState_leftKernelIdeal_ge_not_mem hL hnb
      exact hbn ((Ideal.mem_sInf.mp hb) ⟨isMaximal_leftKernel φ hf, hLle⟩)
  · rintro ⟨S, hS, rfl⟩
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · have htop : sInf S = (⊤ : Ideal A) :=
        (Ideal.eq_top_iff_one (sInf S)).mpr (Subsingleton.elim (1 : A) 0 ▸ (sInf S).zero_mem)
      rw [htop]
      exact isClosed_univ
    · exact isClosed_sInf_of_isMaximal hS

/-- A left ideal `L` of a unital $C^*$-algebra `A` is semi-maximal if and only if `L` is
norm-closed. -/
theorem isSemiMaximal_iff_isClosed {A : Type*} [CStarAlgebra A] (L : Ideal A) :
    IsSemiMaximal L ↔ IsClosed (L : Set A) :=
  (isClosed_iff_exists_iInf_isMaximal L).symm

/-- A left ideal `L` of a unital $C^*$-algebra `A` is norm-closed if and only if `L` is
semi-maximal. -/
theorem isClosed_iff_isSemiMaximal {A : Type*} [CStarAlgebra A] (L : Ideal A) :
    IsClosed (L : Set A) ↔ IsSemiMaximal L :=
  isClosed_iff_exists_iInf_isMaximal L

end Murphy532And533

end

end Papers.arxiv_2404_09224
