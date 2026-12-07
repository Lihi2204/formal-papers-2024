module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11663.EqualRankWeyl
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.Algebra.Lie.Weights.Sl2System
public import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Representation
public import TauCeti.RepresentationTheory.Spin.Structure

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.Lie.HighestWeight.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.HighestWeight.Decomposition
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Isotypic
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Dimension
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.Weights.StructureConstant.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Dimension
import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign

/-!
# Spin Polarization, Kostant's Decomposition, and `Cl(𝔭)^𝔨 ≃ₐ[ℂ] (W^1 → ℂ)`

This module constructs the Fock spin module `S = ⋀ 𝔭⁻` for an arbitrary connected equal-rank
complex reductive symmetric pair `P : EqualRankSymmetricPair 𝔤`, builds the enveloping-algebra
homomorphism `α : U(𝔨) →ₐ[ℂ] Cl(𝔭)`, proves Kostant's multiplicity-free decomposition
`S = ⨁_{σ ∈ W^1} E_{σρ - ρ_𝔨}` (Section 2 of `arXiv:2411.11663v1`), and concludes
`Cl(𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S) ≃ₐ[ℂ] (W^1 → ℂ)`.
-/

public section

namespace Papers.arxiv_2411_11663

open LieAlgebra LieModule Module CliffordAlgebra
open scoped DirectSum TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace EqualRankSymmetricPair

section SpinDecomp

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

/-! ### Noncompact Roots and Spin Polarization `𝔭 = 𝔭⁻ ⊕ 𝔭⁺` -/

/-- Noncompact positive roots `Δ_𝔭⁺ ⊆ P.𝔱ss.root` relative to `P.b𝔤`. -/
noncomputable def noncompactPosRoots : Finset P.𝔱ss.root :=
  let _ := Classical.decPred fun j : P.𝔱ss.root ↦ P.IsNoncompactRoot j.1
  (TauCeti.posRootsFinset (IsKilling.rootSystem P.𝔱ss) P.b𝔤).filter
    fun j ↦ P.IsNoncompactRoot j.1

@[simp] theorem mem_noncompactPosRoots {j : P.𝔱ss.root} :
    j ∈ P.noncompactPosRoots ↔ P.b𝔤.IsPos j ∧ P.IsNoncompactRoot j.1 := by
  simp [noncompactPosRoots, TauCeti.mem_posRootsFinset]

/-- All noncompact roots `Δ_𝔭 ⊆ P.𝔱ss.root`. -/
noncomputable def noncompactRoots : Finset P.𝔱ss.root :=
  let _ := Classical.decPred fun j : P.𝔱ss.root ↦ P.IsNoncompactRoot j.1
  Finset.univ.filter fun j ↦ P.IsNoncompactRoot j.1

@[simp] theorem mem_noncompactRoots {j : P.𝔱ss.root} :
    j ∈ P.noncompactRoots ↔ P.IsNoncompactRoot j.1 := by
  simp [noncompactRoots]

lemma isPos_neg_iff (j : P.𝔱ss.root) :
    let _ := (IsKilling.rootSystem P.𝔱ss).indexNeg
    P.b𝔤.IsPos (-j) ↔ ¬ P.b𝔤.IsPos j := by
  let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
  rw [← TauCeti.mem_negRoots (IsKilling.rootSystem P.𝔱ss) P.b𝔤 j,
    ← TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots (IsKilling.rootSystem P.𝔱ss) P.b𝔤 j]
  rfl

lemma coe_indexNeg (j : P.𝔱ss.root) :
    let _ := (IsKilling.rootSystem P.𝔱ss).indexNeg
    ((-j : P.𝔱ss.root) : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) = -j.1 := by
  let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
  ext t
  have h := RootPairing.root_neg_index (IsKilling.rootSystem P.𝔱ss) j
  exact congrArg (fun f : Module.Dual ℂ P.𝔱ss ↦ f t) h

private lemma indexNeg_mem_noncompactRoots_iff (j : P.𝔱ss.root) :
    let _ := (IsKilling.rootSystem P.𝔱ss).indexNeg
    (-j) ∈ P.noncompactRoots ↔ j ∈ P.noncompactRoots := by
  let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
  simp only [mem_noncompactRoots, P.coe_indexNeg, P.isNoncompactRoot_neg_iff]

/-- Canonical `ℂ`-linear isomorphism `P.𝔭₀ ≃ₗ[ℂ] P.𝔭`. -/
noncomputable def 𝔭₀Equiv𝔭 : P.𝔭₀ ≃ₗ[ℂ] P.𝔭 where
  toFun x := ⟨x.1.1, P.mem_𝔭_iff.mpr (by
    have h1 := x.2
    rw [LieEquiv.mem_antiFixedSubmodule_iff] at h1
    have h2 := congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) h1
    rw [P.coe_θss] at h2
    exact h2)⟩
  invFun x := ⟨⟨x.1, P.𝔭_le_𝔤ss x.2⟩, by
    rw [LieEquiv.mem_antiFixedSubmodule_iff]
    exact Subtype.ext (by rw [P.coe_θss]; exact P.mem_𝔭_iff.mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_𝔭₀Equiv𝔭 (x : P.𝔭₀) : (P.𝔭₀Equiv𝔭 x : 𝔤) = x.1.1 := by
  unfold 𝔭₀Equiv𝔭; rfl

@[simp] theorem coe_𝔭₀Equiv𝔭_symm (x : P.𝔭) :
    ((P.𝔭₀Equiv𝔭.symm x : P.𝔭₀) : 𝔤ss 𝔤).1 = x.1 := by
  unfold 𝔭₀Equiv𝔭; rfl

/-- Linear inclusion `P.𝔭 →ₗ[ℂ] 𝔤ss 𝔤`. -/
noncomputable def 𝔭To𝔤ss : P.𝔭 →ₗ[ℂ] 𝔤ss 𝔤 where
  toFun x := ⟨x.1, P.𝔭_le_𝔤ss x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_𝔭To𝔤ss (x : P.𝔭) : (P.𝔭To𝔤ss x : 𝔤) = x.1 := by
  unfold 𝔭To𝔤ss; rfl

lemma 𝔭To𝔤ss_injective : Function.Injective P.𝔭To𝔤ss :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) h)

/-- Embeds a `P.𝔱ss`-root space of a noncompact root `α` into `P.𝔭`. -/
noncomputable def rootSpaceTo𝔭 {α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)}
    (hα : P.IsNoncompactRoot α) :
    (rootSpace P.𝔱ss α).toSubmodule →ₗ[ℂ] P.𝔭 where
  toFun x := P.𝔭₀Equiv𝔭 ⟨x.1, P.isNoncompactRoot_iff.mp hα x.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem coe_rootSpaceTo𝔭 {α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)}
    (hα : P.IsNoncompactRoot α) (x : (rootSpace P.𝔱ss α).toSubmodule) :
    (P.rootSpaceTo𝔭 hα x : 𝔤) = x.1.1 := by
  unfold rootSpaceTo𝔭; simp

/-- Subspace `𝔭⁺ = ⨁_{β ∈ Δ_𝔭⁺} 𝔤_β ≤ P.𝔭` (annihilation summand of the polarization). -/
noncomputable def 𝔭Plus : Submodule ℂ P.𝔭 :=
  ⨆ j : P.noncompactPosRoots,
    ((rootSpace P.𝔱ss j.1.1).toSubmodule).comap P.𝔭To𝔤ss

/-- Subspace `𝔭⁻ = ⨁_{β ∈ Δ_𝔭⁺} 𝔤_{-β} ≤ P.𝔭` (creation summand `W` of the polarization). -/
noncomputable def 𝔭Minus : Submodule ℂ P.𝔭 :=
  ⨆ j : P.noncompactPosRoots,
    ((rootSpace P.𝔱ss (-j.1.1)).toSubmodule).comap P.𝔭To𝔤ss

/-- Orthogonality of root spaces under `P.B` when weights do not sum to zero. -/
theorem B_eq_zero_of_mem_rootSpace {α β : Weight ℂ P.𝔱ss (𝔤ss 𝔤)}
    (hsum : (α : P.𝔱ss → ℂ) + β ≠ 0) {x y : 𝔤ss 𝔤}
    (hx : x ∈ rootSpace P.𝔱ss α) (hy : y ∈ rootSpace P.𝔱ss β) :
    P.B x.1 y.1 = 0 := by
  have hex : ∃ t : P.𝔱ss, α t + β t ≠ 0 := by
    by_contra h; push Not at h; exact hsum (funext fun t ↦ h t)
  obtain ⟨t, ht⟩ := hex
  have hinv := P.B_lieInv (t.1.1 : 𝔤) x.1 y.1
  have htx : ⁅(t.1.1 : 𝔤), x.1⁆ = α t • x.1 := by
    have := (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul
      (K := ℂ) (L := 𝔤ss 𝔤) (H := P.𝔱ss)).mp hx t
    exact congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) this
  have hty : ⁅(t.1.1 : 𝔤), y.1⁆ = β t • y.1 := by
    have := (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul
      (K := ℂ) (L := 𝔤ss 𝔤) (H := P.𝔱ss)).mp hy t
    exact congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) this
  rw [htx, hty, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hinv
  have hmul : (α t + β t) * P.B x.1 y.1 = 0 := by linear_combination hinv
  exact (mul_eq_zero.mp hmul).resolve_left ht

private lemma root_add_ne_zero_of_isPos {j₁ j₂ : P.𝔱ss.root}
    (hj₁ : P.b𝔤.IsPos j₁) (hj₂ : P.b𝔤.IsPos j₂) :
    (j₁.1 : P.𝔱ss → ℂ) + (j₂.1 : P.𝔱ss → ℂ) ≠ 0 := by
  intro h0
  have hlin : (j₁.1.toLinear : Module.Dual ℂ P.𝔱ss) + j₂.1.toLinear = 0 :=
    LinearMap.ext fun t ↦ congrFun h0 t
  have hpos1 := (TauCeti.mem_posRoots_iff_root_mem_posRootCone
    (IsKilling.rootSystem P.𝔱ss) P.b𝔤).mp ((TauCeti.mem_posRoots _ _ _).mpr hj₁)
  have hpos2 := (TauCeti.mem_posRoots_iff_root_mem_posRootCone
    (IsKilling.rootSystem P.𝔱ss) P.b𝔤).mp ((TauCeti.mem_posRoots _ _ _).mpr hj₂)
  have hzero := TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone
    (IsKilling.rootSystem P.𝔱ss) P.b𝔤 hpos1 hpos2 hlin
  exact (IsKilling.rootSystem P.𝔱ss).ne_zero j₁ hzero

private lemma neg_root_add_neg_root_ne_zero_of_isPos {j₁ j₂ : P.𝔱ss.root}
    (hj₁ : P.b𝔤.IsPos j₁) (hj₂ : P.b𝔤.IsPos j₂) :
    ((-j₁.1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) : P.𝔱ss → ℂ) + (-j₂.1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) ≠ 0 := by
  intro h0
  apply P.root_add_ne_zero_of_isPos hj₁ hj₂
  ext t
  have := congrFun h0 t
  change (-j₁.1 t) + (-j₂.1 t) = 0 at this
  have h1 : (j₁.1 : P.𝔱ss → ℂ) t + (j₂.1 : P.𝔱ss → ℂ) t = 0 := by linear_combination -this
  exact h1

/-- `P.B` vanishes identically on `P.𝔭Plus × P.𝔭Plus`. -/
theorem B_eq_zero_on_𝔭Plus {a b : P.𝔭} (ha : a ∈ P.𝔭Plus) (hb : b ∈ P.𝔭Plus) :
    P.B a.1 b.1 = 0 := by
  suffices h : ∀ x ∈ P.𝔭Plus, ∀ y ∈ P.𝔭Plus, P.B x.1 y.1 = 0 from h a ha b hb
  intro x hx
  unfold 𝔭Plus at hx
  induction hx using Submodule.iSup_induction' with
  | mem j₁ u hu =>
    intro y hy
    have h1 := (P.mem_noncompactPosRoots.mp j₁.2).1
    unfold 𝔭Plus at hy
    induction hy using Submodule.iSup_induction' with
    | mem j₂ v hv =>
      have h2 := (P.mem_noncompactPosRoots.mp j₂.2).1
      exact P.B_eq_zero_of_mem_rootSpace (P.root_add_ne_zero_of_isPos h1 h2) hu hv
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [Submodule.coe_add, map_add, ih1, ih2, add_zero]
  | zero => intro _ _; simp
  | add _ _ _ _ ih1 ih2 =>
    intro y hy
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, ih1 y hy, ih2 y hy, add_zero]

/-- `P.B` vanishes identically on `P.𝔭Minus × P.𝔭Minus`. -/
theorem B_eq_zero_on_𝔭Minus {a b : P.𝔭} (ha : a ∈ P.𝔭Minus) (hb : b ∈ P.𝔭Minus) :
    P.B a.1 b.1 = 0 := by
  suffices h : ∀ x ∈ P.𝔭Minus, ∀ y ∈ P.𝔭Minus, P.B x.1 y.1 = 0 from h a ha b hb
  intro x hx
  unfold 𝔭Minus at hx
  induction hx using Submodule.iSup_induction' with
  | mem j₁ u hu =>
    intro y hy
    have h1 := (P.mem_noncompactPosRoots.mp j₁.2).1
    unfold 𝔭Minus at hy
    induction hy using Submodule.iSup_induction' with
    | mem j₂ v hv =>
      have h2 := (P.mem_noncompactPosRoots.mp j₂.2).1
      exact P.B_eq_zero_of_mem_rootSpace (P.neg_root_add_neg_root_ne_zero_of_isPos h1 h2) hu hv
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [Submodule.coe_add, map_add, ih1, ih2, add_zero]
  | zero => intro _ _; simp
  | add _ _ _ _ ih1 ih2 =>
    intro y hy
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, ih1 y hy, ih2 y hy, add_zero]

private lemma polar_𝔭QuadraticForm (x y : P.𝔭) :
    QuadraticMap.polar P.𝔭QuadraticForm x y = 2 * P.B x.1 y.1 := by
  have h := P.polarBilin_𝔭QuadraticForm x y; simpa using h

private lemma 𝔭QuadraticForm_eq (x : P.𝔭) :
    P.𝔭QuadraticForm x = P.B x.1 x.1 := by
  have h := P.polar_𝔭QuadraticForm x x
  rw [QuadraticMap.polar_self, two_smul, ← two_mul] at h
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h

theorem 𝔭QuadraticForm_eq_zero_on_𝔭Plus (x : P.𝔭Plus) :
    P.𝔭QuadraticForm x.1 = 0 := by
  rw [P.𝔭QuadraticForm_eq]; exact P.B_eq_zero_on_𝔭Plus x.2 x.2

theorem 𝔭QuadraticForm_eq_zero_on_𝔭Minus (x : P.𝔭Minus) :
    P.𝔭QuadraticForm x.1 = 0 := by
  rw [P.𝔭QuadraticForm_eq]; exact P.B_eq_zero_on_𝔭Minus x.2 x.2

/-- Direct sum decomposition `P.𝔭 = P.𝔭Minus ⊕ P.𝔭Plus`. -/
theorem isCompl_𝔭Minus_𝔭Plus : IsCompl P.𝔭Minus P.𝔭Plus := by
  let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
  let φ : P.𝔭 →ₗ[ℂ] 𝔤ss 𝔤 := P.𝔭To𝔤ss
  have hφ_inj : Function.Injective φ := P.𝔭To𝔤ss_injective
  have hcodisj : Codisjoint P.𝔭Minus P.𝔭Plus := by
    rw [codisjoint_iff, eq_top_iff]; intro x _
    let 𝔭₀Sub : LieSubmodule ℂ P.𝔱ss (𝔤ss 𝔤) :=
      { carrier := P.𝔭₀
        zero_mem' := P.𝔭₀.zero_mem
        add_mem' := fun hx hy ↦ P.𝔭₀.add_mem hx hy
        smul_mem' := fun c _ hx ↦ P.𝔭₀.smul_mem c hx
        lie_mem := fun {t y} hy ↦ by
          change P.θss ⁅(t : 𝔤ss 𝔤), y⁆ = -⁅(t : 𝔤ss 𝔤), y⁆
          have ht : P.θss (t : 𝔤ss 𝔤) = t :=
            Subtype.ext (by rw [P.coe_θss]; exact P.mem_𝔨₀_iff.mp (P.𝔱ss_le_𝔨₀ t.2))
          rw [P.θss.map_lie, ht]
          rw [SetLike.mem_coe, LieEquiv.mem_antiFixedSubmodule_iff] at hy
          rw [hy, lie_neg] }
    have hx₀ : φ x ∈ 𝔭₀Sub := by
      change P.θss (φ x) = -φ x
      exact Subtype.ext (by rw [P.coe_θss]; exact P.mem_𝔭_iff.mp x.2)
    have hdec : φ x ∈ ⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
        (P.𝔭₀ ⊓ (rootSpace P.𝔱ss α).toSubmodule) := by
      have hx' : φ x ∈ (⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤), 𝔭₀Sub ⊓ rootSpace P.𝔱ss α) := by
        rw [← LieModule.eq_iSup_inf_genWeightSpace ℂ P.𝔱ss (𝔤ss 𝔤) 𝔭₀Sub]; exact hx₀
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hx'
      simp_rw [LieSubmodule.inf_toSubmodule] at hx'
      exact hx'
    have hcomap : (⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
        ((P.𝔭₀ ⊓ (rootSpace P.𝔱ss α).toSubmodule).comap φ)) ≤ P.𝔭Minus ⊔ P.𝔭Plus := by
      refine iSup_le fun α ↦ ?_
      by_cases h0 : α.IsZero
      · have hα0 : (α : P.𝔱ss → ℂ) = 0 := h0.eq
        intro y hy
        have hy_t : φ y ∈ (P.𝔱ss : Submodule ℂ (𝔤ss 𝔤)) := by
          have := hy.2; rw [hα0] at this
          have h0eq : (rootSpace P.𝔱ss (0 : P.𝔱ss → ℂ)).toSubmodule = P.𝔱ss.toSubmodule :=
            congrArg LieSubmodule.toSubmodule
              (LieAlgebra.rootSpace_zero_eq (R := ℂ) (L := 𝔤ss 𝔤) P.𝔱ss)
          exact h0eq ▸ this
        have hzero : φ y = 0 := (disjoint_iff.mp
          (P.θss_involutive.isSymmetricDecomposition
            (isUnit_of_invertible (2 : ℂ))).1.1.disjoint).le
          ⟨P.𝔱ss_le_𝔨₀ hy_t, hy.1⟩
        rw [hφ_inj (hzero.trans (map_zero φ).symm)]; exact Submodule.zero_mem _
      · let j : P.𝔱ss.root := ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        rcases P.isCompactRoot_or_isNoncompactRoot α with hc | hn
        · intro y hy
          have hzero : φ y = 0 := (disjoint_iff.mp
            (P.θss_involutive.isSymmetricDecomposition
              (isUnit_of_invertible (2 : ℂ))).1.1.disjoint).le
            ⟨(P.isCompactRoot_iff.mp hc) hy.2, hy.1⟩
          rw [hφ_inj (hzero.trans (map_zero φ).symm)]; exact Submodule.zero_mem _
        · by_cases hpos : P.b𝔤.IsPos j
          · intro y hy
            exact Submodule.mem_sup_right <|
              Submodule.mem_iSup_of_mem ⟨j, P.mem_noncompactPosRoots.mpr ⟨hpos, hn⟩⟩ hy.2
          · have hneg_pos : P.b𝔤.IsPos (-j) := (P.isPos_neg_iff j).mpr hpos
            have hneg_nc : P.IsNoncompactRoot (-j).1 := by
              rw [P.coe_indexNeg j]; exact (P.isNoncompactRoot_neg_iff α).mpr hn
            intro y hy
            apply Submodule.mem_sup_left
            refine Submodule.mem_iSup_of_mem
              ⟨-j, P.mem_noncompactPosRoots.mpr ⟨hneg_pos, hneg_nc⟩⟩ ?_
            have heq : (-((-j : P.𝔱ss.root).1 : P.𝔱ss → ℂ)) = α := by
              ext t; change -((-j : P.𝔱ss.root).1 t) = α t; rw [P.coe_indexNeg j]
              exact neg_neg (α t)
            exact show φ y ∈ (rootSpace P.𝔱ss (-((-j : P.𝔱ss.root).1))).toSubmodule by
              rw [heq]; exact hy.2
    have hmap_eq : (⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
        (P.𝔭₀ ⊓ (rootSpace P.𝔱ss α).toSubmodule).comap φ).map φ =
        ⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤), (P.𝔭₀ ⊓ (rootSpace P.𝔱ss α).toSubmodule) := by
      rw [Submodule.map_iSup]
      refine iSup_congr fun α ↦ le_antisymm (Submodule.map_comap_le φ _) ?_
      rintro y ⟨hy0, hyr⟩
      exact ⟨P.𝔭₀Equiv𝔭 ⟨y, hy0⟩, ⟨hy0, hyr⟩, rfl⟩
    have hmem_map : φ x ∈ (⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
        (P.𝔭₀ ⊓ (rootSpace P.𝔱ss α).toSubmodule).comap φ).map φ :=
      hmap_eq ▸ hdec
    rcases Submodule.mem_map.mp hmem_map with ⟨x', hx', hxx'⟩
    rw [hφ_inj hxx'.symm]
    exact hcomap hx'
  refine ⟨?_, hcodisj⟩
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxM, hxP⟩
  apply P.B_restrict_𝔭_nondeg.1 x
  intro z
  have hz : z ∈ P.𝔭Minus ⊔ P.𝔭Plus := hcodisj.eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  change P.B x.1 (u.1 + v.1) = 0
  rw [map_add, P.B_eq_zero_on_𝔭Minus hxM hu, P.B_eq_zero_on_𝔭Plus hxP hv, add_zero]

private noncomputable def 𝔭PairingEquiv : P.𝔭Plus ≃ₗ[ℂ] Module.Dual ℂ P.𝔭Minus :=
  let toFun : P.𝔭Plus →ₗ[ℂ] Module.Dual ℂ P.𝔭Minus :=
    { toFun := fun y ↦
        { toFun := fun x ↦ QuadraticMap.polar P.𝔭QuadraticForm x.1 y.1
          map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, QuadraticMap.polar_add_left]
          map_smul' := fun _ _ ↦ by
            simp only [SetLike.val_smul, QuadraticMap.polar_smul_left, smul_eq_mul,
              RingHom.id_apply] }
      map_add' := fun _ _ ↦ by
        ext x; simp only [Submodule.coe_add, QuadraticMap.polar_add_right, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by
        ext x; simp only [SetLike.val_smul, QuadraticMap.polar_smul_right, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hsepL : ∀ x : P.𝔭Minus, (∀ y : P.𝔭Plus, QuadraticMap.polar P.𝔭QuadraticForm x.1 y.1 = 0) →
      x = 0 := by
    intro x hx; apply Subtype.ext
    suffices hB : ∀ z : P.𝔭, P.B x.1.1 z.1 = 0 from P.B_restrict_𝔭_nondeg.1 x.1 fun z ↦ hB z
    intro z
    have hz_mem : z ∈ P.𝔭Minus ⊔ P.𝔭Plus := P.isCompl_𝔭Minus_𝔭Plus.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_mem
    change P.B x.1.1 (u.1 + v.1) = 0
    rw [map_add, P.B_eq_zero_on_𝔭Minus x.2 hu, zero_add]
    have hv0 := hx ⟨v, hv⟩; rw [P.polar_𝔭QuadraticForm] at hv0
    exact (mul_eq_zero.mp hv0).resolve_left (by norm_num)
  have hsepR : ∀ y : P.𝔭Plus, (∀ x : P.𝔭Minus, QuadraticMap.polar P.𝔭QuadraticForm x.1 y.1 = 0) →
      y = 0 := by
    intro y hy; apply Subtype.ext
    suffices hB : ∀ z : P.𝔭, P.B y.1.1 z.1 = 0 from P.B_restrict_𝔭_nondeg.1 y.1 fun z ↦ hB z
    intro z
    have hz_mem : z ∈ P.𝔭Minus ⊔ P.𝔭Plus := P.isCompl_𝔭Minus_𝔭Plus.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_mem
    change P.B y.1.1 (u.1 + v.1) = 0
    rw [map_add, P.B_eq_zero_on_𝔭Plus y.2 hv, add_zero, P.B_symm.eq]
    have hu0 := hy ⟨u, hu⟩; rw [P.polar_𝔭QuadraticForm] at hu0
    exact (mul_eq_zero.mp hu0).resolve_left (by norm_num)
  have hinj : Function.Injective toFun := (injective_iff_map_eq_zero toFun).mpr fun y hy ↦
    hsepR y fun x ↦ LinearMap.congr_fun hy x
  let toFunLeft : P.𝔭Minus →ₗ[ℂ] Module.Dual ℂ P.𝔭Plus :=
    { toFun := fun x ↦
        { toFun := fun y ↦ QuadraticMap.polar P.𝔭QuadraticForm x.1 y.1
          map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, QuadraticMap.polar_add_right]
          map_smul' := fun _ _ ↦ by
            simp only [SetLike.val_smul, QuadraticMap.polar_smul_right, smul_eq_mul,
              RingHom.id_apply] }
      map_add' := fun _ _ ↦ by
        ext y; simp only [Submodule.coe_add, QuadraticMap.polar_add_left, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by
        ext y; simp only [SetLike.val_smul, QuadraticMap.polar_smul_left, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hinjL : Function.Injective toFunLeft := (injective_iff_map_eq_zero toFunLeft).mpr fun x hx ↦
    hsepL x fun y ↦ LinearMap.congr_fun hx y
  have hle1 : Module.finrank ℂ P.𝔭Plus ≤ Module.finrank ℂ P.𝔭Minus := by
    calc Module.finrank ℂ P.𝔭Plus
        ≤ Module.finrank ℂ (Module.Dual ℂ P.𝔭Minus) := toFun.finrank_le_finrank_of_injective hinj
      _ = Module.finrank ℂ P.𝔭Minus := Subspace.dual_finrank_eq
  have hle2 : Module.finrank ℂ P.𝔭Minus ≤ Module.finrank ℂ P.𝔭Plus := by
    calc Module.finrank ℂ P.𝔭Minus
        ≤ Module.finrank ℂ (Module.Dual ℂ P.𝔭Plus) :=
          toFunLeft.finrank_le_finrank_of_injective hinjL
      _ = Module.finrank ℂ P.𝔭Plus := Subspace.dual_finrank_eq
  have hfin : Module.finrank ℂ P.𝔭Plus = Module.finrank ℂ (Module.Dual ℂ P.𝔭Minus) := by
    rw [Subspace.dual_finrank_eq]; exact le_antisymm hle1 hle2
  LinearEquiv.ofBijective toFun
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Spin polarization `P.𝔭 = P.𝔭Minus ⊕ P.𝔭Plus` with `W = P.𝔭Minus` (creation) and
`W' = P.𝔭Plus` (annihilation). -/
noncomputable def equalRankPolarization : TauCeti.SpinPolarizationData P.𝔭QuadraticForm where
  W := P.𝔭Minus
  W' := P.𝔭Plus
  line := ⊥
  decompositionEquiv :=
    { toFun := fun x ↦ x.1.1.1 + x.1.2.1 + x.2.1
      invFun := fun y ↦ ((Submodule.prodEquivOfIsCompl P.𝔭Minus P.𝔭Plus
        P.isCompl_𝔭Minus_𝔭Plus).symm y, 0)
      left_inv := fun ⟨⟨x, y⟩, z⟩ ↦ by
        have hz : z = 0 := Subsingleton.elim z 0; subst hz
        simp only [ZeroMemClass.coe_zero, add_zero]
        have heq : (Submodule.prodEquivOfIsCompl P.𝔭Minus P.𝔭Plus P.isCompl_𝔭Minus_𝔭Plus).symm
            ((x : P.𝔭) + y) = (x, y) :=
          (Submodule.prodEquivOfIsCompl P.𝔭Minus P.𝔭Plus P.isCompl_𝔭Minus_𝔭Plus).symm_apply_eq.mpr
            rfl
        exact Prod.ext heq rfl
      right_inv := fun y ↦ by
        simp only [ZeroMemClass.coe_zero, add_zero]
        exact (Submodule.prodEquivOfIsCompl P.𝔭Minus P.𝔭Plus
          P.isCompl_𝔭Minus_𝔭Plus).apply_symm_apply y
      map_add' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  decompositionEquiv_apply _ := rfl
  isotropic_W := P.𝔭QuadraticForm_eq_zero_on_𝔭Minus
  isotropic_W' := P.𝔭QuadraticForm_eq_zero_on_𝔭Plus
  pairingEquiv := P.𝔭PairingEquiv
  pairingEquiv_apply _ _ := rfl
  pairing_separatingLeft x hx := by
    apply Subtype.ext
    suffices hB : ∀ z : P.𝔭, P.B x.1.1 z.1 = 0 from P.B_restrict_𝔭_nondeg.1 x.1 fun z ↦ hB z
    intro z
    have hz_mem : z ∈ P.𝔭Minus ⊔ P.𝔭Plus := P.isCompl_𝔭Minus_𝔭Plus.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_mem
    change P.B x.1.1 (u.1 + v.1) = 0
    rw [map_add, P.B_eq_zero_on_𝔭Minus x.2 hu, zero_add]
    have hv0 := hx ⟨v, hv⟩; rw [P.polar_𝔭QuadraticForm] at hv0
    exact (mul_eq_zero.mp hv0).resolve_left (by norm_num)
  lineCoordinate := 0
  lineCoordinate_injective a b _ := Subsingleton.elim a b
  lineCoordinate_sq z := by have hz : z = 0 := Subsingleton.elim z 0; subst hz; simp
  line_orthogonal_W z _ := by have hz : z = 0 := Subsingleton.elim z 0; subst hz; simp
  line_orthogonal_W' z _ := by have hz : z = 0 := Subsingleton.elim z 0; subst hz; simp

@[simp] theorem equalRankPolarization_W : P.equalRankPolarization.W = P.𝔭Minus := by
  unfold equalRankPolarization; rfl

@[simp] theorem equalRankPolarization_W' : P.equalRankPolarization.W' = P.𝔭Plus := by
  unfold equalRankPolarization; rfl

@[simp] theorem equalRankPolarization_line : P.equalRankPolarization.line = ⊥ := by
  unfold equalRankPolarization; rfl

/-- The Fock spin module `S = ⋀ P.𝔭Minus` for `Cl(P.𝔭)`. -/
abbrev SpinModule : Type _ :=
  ExteriorAlgebra ℂ P.equalRankPolarization.W

/-- Even-dimensional Clifford algebra structure isomorphism `Cl(P.𝔭) ≃ₐ[ℂ] End_ℂ(S)`. -/
noncomputable def cliffordEquivEndSpin :
    CliffordAlgebra P.𝔭QuadraticForm ≃ₐ[ℂ] Module.End ℂ P.SpinModule :=
  P.equalRankPolarization.cliffordEquivEnd
    (P.equalRankPolarization.even_finrank_of_line_eq_bot P.equalRankPolarization_line)

@[simp] theorem cliffordEquivEndSpin_apply (c : CliffordAlgebra P.𝔭QuadraticForm) :
    P.cliffordEquivEndSpin c = TauCeti.spinAction P.𝔭QuadraticForm P.equalRankPolarization c := by
  unfold cliffordEquivEndSpin
  exact P.equalRankPolarization.cliffordEquivEnd_apply _ c

/-! ### Normalized Root-Vector Bases of `𝔭Minus` and `𝔭Plus` -/

/-- Chosen normalized `sl₂`-system of root vectors on `(𝔤_ss, 𝔱_ss)`. -/
noncomputable def sl2System : Weight ℂ P.𝔱ss (𝔤ss 𝔤) → 𝔤ss 𝔤 :=
  Classical.choose (TauCeti.exists_isSl2System ℂ P.𝔱ss (L := 𝔤ss 𝔤))

lemma isSl2System_sl2System : TauCeti.IsSl2System P.sl2System :=
  Classical.choose_spec (TauCeti.exists_isSl2System ℂ P.𝔱ss (L := 𝔤ss 𝔤))

/-- Root vector `x_{-β} ∈ P.𝔭Minus` for a noncompact positive root `β`. -/
noncomputable def minusVec (j : P.noncompactPosRoots) : P.𝔭Minus :=
  ⟨P.rootSpaceTo𝔭 ((P.isNoncompactRoot_neg_iff j.1.1).mpr (P.mem_noncompactPosRoots.mp j.2).2)
      ⟨P.sl2System (-j.1.1), P.isSl2System_sl2System.mem_rootSpace (-j.1.1)⟩,
    Submodule.mem_iSup_of_mem j <| P.isSl2System_sl2System.mem_rootSpace (-j.1.1)⟩

/-- Root vector `x_β ∈ P.𝔭Plus` for a noncompact positive root `β`. -/
noncomputable def plusVec (j : P.noncompactPosRoots) : P.𝔭Plus :=
  ⟨P.rootSpaceTo𝔭 (P.mem_noncompactPosRoots.mp j.2).2
      ⟨P.sl2System j.1.1, P.isSl2System_sl2System.mem_rootSpace j.1.1⟩,
    Submodule.mem_iSup_of_mem j <| P.isSl2System_sl2System.mem_rootSpace j.1.1⟩

lemma coe_minusVec (j : P.noncompactPosRoots) :
    ((P.minusVec j : P.𝔭) : 𝔤) = (P.sl2System (-j.1.1) : 𝔤ss 𝔤).1 := by
  unfold minusVec; rfl

lemma coe_plusVec (j : P.noncompactPosRoots) :
    ((P.plusVec j : P.𝔭) : 𝔤) = (P.sl2System j.1.1 : 𝔤ss 𝔤).1 := by
  unfold plusVec; rfl

private lemma B_minusVec_plusVec_of_ne {i j : P.noncompactPosRoots} (hij : i ≠ j) :
    P.B (P.minusVec i : P.𝔭).1 (P.plusVec j : P.𝔭).1 = 0 := by
  refine P.B_eq_zero_of_mem_rootSpace ?_
    (P.isSl2System_sl2System.mem_rootSpace (-i.1.1))
    (P.isSl2System_sl2System.mem_rootSpace j.1.1)
  intro h0; apply hij; apply Subtype.ext; apply Subtype.ext; ext t
  have := congrFun h0 t; change (-i.1.1 t) + j.1.1 t = 0 at this
  have heq : i.1.1 t = j.1.1 t := by linear_combination -this
  exact heq

private lemma B_minusVec_plusVec_ne_zero (j : P.noncompactPosRoots) :
    P.B (P.minusVec j : P.𝔭).1 (P.plusVec j : P.𝔭).1 ≠ 0 := by
  intro h0
  have hj_nz : (-j.1.1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤)).IsNonZero := fun h ↦
    P.𝔱ss.isNonZero_coe_root j.1 (funext fun t ↦ neg_eq_zero.mp (congrFun h.eq t))
  have hne : (P.minusVec j : P.𝔭) ≠ 0 := fun hz ↦
    P.isSl2System_sl2System.ne_zero _ hj_nz (Subtype.ext (by
      have hval : ((P.minusVec j : P.𝔭) : 𝔤) = 0 := congrArg (fun p : P.𝔭 ↦ (p : 𝔤)) hz
      rw [P.coe_minusVec] at hval; exact hval))
  apply hne
  apply P.B_restrict_𝔭_nondeg.1 (P.minusVec j : P.𝔭)
  intro z
  have hz_mem : z ∈ P.𝔭Minus ⊔ P.𝔭Plus := P.isCompl_𝔭Minus_𝔭Plus.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_mem
  change P.B (P.minusVec j : P.𝔭).1 (u.1 + v.1) = 0
  rw [map_add, P.B_eq_zero_on_𝔭Minus (P.minusVec j).2 hu, zero_add]
  suffices hv0 : ∀ w : P.𝔭, w ∈ P.𝔭Plus → P.B (P.minusVec j : P.𝔭).1 w.1 = 0 from hv0 v hv
  intro w hw
  unfold 𝔭Plus at hw
  induction hw using Submodule.iSup_induction' with
  | mem k w' hw' =>
    by_cases hkj : k = j
    · subst k
      have hspan := P.isSl2System_sl2System.toSubmodule_rootSpace_eq_span _
        (P.𝔱ss.isNonZero_coe_root j.1)
      have hw'' : P.𝔭To𝔤ss w' ∈ (rootSpace P.𝔱ss j.1.1).toSubmodule := hw'
      rw [hspan, Submodule.mem_span_singleton] at hw''
      obtain ⟨r, hr⟩ := hw''
      have hr' : (P.𝔭To𝔤ss w').1 = r • (P.sl2System j.1.1 : 𝔤ss 𝔤).1 :=
        (congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) hr).symm
      change P.B _ (P.𝔭To𝔤ss w').1 = 0
      rw [hr', map_smul, ← P.coe_plusVec j, h0, smul_zero]
    · refine P.B_eq_zero_of_mem_rootSpace ?_
        (P.isSl2System_sl2System.mem_rootSpace (-j.1.1)) hw'
      intro hsum; apply hkj; apply Subtype.ext; ext t
      have := congrFun hsum t; change (-j.1.1 t) + k.1.1 t = 0 at this
      have heq : k.1.1 t = j.1.1 t := by linear_combination this
      exact heq
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [Submodule.coe_add, map_add, ih1, ih2, add_zero]

/-- Normalized dual root vector in `P.𝔭Plus` paired with `minusVec j` to `1`. -/
noncomputable def plusDualVec (j : P.noncompactPosRoots) : P.𝔭Plus :=
  (P.B (P.minusVec j : P.𝔭).1 (P.plusVec j : P.𝔭).1)⁻¹ • P.plusVec j

lemma coe_plusDualVec (j : P.noncompactPosRoots) :
    ((P.plusDualVec j : P.𝔭) : 𝔤) =
      (P.B (P.minusVec j : P.𝔭).1 (P.plusVec j : P.𝔭).1)⁻¹ • (P.sl2System j.1.1 : 𝔤ss 𝔤).1 := by
  unfold plusDualVec; rw [SetLike.val_smul, SetLike.val_smul, coe_plusVec]

lemma B_minusVec_plusDualVec [DecidableEq P.noncompactPosRoots]
    (i j : P.noncompactPosRoots) :
    P.B (P.minusVec i : P.𝔭).1 (P.plusDualVec j : P.𝔭).1 = if i = j then 1 else 0 := by
  dsimp [plusDualVec]; simp only [map_smul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (P.B_minusVec_plusVec_ne_zero i)]
  · simp [hij, P.B_minusVec_plusVec_of_ne hij]

/-- Root-vector basis of `P.𝔭Minus` indexed by `P.noncompactPosRoots`. -/
noncomputable def 𝔭MinusBasis : Module.Basis P.noncompactPosRoots ℂ P.𝔭Minus :=
  Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      classical
      have h0 : P.B (∑ j, c j • (P.minusVec j : P.𝔭).1) (P.plusDualVec i : P.𝔭).1 = 0 := by
        have hsum : (∑ j, c j • (P.minusVec j : P.𝔭).1 : 𝔤) = 0 := by
          have := congrArg (fun x : P.𝔭Minus ↦ (x.1 : 𝔤)) hc
          simpa using this
        rw [hsum, map_zero, LinearMap.zero_apply]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        P.B_minusVec_plusDualVec] at h0
      simpa using h0)
    (by
      intro x _
      suffices hmap : x.1 ∈ (Submodule.span ℂ (Set.range P.minusVec)).map P.𝔭Minus.subtype by
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmap
        exact (Subtype.ext hyx).symm ▸ hy
      have hx : x.1 ∈ P.𝔭Minus := x.2
      unfold 𝔭Minus at hx
      have hle : (⨆ j : P.noncompactPosRoots,
          (rootSpace P.𝔱ss (-j.1.1)).toSubmodule.comap P.𝔭To𝔤ss) ≤
          (Submodule.span ℂ (Set.range P.minusVec)).map P.𝔭Minus.subtype := by
        refine iSup_le fun j y hy ↦ ?_
        have hnz : (-j.1.1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤)).IsNonZero := fun h0 ↦
          P.𝔱ss.isNonZero_coe_root j.1 (funext fun t ↦ neg_eq_zero.mp (congrFun h0.eq t))
        have hspan := P.isSl2System_sl2System.toSubmodule_rootSpace_eq_span _ hnz
        have hy' : P.𝔭To𝔤ss y ∈
            (rootSpace P.𝔱ss ((-j.1.1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) : P.𝔱ss → ℂ)).toSubmodule := hy
        rw [hspan, Submodule.mem_span_singleton] at hy'
        obtain ⟨r, hr⟩ := hy'
        refine Submodule.mem_map.mpr ⟨r • P.minusVec j,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
        apply Subtype.ext
        have hval := congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) hr
        change r • (P.minusVec j : P.𝔭).1 = y.1
        rw [P.coe_minusVec j]
        exact (by simpa using hval : r • (P.sl2System (-↑↑j) : 𝔤) = (P.𝔭To𝔤ss y : 𝔤))
      exact hle hx)

@[simp] theorem 𝔭MinusBasis_apply (j : P.noncompactPosRoots) :
    P.𝔭MinusBasis j = P.minusVec j := by
  simp [𝔭MinusBasis]

/-- Root-vector basis of `P.𝔭Plus` dual to `𝔭MinusBasis` under `P.B`. -/
noncomputable def 𝔭PlusDualBasis : Module.Basis P.noncompactPosRoots ℂ P.𝔭Plus :=
  Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      classical
      have h0 : P.B (P.minusVec i : P.𝔭).1 (∑ j, c j • (P.plusDualVec j : P.𝔭).1) = 0 := by
        have hsum : (∑ j, c j • (P.plusDualVec j : P.𝔭).1 : 𝔤) = 0 := by
          have := congrArg (fun x : P.𝔭Plus ↦ (x.1 : 𝔤)) hc
          simpa using this
        rw [hsum, map_zero]
      simp only [map_sum, map_smul, smul_eq_mul, P.B_minusVec_plusDualVec] at h0
      simpa using h0)
    (by
      intro x _
      suffices hmap : x.1 ∈ (Submodule.span ℂ (Set.range P.plusDualVec)).map P.𝔭Plus.subtype by
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmap
        exact (Subtype.ext hyx).symm ▸ hy
      have hx : x.1 ∈ P.𝔭Plus := x.2
      unfold 𝔭Plus at hx
      have hle : (⨆ j : P.noncompactPosRoots,
          (rootSpace P.𝔱ss j.1.1).toSubmodule.comap P.𝔭To𝔤ss) ≤
          (Submodule.span ℂ (Set.range P.plusDualVec)).map P.𝔭Plus.subtype := by
        refine iSup_le fun j y hy ↦ ?_
        have hspan := P.isSl2System_sl2System.toSubmodule_rootSpace_eq_span _
          (P.𝔱ss.isNonZero_coe_root j.1)
        have hy' : P.𝔭To𝔤ss y ∈ (rootSpace P.𝔱ss j.1.1).toSubmodule := hy
        rw [hspan, Submodule.mem_span_singleton] at hy'
        obtain ⟨r, hr⟩ := hy'
        let s := P.B (P.minusVec j : P.𝔭).1 (P.plusVec j : P.𝔭).1
        refine Submodule.mem_map.mpr ⟨(r * s) • P.plusDualVec j,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
        apply Subtype.ext
        change (r * s) • (s⁻¹ • (P.plusVec j : P.𝔭).1) = y.1
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (P.B_minusVec_plusVec_ne_zero j), mul_one,
          P.coe_plusVec j]
        have hval := congrArg (fun u : 𝔤ss 𝔤 ↦ (u : 𝔤)) hr
        exact (by simpa using hval : r • (P.sl2System ↑↑j : 𝔤) = (P.𝔭To𝔤ss y : 𝔤))
      exact hle hx)

@[simp] theorem 𝔭PlusDualBasis_apply (j : P.noncompactPosRoots) :
    P.𝔭PlusDualBasis j = P.plusDualVec j := by
  simp [𝔭PlusDualBasis]

private lemma finrank_𝔭Minus_eq :
    Module.finrank ℂ P.𝔭Minus = P.noncompactPosRoots.card := by
  rw [Module.finrank_eq_card_basis P.𝔭MinusBasis, Fintype.card_coe]

@[simp] theorem finrank_spinModule :
    Module.finrank ℂ P.SpinModule = 2 ^ P.noncompactPosRoots.card := by
  rw [TauCeti.ExteriorAlgebra.finrank_eq_two_pow, P.equalRankPolarization_W, P.finrank_𝔭Minus_eq]

/-- Root-vector basis `(𝔭MinusBasis, 𝔭PlusDualBasis)` of `P.𝔭`. -/
noncomputable def 𝔭RootBasis :
    Module.Basis (P.noncompactPosRoots ⊕ P.noncompactPosRoots) ℂ P.𝔭 :=
  (P.𝔭MinusBasis.prod P.𝔭PlusDualBasis).map
    (Submodule.prodEquivOfIsCompl P.𝔭Minus P.𝔭Plus P.isCompl_𝔭Minus_𝔭Plus)

/-- `P.B`-dual root-vector basis of `P.𝔭`. -/
noncomputable def 𝔭RootDualBasis :
    Module.Basis (P.noncompactPosRoots ⊕ P.noncompactPosRoots) ℂ P.𝔭 :=
  (P.𝔭PlusDualBasis.prod P.𝔭MinusBasis).map
    ((LinearEquiv.prodComm ℂ P.𝔭Plus P.𝔭Minus).trans
      (Submodule.prodEquivOfIsCompl P.𝔭Minus P.𝔭Plus P.isCompl_𝔭Minus_𝔭Plus))

@[simp] lemma 𝔭RootBasis_inl (i : P.noncompactPosRoots) :
    P.𝔭RootBasis (Sum.inl i) = (P.minusVec i : P.𝔭) := by simp [𝔭RootBasis]

@[simp] lemma 𝔭RootBasis_inr (i : P.noncompactPosRoots) :
    P.𝔭RootBasis (Sum.inr i) = (P.plusDualVec i : P.𝔭) := by simp [𝔭RootBasis]

@[simp] lemma 𝔭RootDualBasis_inl (i : P.noncompactPosRoots) :
    P.𝔭RootDualBasis (Sum.inl i) = (P.plusDualVec i : P.𝔭) := by simp [𝔭RootDualBasis]

@[simp] lemma 𝔭RootDualBasis_inr (i : P.noncompactPosRoots) :
    P.𝔭RootDualBasis (Sum.inr i) = (P.minusVec i : P.𝔭) := by simp [𝔭RootDualBasis]

lemma B_𝔭RootBasis_𝔭RootDualBasis [DecidableEq P.noncompactPosRoots]
    (i j : P.noncompactPosRoots ⊕ P.noncompactPosRoots) :
    P.B (P.𝔭RootBasis i).1 (P.𝔭RootDualBasis j).1 = if i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simp [Sum.inl.injEq, P.B_minusVec_plusDualVec i j]
  · simp [P.B_eq_zero_on_𝔭Minus (P.minusVec i).2 (P.minusVec j).2]
  · simp [P.B_eq_zero_on_𝔭Plus (P.plusDualVec i).2 (P.plusDualVec j).2]
  · simp only [𝔭RootBasis_inr, 𝔭RootDualBasis_inr, Sum.inr.injEq]
    rw [P.B_symm.eq, P.B_minusVec_plusDualVec j i]
    simp [eq_comm]

/-! ### Enveloping Algebra Homomorphism `α : U(𝔨) →ₐ[ℂ] Cl(𝔭)` and Invariants -/

/-- Isotropy adjoint action `P.𝔨 →ₗ⁅ℂ⁆ 𝔰𝔬(P.𝔭)` of `𝔨` on `(𝔭, Q)`. -/
noncomputable def 𝔭Ad :
    P.𝔨 →ₗ⁅ℂ⁆ skewAdjointLieSubalgebra (QuadraticMap.polarBilin P.𝔭QuadraticForm) where
  toFun X :=
    ⟨{ toFun := fun Y ↦ ⟨⁅(X : 𝔤), (Y : 𝔤)⁆, P.isSymmetricDecomposition.lie_mem_right X.2 Y.2⟩
       map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
       map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _) }, by
      change _ ∈ LinearMap.skewAdjointSubmodule _
      rw [LinearMap.mem_skewAdjointSubmodule]
      intro Y Z
      change QuadraticMap.polarBilin P.𝔭QuadraticForm
          ⟨⁅(X : 𝔤), (Y : 𝔤)⁆, P.isSymmetricDecomposition.lie_mem_right X.2 Y.2⟩ Z =
        QuadraticMap.polarBilin P.𝔭QuadraticForm Y
          (-⟨⁅(X : 𝔤), (Z : 𝔤)⁆, P.isSymmetricDecomposition.lie_mem_right X.2 Z.2⟩)
      rw [P.polarBilin_𝔭QuadraticForm, map_neg, P.polarBilin_𝔭QuadraticForm, P.B_lieInv]
      ring⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext (add_lie _ _ _)
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext (smul_lie _ _ _)
  map_lie' {X₁ X₂} := Subtype.ext <| LinearMap.ext fun Y ↦ Subtype.ext <| by
    change ⁅⁅(X₁ : 𝔤), (X₂ : 𝔤)⁆, (Y : 𝔤)⁆ =
      ⁅(X₁ : 𝔤), ⁅(X₂ : 𝔤), (Y : 𝔤)⁆⁆ - ⁅(X₂ : 𝔤), ⁅(X₁ : 𝔤), (Y : 𝔤)⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]

@[simp] theorem coe_𝔭Ad_apply (X : P.𝔨) (Y : P.𝔭) :
    (((P.𝔭Ad X : Module.End ℂ P.𝔭) Y : P.𝔭) : 𝔤) = ⁅(X : 𝔤), (Y : 𝔤)⁆ := by
  unfold 𝔭Ad; rfl

/-- Lie algebra homomorphism `α : P.𝔨 →ₗ⁅ℂ⁆ Cl(P.𝔭)` lifting `ad_X|_𝔭`. -/
noncomputable def alphaLie : P.𝔨 →ₗ⁅ℂ⁆ CliffordAlgebra P.𝔭QuadraticForm :=
  CliffordAlgebra.quadraticLift P.𝔭QuadraticForm P.𝔭QuadraticForm_nondegenerate P.𝔭Ad

@[simp, grind =] theorem alphaLie_lie_ι (X : P.𝔨) (Y : P.𝔭) :
    ⁅P.alphaLie X, ι P.𝔭QuadraticForm Y⁆ =
      ι P.𝔭QuadraticForm ((P.𝔭Ad X : Module.End ℂ P.𝔭) Y) := by
  unfold alphaLie
  exact CliffordAlgebra.quadraticLift_lie_ι P.𝔭QuadraticForm
    P.𝔭QuadraticForm_nondegenerate P.𝔭Ad X Y

theorem alphaLie_mem_quadraticLieSubalgebra (X : P.𝔨) :
    P.alphaLie X ∈ quadraticLieSubalgebra P.𝔭QuadraticForm := by
  unfold alphaLie
  exact CliffordAlgebra.quadraticLift_mem_quadraticLieSubalgebra P.𝔭QuadraticForm
    P.𝔭QuadraticForm_nondegenerate P.𝔭Ad X

/-- Universal enveloping algebra homomorphism `α : U(P.𝔨) →ₐ[ℂ] Cl(P.𝔭)`. -/
noncomputable def alphaAlg :
    UniversalEnvelopingAlgebra ℂ P.𝔨 →ₐ[ℂ] CliffordAlgebra P.𝔭QuadraticForm :=
  UniversalEnvelopingAlgebra.lift ℂ P.alphaLie

@[grind =] theorem alphaAlg_ι (X : P.𝔨) :
    P.alphaAlg (UniversalEnvelopingAlgebra.ι ℂ X) = P.alphaLie X := by
  unfold alphaAlg
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ P.alphaLie X

private theorem trace_𝔭Ad_eq_zero (X : P.𝔨) :
    LinearMap.trace ℂ P.𝔭 (P.𝔭Ad X : Module.End ℂ P.𝔭) = 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ P.𝔭RootBasis, Matrix.trace]
  have hdiag (i : P.noncompactPosRoots ⊕ P.noncompactPosRoots) :
      LinearMap.toMatrix P.𝔭RootBasis P.𝔭RootBasis
          (P.𝔭Ad X : Module.End ℂ P.𝔭) i i =
        P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (P.𝔭RootBasis i) : P.𝔭) : 𝔤)
          (P.𝔭RootDualBasis i : P.𝔭).1 := by
    rw [LinearMap.toMatrix_apply]
    have hrep := (P.𝔭RootBasis.sum_repr ((P.𝔭Ad X : Module.End ℂ P.𝔭) (P.𝔭RootBasis i))).symm
    have hB := congrArg (fun y : P.𝔭 ↦ P.B y.1 (P.𝔭RootDualBasis i : P.𝔭).1) hrep
    rw [Submodule.coe_sum, map_sum] at hB
    simp only [SetLike.val_smul, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      P.B_𝔭RootBasis_𝔭RootDualBasis] at hB
    simp at hB
    exact hB.symm
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Fintype.sum_sum_type]
  have hswap : ∑ j : P.noncompactPosRoots,
      P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (P.𝔭RootBasis (Sum.inr j)) : P.𝔭) : 𝔤)
        (P.𝔭RootDualBasis (Sum.inr j) : P.𝔭).1 =
      -∑ j : P.noncompactPosRoots,
        P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (P.𝔭RootBasis (Sum.inl j)) : P.𝔭) : 𝔤)
          (P.𝔭RootDualBasis (Sum.inl j) : P.𝔭).1 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (P.𝔭RootBasis (Sum.inr j) : P.𝔭) = (P.𝔭RootDualBasis (Sum.inl j) : P.𝔭) := by
      simp [𝔭RootBasis, 𝔭RootDualBasis]
    have h2 : (P.𝔭RootDualBasis (Sum.inr j) : P.𝔭) = (P.𝔭RootBasis (Sum.inl j) : P.𝔭) := by
      simp [𝔭RootBasis, 𝔭RootDualBasis]
    rw [h1, h2, P.coe_𝔭Ad_apply, P.coe_𝔭Ad_apply, P.B_lieInv, P.B_symm.eq]
  rw [hswap, add_neg_cancel]

/-- Dual-basis formula `α(X) = (1 / 4) ∑ᵢ ι([X, bᵢ]) ι(dᵢ)` for any `B`-dual bases `(b, d)`
of `P.𝔭`. -/
theorem alphaLie_eq_quarter_sum_mul_dualBasis {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b d : Module.Basis ι' ℂ P.𝔭)
    (hbd : ∀ i j : ι', P.B (b i).1 (d j).1 = if i = j then 1 else 0)
    (X : P.𝔨) :
    P.alphaLie X =
      (1 / 4 : ℂ) • ∑ i : ι',
        ι P.𝔭QuadraticForm ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) * ι P.𝔭QuadraticForm (d i) := by
  let Q := P.𝔭QuadraticForm
  have hrepr_b (Y : P.𝔭) (i : ι') : P.B Y.1 (d i).1 = b.repr Y i := by
    conv_lhs => rw [← b.sum_repr Y]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, hbd, smul_eq_mul, mul_ite, mul_one, mul_zero]; simp
  have hrepr_d (Y : P.𝔭) (i : ι') : P.B (b i).1 Y.1 = d.repr Y i := by
    conv_lhs => rw [← d.sum_repr Y]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, hbd, smul_eq_mul,
      mul_ite, mul_one, mul_zero]; simp
  have htr : ∑ i : ι', P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i) : P.𝔭).1) (d i).1 = 0 := by
    have h1 : ∑ i : ι', P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i) : P.𝔭).1) (d i).1 =
        LinearMap.trace ℂ P.𝔭 (P.𝔭Ad X : Module.End ℂ P.𝔭) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr_b]
    exact h1.trans (P.trace_𝔭Ad_eq_zero X)
  have hbiv : ∑ i : ι', ι Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) * ι Q (d i) =
      ∑ i : ι', bivector Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) (d i) := by
    have hstep (i : ι') : ι Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) * ι Q (d i) =
        bivector Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) (d i) +
          (⅟(2 : ℂ)) • algebraMap ℂ (CliffordAlgebra Q)
            (2 * P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i) : P.𝔭).1) (d i).1) := by
      rw [ι_mul_ι_eq_bivector_add, P.polar_𝔭QuadraticForm]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [← Finset.smul_sum, ← map_sum, ← Finset.mul_sum, htr, mul_zero, map_zero,
      smul_zero, add_zero]
  rw [hbiv]
  let rhs : quadraticLieSubalgebra Q :=
    ⟨(1 / 4 : ℂ) • ∑ i : ι', bivector Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) (d i),
      (quadraticLieSubalgebra Q).smul_mem _ <|
        (quadraticLieSubalgebra Q).sum_mem fun i _ ↦ bivector_mem_quadraticLieSubalgebra Q _ _⟩
  have hext : (⟨P.alphaLie X, P.alphaLie_mem_quadraticLieSubalgebra X⟩ :
      quadraticLieSubalgebra Q) = rhs := by
    apply quadraticLieSubalgebra_ext Q P.𝔭QuadraticForm_nondegenerate; intro Y
    change ⁅P.alphaLie X, ι Q Y⁆ =
      ⁅(1 / 4 : ℂ) • ∑ i : ι', bivector Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) (d i), ι Q Y⁆
    rw [P.alphaLie_lie_ι, smul_lie, sum_lie]
    have hbiv_lie (i : ι') : ⁅bivector Q ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) (d i), ι Q Y⁆ =
        ι Q ((2 * P.B (d i).1 Y.1) • ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) -
          (2 * P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i) : P.𝔭).1) Y.1) • d i) := by
      rw [bivector_lie_ι, P.polar_𝔭QuadraticForm, P.polar_𝔭QuadraticForm]
    simp_rw [hbiv_lie]; rw [← map_sum, ← map_smul]; congr 1
    have hsum1 : ∑ i : ι', (2 * P.B (d i).1 Y.1) • ((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i)) =
        (2 : ℂ) • ((P.𝔭Ad X : Module.End ℂ P.𝔭) Y) := by
      simp_rw [fun i ↦ P.B_symm.eq (d i).1 Y.1, hrepr_b Y, mul_smul, ← Finset.smul_sum]
      congr 1
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
    have hsum2 : ∑ i : ι',
        (2 * P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i) : P.𝔭).1) Y.1) • d i =
        -((2 : ℂ) • ((P.𝔭Ad X : Module.End ℂ P.𝔭) Y)) := by
      have hterm : ∀ i : ι',
          (2 * P.B (((P.𝔭Ad X : Module.End ℂ P.𝔭) (b i) : P.𝔭).1) Y.1) • d i =
          -((2 : ℂ) • (d.repr ((P.𝔭Ad X : Module.End ℂ P.𝔭) Y) i • d i)) := fun i ↦ by
        rw [P.coe_𝔭Ad_apply, P.B_lieInv, P.B_symm.eq (b i).1 _, ← P.coe_𝔭Ad_apply X Y,
          P.B_symm.eq _ (b i).1, hrepr_d ((P.𝔭Ad X : Module.End ℂ P.𝔭) Y) i]
        rw [← mul_smul (2 : ℂ) (d.repr ((P.𝔭Ad X : Module.End ℂ P.𝔭) Y) i) (d i), ← neg_smul]
        congr 1; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum, d.sum_repr]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hsum1, hsum2, neg_neg, ← add_smul, smul_smul]
    have hnum : (1 / 4 : ℂ) * ((2 : ℂ) + 2) = 1 := by norm_num
    rw [hnum, one_smul]
  exact congrArg Subtype.val hext

/-- Every `α(X)` (`X ∈ P.𝔨`) has Clifford filtration degree at most `2`. -/
theorem alphaLie_mem_filtration_two (X : P.𝔨) :
    P.alphaLie X ∈ CliffordAlgebra.filtration P.𝔭QuadraticForm 2 := by
  classical
  rw [P.alphaLie_eq_quarter_sum_mul_dualBasis P.𝔭RootBasis P.𝔭RootDualBasis
    P.B_𝔭RootBasis_𝔭RootDualBasis X]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
    CliffordAlgebra.mul_mem_filtration _
      (CliffordAlgebra.ι_mem_filtration_one _ _)
      (CliffordAlgebra.ι_mem_filtration_one _ _))

/-- `alphaAlg` doubles filtration degrees: `α(U_d(𝔨)) ⊆ F_{2d}(Cl(𝔭))`. -/
theorem alphaAlg_mem_filtration_two_mul {d : ℕ}
    {u : UniversalEnvelopingAlgebra ℂ P.𝔨}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ P.𝔨 d) :
    P.alphaAlg u ∈ CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * d) := by
  have hle : TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ P.𝔨 d ≤
      (CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * d)).comap P.alphaAlg.toLinearMap := by
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff]
    intro l hl; rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    suffices hword : ∀ m : List P.𝔨,
        P.alphaAlg (m.map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈
          CliffordAlgebra.filtration P.𝔭QuadraticForm (2 * m.length) from
      CliffordAlgebra.filtration_mono _ (Nat.mul_le_mul_left 2 hl) (hword l)
    intro m; induction m with
    | nil =>
      have h1 : (1 : CliffordAlgebra P.𝔭QuadraticForm) = algebraMap ℂ _ 1 := (map_one _).symm
      simp only [List.map_nil, List.prod_nil, map_one, List.length_nil, Nat.mul_zero]
      rw [h1]; exact CliffordAlgebra.algebraMap_mem_filtration _ 1 0
    | cons X m ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, alphaAlg_ι, List.length_cons,
        Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * m.length) 2]
      exact CliffordAlgebra.mul_mem_filtration _ (P.alphaLie_mem_filtration_two X) ih
  exact hle hu

/-- Subalgebra `Cl(𝔭)^𝔨 ⊆ Cl(𝔭)` of elements commuting with `α(P.𝔨)`. -/
def equalRankCliffordInvariants : Subalgebra ℂ (CliffordAlgebra P.𝔭QuadraticForm) where
  carrier := {c | ∀ X : P.𝔨, P.alphaLie X * c = c * P.alphaLie X}
  mul_mem' {a b} ha hb X := by rw [← mul_assoc, ha X, mul_assoc, hb X, ← mul_assoc]
  one_mem' X := by rw [mul_one, one_mul]
  add_mem' {a b} ha hb X := by rw [mul_add, add_mul, ha X, hb X]
  zero_mem' X := by rw [mul_zero, zero_mul]
  algebraMap_mem' r X := (Algebra.commutes r (P.alphaLie X)).symm

@[simp, grind =] theorem mem_equalRankCliffordInvariants_iff
    {c : CliffordAlgebra P.𝔭QuadraticForm} :
    c ∈ P.equalRankCliffordInvariants ↔ ∀ X : P.𝔨, P.alphaLie X * c = c * P.alphaLie X := by
  unfold equalRankCliffordInvariants; rfl

/-- Lie representation of `P.𝔨` on `P.SpinModule` via `cliffordEquivEndSpin ∘ alphaLie`. -/
noncomputable def equalRankSpinLieRep :
    P.𝔨 →ₗ⁅ℂ⁆ Module.End ℂ P.SpinModule :=
  P.cliffordEquivEndSpin.toAlgHom.toLieHom.comp P.alphaLie

noncomputable instance instLieRingModuleSpinModule :
    LieRingModule P.𝔨 P.SpinModule :=
  LieRingModule.compLieHom _ P.equalRankSpinLieRep

noncomputable instance instLieModuleSpinModule :
    LieModule ℂ P.𝔨 P.SpinModule :=
  LieModule.compLieHom _ P.equalRankSpinLieRep

@[simp, grind =] theorem lie_equalRankSpinModule_def (X : P.𝔨) (s : P.SpinModule) :
    ⁅X, s⁆ = P.cliffordEquivEndSpin (P.alphaLie X) s := by
  change P.equalRankSpinLieRep X s = P.cliffordEquivEndSpin (P.alphaLie X) s
  unfold equalRankSpinLieRep
  rfl

noncomputable instance instLieRingModule𝔨ssSpinModule :
    LieRingModule P.𝔨ss P.SpinModule :=
  LieRingModule.compLieHom P.SpinModule P.𝔨ss.incl

noncomputable instance instLieModule𝔨ssSpinModule :
    LieModule ℂ P.𝔨ss P.SpinModule :=
  LieModule.compLieHom P.SpinModule P.𝔨ss.incl

theorem lie_𝔨ss_spinModule_def (u : P.𝔨ss) (s : P.SpinModule) :
    ⁅u, s⁆ = ⁅(u : P.𝔨), s⁆ := by
  rfl

/-- Subalgebra `End_𝔨(S) ⊆ End_ℂ(S)` of `P.𝔨`-intertwining endomorphisms of `P.SpinModule`. -/
def equalRankSpinLieEnd : Subalgebra ℂ (Module.End ℂ P.SpinModule) where
  carrier := {f | ∀ (X : P.𝔨) (v : P.SpinModule), f ⁅X, v⁆ = ⁅X, f v⁆}
  mul_mem' {f g} hf hg X v := by rw [mul_apply_eq_comp, mul_apply_eq_comp, hg X v, hf X (g v)]
  one_mem' _ _ := rfl
  add_mem' {f g} hf hg X v := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf X v, hg X v, lie_add]
  zero_mem' _ _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, lie_zero]
  algebraMap_mem' _ _ _ := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, lie_smul]

@[simp, grind =] theorem mem_equalRankSpinLieEnd_iff {f : Module.End ℂ P.SpinModule} :
    f ∈ P.equalRankSpinLieEnd ↔ ∀ (X : P.𝔨) (v : P.SpinModule), f ⁅X, v⁆ = ⁅X, f v⁆ := by
  unfold equalRankSpinLieEnd; rfl

/-- Restriction of `cliffordEquivEndSpin` to `Cl(P.𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S)`. -/
noncomputable def equalRankCliffordInvariantsEquivEnd :
    P.equalRankCliffordInvariants ≃ₐ[ℂ] P.equalRankSpinLieEnd where
  toFun c :=
    ⟨P.cliffordEquivEndSpin c.1, fun X v ↦ by
      rw [lie_equalRankSpinModule_def, lie_equalRankSpinModule_def, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        (mem_equalRankCliffordInvariants_iff P).mp c.2 X]⟩
  invFun f :=
    ⟨P.cliffordEquivEndSpin.symm f.1, by
      rw [mem_equalRankCliffordInvariants_iff]
      intro X
      apply P.cliffordEquivEndSpin.injective
      rw [map_mul, map_mul, P.cliffordEquivEndSpin.apply_symm_apply]
      exact LinearMap.ext fun v ↦ ((mem_equalRankSpinLieEnd_iff P).mp f.2 X v).symm⟩
  left_inv c := Subtype.ext (P.cliffordEquivEndSpin.symm_apply_apply c.1)
  right_inv f := Subtype.ext (P.cliffordEquivEndSpin.apply_symm_apply f.1)
  map_mul' a b := Subtype.ext (map_mul P.cliffordEquivEndSpin a.1 b.1)
  map_add' a b := Subtype.ext (map_add P.cliffordEquivEndSpin a.1 b.1)
  commutes' r := Subtype.ext (P.cliffordEquivEndSpin.commutes r)

@[simp] theorem coe_equalRankCliffordInvariantsEquivEnd_apply (c : P.equalRankCliffordInvariants) :
    (P.equalRankCliffordInvariantsEquivEnd c : Module.End ℂ P.SpinModule) =
      P.cliffordEquivEndSpin c.1 := by
  unfold equalRankCliffordInvariantsEquivEnd; rfl

/-! ### Grading Element `t_θ ∈ P.𝔱ss` and Root Parity -/

/-- Element `t_θ ∈ P.𝔱ss` taking value `0` on compact simple roots and `1` on noncompact simple
roots of `P.b𝔤`, so every compact root evaluates to an even integer and every noncompact root to
an odd integer. -/
noncomputable def tTheta : P.𝔱ss :=
  (Module.evalEquiv ℂ P.𝔱ss).symm <|
    P.b𝔤.toWeightBasis.constr ℂ fun j ↦
      let _ := Classical.dec (P.IsCompactRoot j.1.1)
      if P.IsCompactRoot j.1.1 then (0 : ℂ) else (1 : ℂ)

private lemma tTheta_support {j : P.𝔱ss.root} (hj : j ∈ P.b𝔤.support) :
    j.1 P.tTheta =
      let _ := Classical.dec (P.IsCompactRoot j.1); if P.IsCompactRoot j.1 then 0 else 1 := by
  classical
  change (Module.evalEquiv ℂ P.𝔱ss P.tTheta) j.1.toLinear = _
  unfold tTheta
  rw [LinearEquiv.apply_symm_apply]
  have hb : P.b𝔤.toWeightBasis ⟨j, hj⟩ = j.1.toLinear := by
    rw [RootPairing.Base.toWeightBasis_apply]
    rfl
  rw [← hb, Module.Basis.constr_basis]

private lemma θss_eq_self_iff_mem_𝔨₀ {x : 𝔤ss 𝔤} : P.θss x = x ↔ x ∈ P.𝔨₀ := by
  rw [LieHom.mem_fixedSubalgebra]; rfl

private lemma isCompactRoot_iff_θss_sl2 (j : P.𝔱ss.root) :
    P.IsCompactRoot j.1 ↔ P.θss (P.sl2System j.1) = P.sl2System j.1 := by
  have hj_nz : j.1.IsNonZero := P.𝔱ss.isNonZero_coe_root j
  constructor
  · intro hc
    exact P.θss_eq_self_iff_mem_𝔨₀.mpr
      ((P.isCompactRoot_iff.mp hc) (P.isSl2System_sl2System.mem_rootSpace j.1))
  · intro hθ
    rw [P.isCompactRoot_iff]
    intro v hv
    change v ∈ (rootSpace P.𝔱ss j.1).toSubmodule at hv
    rw [P.isSl2System_sl2System.toSubmodule_rootSpace_eq_span _ hj_nz,
      Submodule.mem_span_singleton] at hv
    obtain ⟨r, rfl⟩ := hv
    exact P.𝔨₀.smul_mem r (P.θss_eq_self_iff_mem_𝔨₀.mp hθ)

private lemma isNoncompactRoot_iff_θss_sl2 (j : P.𝔱ss.root) :
    P.IsNoncompactRoot j.1 ↔ P.θss (P.sl2System j.1) = -P.sl2System j.1 := by
  have hj_nz : j.1.IsNonZero := P.𝔱ss.isNonZero_coe_root j
  constructor
  · intro hn
    exact LieEquiv.mem_antiFixedSubmodule_iff.mp
      ((P.isNoncompactRoot_iff.mp hn) (P.isSl2System_sl2System.mem_rootSpace j.1))
  · intro hθ
    rw [P.isNoncompactRoot_iff]
    intro v hv
    change v ∈ (rootSpace P.𝔱ss j.1).toSubmodule at hv
    rw [P.isSl2System_sl2System.toSubmodule_rootSpace_eq_span _ hj_nz,
      Submodule.mem_span_singleton] at hv
    obtain ⟨r, rfl⟩ := hv
    exact P.𝔭₀.smul_mem r (LieEquiv.mem_antiFixedSubmodule_iff.mpr hθ)

/-- On every root `j` of `(𝔤_ss, 𝔱_ss)`, `j(t_θ)` is an integer whose parity equals noncompactness
(`Even` iff compact, `Odd` iff noncompact). -/
theorem exists_int_root_tTheta (j : P.𝔱ss.root) :
    ∃ m : ℤ, j.1 P.tTheta = (m : ℂ) ∧
      ((Even m ↔ P.IsCompactRoot j.1) ∧ (Odd m ↔ P.IsNoncompactRoot j.1)) := by
  suffices hpos : ∀ (n : ℕ) (i : P.𝔱ss.root), P.b𝔤.IsPos i →
      P.b𝔤.height i = (n : ℤ) →
      ∃ m : ℤ, i.1 P.tTheta = (m : ℂ) ∧
        ((Even m ↔ P.IsCompactRoot i.1) ∧ (Odd m ↔ P.IsNoncompactRoot i.1)) by
    by_cases hp : P.b𝔤.IsPos j
    · have h1 : 1 ≤ P.b𝔤.height j :=
        TauCeti.one_le_height_of_mem_posRoots (IsKilling.rootSystem P.𝔱ss) P.b𝔤
          ((TauCeti.mem_posRoots _ _ _).mpr hp)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ P.b𝔤.height j)
      exact hpos n j hp hn
    · let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
      have hnp : P.b𝔤.IsPos (-j) := (P.isPos_neg_iff j).mpr hp
      have h1 : 1 ≤ P.b𝔤.height (-j) :=
        TauCeti.one_le_height_of_mem_posRoots (IsKilling.rootSystem P.𝔱ss) P.b𝔤
          ((TauCeti.mem_posRoots _ _ _).mpr hnp)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ P.b𝔤.height (-j))
      obtain ⟨m, hm_eq, hm_c, hm_nc⟩ := hpos n (-j) hnp hn
      refine ⟨-m, ?_, ?_, ?_⟩
      · have hneg : (-j).1 P.tTheta = -(j.1 P.tTheta) := by
          rw [P.coe_indexNeg j]; rfl
        rw [hneg] at hm_eq
        push_cast; linear_combination -hm_eq
      · rw [even_neg, hm_c, P.coe_indexNeg j, P.isCompactRoot_neg_iff]
      · rw [odd_neg, hm_nc, P.coe_indexNeg j, P.isNoncompactRoot_neg_iff]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi hht
    by_cases hsup : i ∈ P.b𝔤.support
    · classical
      obtain ⟨m, hm_eq, hm_c, hm_nc⟩ : ∃ m : ℤ,
          (if P.IsCompactRoot i.1 then (0 : ℂ) else 1) = (m : ℂ) ∧
            ((Even m ↔ P.IsCompactRoot i.1) ∧ (Odd m ↔ P.IsNoncompactRoot i.1)) := by
        by_cases hc : P.IsCompactRoot i.1
        · exact ⟨0, by rw [ite_eq_left hc]; norm_num, ⟨by simp [hc], by
            simp only [false_iff, (by decide : ¬ Odd (0 : ℤ))]
            exact fun hn ↦ P.not_isCompactRoot_and_isNoncompactRoot i.1 ⟨hc, hn⟩⟩⟩
        · have hn : P.IsNoncompactRoot i.1 :=
            (P.isCompactRoot_or_isNoncompactRoot i.1).resolve_left hc
          exact ⟨1, by rw [ite_eq_right hc]; norm_num, ⟨by simp [hc], by simp [hn]⟩⟩
      refine ⟨m, ?_, hm_c, hm_nc⟩
      rw [P.tTheta_support hsup]; simpa using hm_eq
    · have hde :=
        (TauCeti.mem_support_iff_isPos_and_forall_ne_add (b := P.b𝔤) (i := i)).not.mp hsup
      push Not at hde
      obtain ⟨a, b, ha, hb, hab⟩ := hde hi
      have hha : 1 ≤ P.b𝔤.height a :=
        TauCeti.one_le_height_of_mem_posRoots (IsKilling.rootSystem P.𝔱ss) P.b𝔤
          ((TauCeti.mem_posRoots _ _ _).mpr ha)
      have hhb : 1 ≤ P.b𝔤.height b :=
        TauCeti.one_le_height_of_mem_posRoots (IsKilling.rootSystem P.𝔱ss) P.b𝔤
          ((TauCeti.mem_posRoots _ _ _).mpr hb)
      have hhab : P.b𝔤.height i = P.b𝔤.height a + P.b𝔤.height b := by
        rw [← RootPairing.Base.height_add P.b𝔤 hab]
      obtain ⟨na, hna⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ P.b𝔤.height a)
      obtain ⟨nb, hnb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ P.b𝔤.height b)
      have hsum : n = na + nb := by omega
      have hna_lt : na < n := by omega
      have hnb_lt : nb < n := by omega
      obtain ⟨ma, hma_eq, hma_c, hma_nc⟩ := ih na hna_lt a ha hna
      obtain ⟨mb, hmb_eq, hmb_c, hmb_nc⟩ := ih nb hnb_lt b hb hnb
      refine ⟨ma + mb, ?_, ?_⟩
      · have hval : i.1 P.tTheta = a.1 P.tTheta + b.1 P.tTheta := by
          have := congrArg (fun f : Module.Dual ℂ P.𝔱ss ↦ f P.tTheta) hab
          simpa using this
        rw [hval, hma_eq, hmb_eq]; push_cast; rfl
      · have hlin : (i.1 : P.𝔱ss → ℂ) = (a.1 : P.𝔱ss → ℂ) + b.1 :=
          funext fun t ↦ congrArg (fun f : Module.Dual ℂ P.𝔱ss ↦ f t) hab
        let c := P.isSl2System_sl2System.structureConstant a.1 b.1 i.1
          (P.𝔱ss.isNonZero_coe_root i) hlin
        have hc0 : c ≠ 0 := P.isSl2System_sl2System.structureConstant_ne_zero a.1 b.1 i.1
          (P.𝔱ss.isNonZero_coe_root i) hlin (P.𝔱ss.isNonZero_coe_root a)
          (P.𝔱ss.isNonZero_coe_root b)
        have hlie : ⁅P.sl2System a.1, P.sl2System b.1⁆ = c • P.sl2System i.1 :=
          P.isSl2System_sl2System.lie_eq_structureConstant_smul a.1 b.1 i.1
            (P.𝔱ss.isNonZero_coe_root i) hlin
        have hθ_ab : P.θss ⁅P.sl2System a.1, P.sl2System b.1⁆ =
            c • P.θss (P.sl2System i.1) := by
          rw [hlie, map_smul]
        have hε : ∀ r : P.𝔱ss.root,
            (P.IsCompactRoot r.1 → P.θss (P.sl2System r.1) = P.sl2System r.1) ∧
            (P.IsNoncompactRoot r.1 → P.θss (P.sl2System r.1) = -P.sl2System r.1) := fun r ↦
          ⟨(P.isCompactRoot_iff_θss_sl2 r).mp, (P.isNoncompactRoot_iff_θss_sl2 r).mp⟩
        have hcompact : P.IsCompactRoot i.1 ↔
            ((P.IsCompactRoot a.1 ∧ P.IsCompactRoot b.1) ∨
              (P.IsNoncompactRoot a.1 ∧ P.IsNoncompactRoot b.1)) := by
          rcases P.isCompactRoot_or_isNoncompactRoot a.1 with hca | hna_nc <;>
            rcases P.isCompactRoot_or_isNoncompactRoot b.1 with hcb | hnb_nc
          · have hi_c : P.IsCompactRoot i.1 := (P.isCompactRoot_iff_θss_sl2 i).mpr <|
              smul_right_injective (𝔤ss 𝔤) hc0 <| by
                dsimp only
                rw [← hθ_ab, P.θss.map_lie, (hε a).1 hca, (hε b).1 hcb, hlie]
            simp [hi_c, hca, hcb]
          · have hi_nc : P.IsNoncompactRoot i.1 := (P.isNoncompactRoot_iff_θss_sl2 i).mpr <|
              smul_right_injective (𝔤ss 𝔤) hc0 <| by
                dsimp only
                rw [smul_neg, ← hθ_ab, P.θss.map_lie, (hε a).1 hca, (hε b).2 hnb_nc,
                  lie_neg, hlie]
            have hnb_c : ¬ P.IsCompactRoot b.1 := fun hc ↦
              P.not_isCompactRoot_and_isNoncompactRoot b.1 ⟨hc, hnb_nc⟩
            have hna_nc' : ¬ P.IsNoncompactRoot a.1 := fun hn ↦
              P.not_isCompactRoot_and_isNoncompactRoot a.1 ⟨hca, hn⟩
            have hi_nc' : ¬ P.IsCompactRoot i.1 := fun hc ↦
              P.not_isCompactRoot_and_isNoncompactRoot i.1 ⟨hc, hi_nc⟩
            simp [hnb_c, hna_nc', hi_nc']
          · have hi_nc : P.IsNoncompactRoot i.1 := (P.isNoncompactRoot_iff_θss_sl2 i).mpr <|
              smul_right_injective (𝔤ss 𝔤) hc0 <| by
                dsimp only
                rw [smul_neg, ← hθ_ab, P.θss.map_lie, (hε a).2 hna_nc, (hε b).1 hcb,
                  neg_lie, hlie]
            have hna_c : ¬ P.IsCompactRoot a.1 := fun hc ↦
              P.not_isCompactRoot_and_isNoncompactRoot a.1 ⟨hc, hna_nc⟩
            have hnb_nc' : ¬ P.IsNoncompactRoot b.1 := fun hn ↦
              P.not_isCompactRoot_and_isNoncompactRoot b.1 ⟨hcb, hn⟩
            have hi_nc' : ¬ P.IsCompactRoot i.1 := fun hc ↦
              P.not_isCompactRoot_and_isNoncompactRoot i.1 ⟨hc, hi_nc⟩
            simp [hna_c, hnb_nc', hi_nc']
          · have hi_c : P.IsCompactRoot i.1 := (P.isCompactRoot_iff_θss_sl2 i).mpr <|
              smul_right_injective (𝔤ss 𝔤) hc0 <| by
                dsimp only
                rw [← hθ_ab, P.θss.map_lie, (hε a).2 hna_nc, (hε b).2 hnb_nc,
                  neg_lie, lie_neg, neg_neg, hlie]
            simp [hi_c, hna_nc, hnb_nc]
        have hna_eq : P.IsNoncompactRoot a.1 ↔ ¬ P.IsCompactRoot a.1 :=
          ⟨fun hn hc ↦ P.not_isCompactRoot_and_isNoncompactRoot a.1 ⟨hc, hn⟩,
            (P.isCompactRoot_or_isNoncompactRoot a.1).resolve_left⟩
        have hnb_eq : P.IsNoncompactRoot b.1 ↔ ¬ P.IsCompactRoot b.1 :=
          ⟨fun hn hc ↦ P.not_isCompactRoot_and_isNoncompactRoot b.1 ⟨hc, hn⟩,
            (P.isCompactRoot_or_isNoncompactRoot b.1).resolve_left⟩
        have hnc_eq : P.IsNoncompactRoot i.1 ↔ ¬ P.IsCompactRoot i.1 :=
          ⟨fun hn hc ↦ P.not_isCompactRoot_and_isNoncompactRoot i.1 ⟨hc, hn⟩,
            (P.isCompactRoot_or_isNoncompactRoot i.1).resolve_left⟩
        have hev : Even (ma + mb) ↔ P.IsCompactRoot i.1 := by
          rw [Int.even_add, iff_iff_and_or_not_and_not, hma_c, hmb_c, hcompact, hna_eq, hnb_eq]
          by_cases ha_c : P.IsCompactRoot a.1 <;> by_cases hb_c : P.IsCompactRoot b.1 <;>
            simp [ha_c, hb_c]
        refine ⟨hev, ?_⟩
        rw [← Int.not_even_iff_odd, hev, hnc_eq]

/-! ### Highest-Weight Vectors `v_σ` and Irreducible Summands `E_{σρ - ρ_𝔨}` (`σ ∈ W^1`) -/

/-- Set of noncompact positive roots inverted by `σ⁻¹`:
`invNoncompact σ = { β ∈ Δ_𝔭⁺ | σ⁻¹ β < 0 }`. -/
noncomputable def invNoncompact (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    Finset P.𝔱ss.root :=
  let _ := Classical.decPred fun j : P.𝔱ss.root ↦
    ¬ P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ j)
  P.noncompactPosRoots.filter fun j ↦
    ¬ P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ j)

@[simp] theorem mem_invNoncompact {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    {j : P.𝔱ss.root} :
    j ∈ P.invNoncompact σ ↔
      j ∈ P.noncompactPosRoots ∧
        ¬ P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ j) := by
  classical
  unfold invNoncompact; simp

theorem invNoncompact_eq_inversionsFinset {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) :
    P.invNoncompact σ =
      TauCeti.inversionsFinset (IsKilling.rootSystem P.𝔱ss) P.b𝔤 σ⁻¹ := by
  ext j
  simp only [mem_invNoncompact, mem_noncompactPosRoots,
    TauCeti.mem_inversionsFinset, TauCeti.mem_inversions]
  constructor
  · rintro ⟨⟨hj, _⟩, hneg⟩; exact ⟨hj, hneg⟩
  · rintro ⟨hj, hneg⟩
    refine ⟨⟨hj, ?_⟩, hneg⟩
    by_contra hnc
    have hc : P.IsCompactRoot j.1 := (P.isCompactRoot_or_isNoncompactRoot j.1).resolve_right hnc
    obtain ⟨i, rfl⟩ := P.mem_range_lift𝔨Root_iff.mpr hc
    exact hneg ((P.mem_W1_iff.mp hσ) i ((P.b𝔨_isPos_iff i).mpr hj))

theorem smul_rho𝔤_sub_rho𝔤_eq_neg_sum {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    (hσ : σ ∈ P.W1) :
    σ • P.rho𝔤 - P.rho𝔤 = -∑ j ∈ P.invNoncompact σ, j.1.toLinear := by
  rw [P.invNoncompact_eq_inversionsFinset hσ, P.rho𝔤_def]
  exact TauCeti.smul_weylVector_sub_weylVector (IsKilling.rootSystem P.𝔱ss) P.b𝔤 σ

/-- Weyl vector `ρ_𝔨` extended to `P.𝔱In𝔨` (vanishing on `center ℂ P.𝔨`). -/
noncomputable def rho𝔨In𝔨 : Module.Dual ℂ P.𝔱In𝔨 :=
  P.rho𝔨.comp P.proj𝔱In𝔨To𝔱𝔨.toLinearMap

theorem rho𝔨In𝔨_def : P.rho𝔨In𝔨 = P.rho𝔨.comp P.proj𝔱In𝔨To𝔱𝔨.toLinearMap := by rfl

/-- Highest weight `μ_σ = (σ • ρ)|_{𝔱_𝔨} - ρ_𝔨` inside `(P.𝔱𝔨)*` for `σ ∈ W^1`. -/
noncomputable def spinHighestWeight𝔨 (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    Module.Dual ℂ P.𝔱𝔨 :=
  (σ • P.rho𝔤).comp P.𝔱𝔨To𝔱ss.toLinearMap - P.rho𝔨
theorem spinHighestWeight𝔨_def (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.spinHighestWeight𝔨 σ = (σ • P.rho𝔤).comp P.𝔱𝔨To𝔱ss.toLinearMap - P.rho𝔨 := by rfl

/-- Full `P.𝔱In𝔨`-highest weight `σ ρ - ρ_𝔨` on `P.SpinModule`. -/
noncomputable def spinHighestWeightIn𝔨 (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    Module.Dual ℂ P.𝔱In𝔨 :=
  P.weylGroupIn𝔨Dual σ P.rhoIn𝔨 - P.rho𝔨In𝔨
theorem spinHighestWeightIn𝔨_def (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.spinHighestWeightIn𝔨 σ = P.weylGroupIn𝔨Dual σ P.rhoIn𝔨 - P.rho𝔨In𝔨 := by rfl

lemma spinHighestWeightIn𝔨_𝔱𝔨To𝔱ss (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) (t : P.𝔱𝔨) :
    P.spinHighestWeightIn𝔨 σ (P.𝔱ssTo𝔱In𝔨 (P.𝔱𝔨To𝔱ss t)) = P.spinHighestWeight𝔨 σ t := by
  rw [spinHighestWeightIn𝔨_def, spinHighestWeight𝔨_def, rho𝔨In𝔨_def, P.rhoIn𝔨_def,
    P.weylGroupIn𝔨Dual_apply_comp]
  simp [P.proj𝔱ssTo𝔱𝔨_𝔱𝔨To𝔱ss]

lemma spinHighestWeightIn𝔨_apply_𝔱ss (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) (t : P.𝔱ss) :
    P.spinHighestWeightIn𝔨 σ (P.𝔱ssTo𝔱In𝔨 t) = (σ • P.rho𝔤 - P.lift𝔨Dual P.rho𝔨) t := by
  rw [spinHighestWeightIn𝔨_def, rho𝔨In𝔨_def, P.rhoIn𝔨_def, P.weylGroupIn𝔨Dual_apply_comp]; simp

/-- Index equivalence between `P.noncompactPosRoots` and `Fin P.noncompactPosRoots.card`. -/
noncomputable def noncompactPosRootsEquivFin :
    P.noncompactPosRoots ≃ Fin P.noncompactPosRoots.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe P.noncompactPosRoots)

/-- Finite-indexed root-vector basis of `P.𝔭Minus`. -/
noncomputable def 𝔭MinusFinBasis :
    Module.Basis (Fin P.noncompactPosRoots.card) ℂ P.𝔭Minus :=
  P.𝔭MinusBasis.reindex P.noncompactPosRootsEquivFin

/-- Root-vector basis of `P.equalRankPolarization.W` matching `P.𝔭MinusFinBasis`. -/
noncomputable def spinWBasis :
    Module.Basis (Fin P.noncompactPosRoots.card) ℂ P.equalRankPolarization.W :=
  P.𝔭MinusFinBasis.map (LinearEquiv.ofEq _ _ P.equalRankPolarization_W.symm)

@[simp] theorem coe_spinWBasis (k : Fin P.noncompactPosRoots.card) :
    (P.spinWBasis k : P.𝔭) = (P.minusVec (P.noncompactPosRootsEquivFin.symm k) : P.𝔭) := by
  simp [spinWBasis, 𝔭MinusFinBasis]

/-- Support indices `k` corresponding to `β ∈ invNoncompact P σ`. -/
noncomputable def noncompactSupport (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    Finset (Fin P.noncompactPosRoots.card) :=
  let _ := Classical.decPred fun k : Fin P.noncompactPosRoots.card ↦
    (P.noncompactPosRootsEquivFin.symm k).1 ∈ P.invNoncompact σ
  Finset.univ.filter fun k ↦ (P.noncompactPosRootsEquivFin.symm k).1 ∈ P.invNoncompact σ

@[simp] theorem mem_noncompactSupport {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup}
    {k : Fin P.noncompactPosRoots.card} :
    k ∈ P.noncompactSupport σ ↔ (P.noncompactPosRootsEquivFin.symm k).1 ∈ P.invNoncompact σ := by
  unfold noncompactSupport; simp

/-- Highest-weight vector `v_σ ∈ S = ⋀ 𝔭⁻` attached to `σ ∈ P.W1`, formed as the wedge
product of `x_{-β}` over `β ∈ invNoncompact P σ`. -/
noncomputable def spinHighestWeightVector (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.SpinModule :=
  P.spinWBasis.ExteriorAlgebra (P.noncompactSupport σ)
theorem spinHighestWeightVector_def (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.spinHighestWeightVector σ = P.spinWBasis.ExteriorAlgebra (P.noncompactSupport σ) := by rfl
theorem spinHighestWeightVector_ne_zero (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.spinHighestWeightVector σ ≠ 0 :=
  P.spinWBasis.ExteriorAlgebra.ne_zero _

/-- Irreducible `P.𝔨`-summand `E_{σρ - ρ_𝔨} ≤ S` generated by `v_σ`. -/
noncomputable def spinComponent (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    LieSubmodule ℂ P.𝔨 P.SpinModule :=
  LieSubmodule.lieSpan ℂ P.𝔨 {P.spinHighestWeightVector σ}
theorem spinComponent_def (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.spinComponent σ = LieSubmodule.lieSpan ℂ P.𝔨 {P.spinHighestWeightVector σ} := by rfl
theorem spinHighestWeightVector_mem_spinComponent (σ : (IsKilling.rootSystem P.𝔱ss).weylGroup) :
    P.spinHighestWeightVector σ ∈ P.spinComponent σ :=
  LieSubmodule.subset_lieSpan (Set.mem_singleton _)

private lemma exteriorAlgebra_ι_mul_mem_vanish {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I : Type*} [LinearOrder I] (b : Module.Basis I ℂ V) (S : Finset I) {k : I} (hk : k ∈ S) :
    ExteriorAlgebra.ι ℂ (b k) * b.ExteriorAlgebra S = 0 := by
  rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_left hk]

private lemma spinAction_𝔭Plus_list {w : P.𝔭Plus} {S : Finset (Fin P.noncompactPosRoots.card)}
    (horth : ∀ k ∈ S, P.B (P.spinWBasis k : P.𝔭).1 w.1.1 = 0) :
    P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm w.1) (P.spinWBasis.ExteriorAlgebra S) = 0 := by
  rw [P.cliffordEquivEndSpin_apply]
  let w' : P.equalRankPolarization.W' := ⟨w.1, P.equalRankPolarization_W'.symm ▸ w.2⟩
  have hw' : (w.1 : P.𝔭) = (w' : P.𝔭) := rfl
  rw [hw', TauCeti.spinAction_ι_contract]
  have hfun : P.equalRankPolarization.pairingEquiv w' =
      ∑ k : Fin P.noncompactPosRoots.card,
        P.equalRankPolarization.pairingEquiv w' (P.spinWBasis k) • P.spinWBasis.coord k := by
    refine P.spinWBasis.ext fun i ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · simp
  rw [hfun, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  by_cases hk : k ∈ S
  · have hcoeff : P.equalRankPolarization.pairingEquiv w' (P.spinWBasis k) = 0 := by
      change QuadraticMap.polar P.𝔭QuadraticForm (P.spinWBasis k : P.𝔭) w'.1 = 0
      rw [P.polar_𝔭QuadraticForm, horth k hk, mul_zero]
    rw [hcoeff, zero_smul]
  · rw [ite_eq_right hk, smul_zero]

lemma spinAction_rootSpace_annihilates_vσ
    {σ : (IsKilling.rootSystem P.𝔱ss).weylGroup} {γ : P.𝔱ss.root}
    (hγ_nc : P.IsNoncompactRoot γ.1)
    (hγ_pos : P.b𝔤.IsPos ((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ γ))
    {z : P.𝔭} (hz : P.𝔭To𝔤ss z ∈ rootSpace P.𝔱ss γ.1) :
    P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm z) (P.spinHighestWeightVector σ) = 0 := by
  let _inv := (IsKilling.rootSystem P.𝔱ss).indexNeg
  by_cases hp : P.b𝔤.IsPos γ
  · have hz_plus : z ∈ P.𝔭Plus :=
      Submodule.mem_iSup_of_mem ⟨γ, P.mem_noncompactPosRoots.mpr ⟨hp, hγ_nc⟩⟩ hz
    rw [P.spinHighestWeightVector_def]
    refine P.spinAction_𝔭Plus_list (w := ⟨z, hz_plus⟩) fun k hk ↦ ?_
    have hβ_inv : (P.noncompactPosRootsEquivFin.symm k).1 ∈ P.invNoncompact σ :=
      P.mem_noncompactSupport.mp hk
    let β := (P.noncompactPosRootsEquivFin.symm k).1
    rw [P.mem_invNoncompact, P.mem_noncompactPosRoots] at hβ_inv
    have hB : P.B (P.sl2System (-β.1)).1 z.1 = 0 :=
      P.B_eq_zero_of_mem_rootSpace (y := P.𝔭To𝔤ss z) (by
        intro h0
        have hβeq : γ = β := Subtype.ext (LieModule.Weight.ext fun t ↦ by
          have := congrFun h0 t; change (-β.1 t) + γ.1 t = 0 at this; linear_combination this)
        rw [hβeq] at hγ_pos
        exact hβ_inv.2 hγ_pos)
        (P.isSl2System_sl2System.mem_rootSpace (-β.1)) hz
    simpa [coe_spinWBasis, P.coe_minusVec, β] using hB
  · have hneg_pos : P.b𝔤.IsPos (-γ) := (P.isPos_neg_iff γ).mpr hp
    have hneg_nc : P.IsNoncompactRoot (-γ).1 := by
      rw [P.coe_indexNeg γ]; exact (P.isNoncompactRoot_neg_iff γ.1).mpr hγ_nc
    have hneg_mem : (-γ) ∈ P.noncompactPosRoots := P.mem_noncompactPosRoots.mpr ⟨hneg_pos, hneg_nc⟩
    have hperm : (IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ (-γ) =
        -((IsKilling.rootSystem P.𝔱ss).weylGroupToPerm σ⁻¹ γ) := by
      let R := IsKilling.rootSystem P.𝔱ss
      have heq : R.root (R.weylGroupToPerm σ⁻¹ (-γ)) = R.root (-(R.weylGroupToPerm σ⁻¹ γ)) := by
        rw [← R.weylGroup_apply_root, R.root_neg_index, smul_neg, R.weylGroup_apply_root,
          ← R.root_neg_index]
      exact Subtype.ext (LieModule.Weight.ext fun t ↦
        congrArg (fun f : Module.Dual ℂ P.𝔱ss ↦ f t) heq)
    have hneg_inv : (-γ) ∈ P.invNoncompact σ := by
      refine P.mem_invNoncompact.mpr ⟨hneg_mem, ?_⟩
      rw [hperm]; exact fun hpos_neg ↦ (P.isPos_neg_iff _).mp hpos_neg hγ_pos
    have hspan := P.isSl2System_sl2System.toSubmodule_rootSpace_eq_span _
      (P.𝔱ss.isNonZero_coe_root γ)
    have hz' : P.𝔭To𝔤ss z ∈ (rootSpace P.𝔱ss γ.1).toSubmodule := hz
    rw [hspan, Submodule.mem_span_singleton] at hz'
    have hmv_mem : P.𝔭To𝔤ss (P.minusVec ⟨-γ, hneg_mem⟩).1 ∈
        (rootSpace P.𝔱ss γ.1).toSubmodule := by
      have hm := P.isSl2System_sl2System.mem_rootSpace (-(-γ).1)
      have heqv : P.𝔭To𝔤ss (P.minusVec ⟨-γ, hneg_mem⟩).1 = P.sl2System (-(-γ).1) :=
        Subtype.ext (P.coe_minusVec ⟨-γ, hneg_mem⟩)
      have hneg_w : (-(-γ).1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) = γ.1 := LieModule.Weight.ext fun t ↦ by
        change -((-γ : P.𝔱ss.root).1 t) = γ.1 t; rw [P.coe_indexNeg γ]; exact neg_neg _
      have hgoal : (rootSpace P.𝔱ss (-(-γ).1 : Weight ℂ P.𝔱ss (𝔤ss 𝔤))).toSubmodule =
          (rootSpace P.𝔱ss γ.1).toSubmodule :=
        congrArg (fun w : Weight ℂ P.𝔱ss (𝔤ss 𝔤) ↦ (rootSpace P.𝔱ss w).toSubmodule) hneg_w
      rw [heqv, ← hgoal]; exact hm
    rw [hspan, Submodule.mem_span_singleton] at hmv_mem
    obtain ⟨c, hc⟩ := hmv_mem
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc
      have hmv0 : (P.minusVec ⟨-γ, hneg_mem⟩).1 = 0 := P.𝔭To𝔤ss_injective hc.symm
      have hb0 : P.𝔭MinusBasis ⟨-γ, hneg_mem⟩ = 0 := by
        rw [P.𝔭MinusBasis_apply]; exact Subtype.ext hmv0
      exact P.𝔭MinusBasis.ne_zero ⟨-γ, hneg_mem⟩ hb0
    obtain ⟨r, hr⟩ := hz'
    have hz_eq : z = (r * c⁻¹) • (P.minusVec ⟨-γ, hneg_mem⟩).1 := by
      apply P.𝔭To𝔤ss_injective
      rw [map_smul, ← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, hr]
    let k : Fin P.noncompactPosRoots.card := P.noncompactPosRootsEquivFin ⟨-γ, hneg_mem⟩
    have hk_S : k ∈ P.noncompactSupport σ := by
      rw [P.mem_noncompactSupport]; simpa [k] using hneg_inv
    have hbk : (P.spinWBasis k : P.𝔭) = (P.minusVec ⟨-γ, hneg_mem⟩).1 := by
      simp [coe_spinWBasis, k]
    rw [hz_eq, map_smul, map_smul, LinearMap.smul_apply, P.cliffordEquivEndSpin_apply, ← hbk,
      TauCeti.spinAction_ι_wedge, P.spinHighestWeightVector_def]
    rw [exteriorAlgebra_ι_mul_mem_vanish P.spinWBasis _ hk_S, smul_zero]

lemma spinAction_minusVec_extBasis (j : P.noncompactPosRoots)
    (S : Finset (Fin P.noncompactPosRoots.card)) :
    P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm (P.minusVec j).1) (P.spinWBasis.ExteriorAlgebra S) =
      ExteriorAlgebra.ι ℂ (P.spinWBasis (P.noncompactPosRootsEquivFin j)) *
        P.spinWBasis.ExteriorAlgebra S := by
  have hbk : (P.spinWBasis (P.noncompactPosRootsEquivFin j) : P.𝔭) = (P.minusVec j).1 := by
    simp [coe_spinWBasis]
  rw [P.cliffordEquivEndSpin_apply, ← hbk, TauCeti.spinAction_ι_wedge]

lemma spinAction_plusDualVec_extBasis (j : P.noncompactPosRoots)
    (S : Finset (Fin P.noncompactPosRoots.card)) :
    P.cliffordEquivEndSpin (ι P.𝔭QuadraticForm (P.plusDualVec j).1)
        (P.spinWBasis.ExteriorAlgebra S) =
      (2 : ℂ) • (CliffordAlgebra.contractLeft
        (Q := (0 : QuadraticForm ℂ P.equalRankPolarization.W))
        (P.spinWBasis.coord (P.noncompactPosRootsEquivFin j))
        (P.spinWBasis.ExteriorAlgebra S)) := by
  classical
  rw [P.cliffordEquivEndSpin_apply]
  let w' : P.equalRankPolarization.W' :=
    ⟨(P.plusDualVec j).1, P.equalRankPolarization_W'.symm ▸ (P.plusDualVec j).2⟩
  have hw' : (P.plusDualVec j : P.𝔭) = (w' : P.𝔭) := rfl
  rw [hw', TauCeti.spinAction_ι_contract]
  have hpair : P.equalRankPolarization.pairingEquiv w' =
      (2 : ℂ) • P.spinWBasis.coord (P.noncompactPosRootsEquivFin j) := by
    refine P.spinWBasis.ext fun i ↦ ?_
    change QuadraticMap.polar P.𝔭QuadraticForm (P.spinWBasis i : P.𝔭) w'.1 =
      (2 : ℂ) * P.spinWBasis.coord (P.noncompactPosRootsEquivFin j) (P.spinWBasis i)
    rw [P.polar_𝔭QuadraticForm, P.coe_spinWBasis, P.B_minusVec_plusDualVec,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hij : P.noncompactPosRootsEquivFin.symm i = j
    · have hij' : P.noncompactPosRootsEquivFin j = i := by
        simpa [← Equiv.symm_apply_eq] using hij.symm
      simp [hij, hij']
    · have hij' : P.noncompactPosRootsEquivFin j ≠ i := fun h ↦
        hij (P.noncompactPosRootsEquivFin.symm_apply_eq.mpr h.symm)
      simp [hij, hij']
  rw [hpair, map_smul, LinearMap.smul_apply]
end SpinDecomp
end EqualRankSymmetricPair
end Papers.arxiv_2411_11663
