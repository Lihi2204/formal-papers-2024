/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.ArensMichael
public import PaperLib.Analysis.LocallyConvex.TopologicalHomology
public import PaperLib.Analysis.Spectral.BanachComplexSpectrum
public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Definitions for the Taylor Spectrum of a Quantum-Plane Banach Module (`arXiv:2412.04824`)

Core definitions for Anar Dosi, "Taylor spectrum of a Banach module over the quantum plane"
(`arXiv:2412.04824`):
- The discrete algebraic quantum plane `DiscreteQuantumPlane q` (`TauCeti.QuantumPlane (q⁻¹)`),
  its Arens–Michael envelope `QuantumPlaneAnalytic q` ($\mathcal{O}_q(\mathbb{C}^2)$), the
  analytic coordinate space `cxy` ($\mathbb{C}_{xy} = \mathbb{C}_x \cup \mathbb{C}_y$), the
  character-space bijection `specEquivCxy`, and the continuous left module
  `QuantumPlaneModuleOfPair` induced by an operator pair `(T, S)` with $TS = q^{-1} ST$.
- The parametrized three-term cochain complexes `quantumKoszulComplex`, `pseudoCommutingComplex`,
  `leftComplex`, and `rightComplex`, together with the Taylor, Slodkowski, cohomology-support,
  essential, and resolvent spectra.
-/

public section

open Filter Topology

namespace Papers.arxiv_2412_04824

section QuantumPlane

/-- Discrete copy of the algebraic quantum plane `TauCeti.QuantumPlane (q⁻¹)` with generator
relation `x * y = q⁻¹ • (y * x)`. -/
@[ext] structure DiscreteQuantumPlane (q : ℂ) where
  /-- Underlying element of `TauCeti.QuantumPlane (q⁻¹)`. -/
  toQuantumPlane : TauCeti.QuantumPlane (q⁻¹)

namespace DiscreteQuantumPlane

/-- Ring structure transferred from `TauCeti.QuantumPlane (q⁻¹)`. -/
noncomputable instance instRing (q : ℂ) : Ring (DiscreteQuantumPlane q) :=
  Equiv.ring (show DiscreteQuantumPlane q ≃ TauCeti.QuantumPlane (q⁻¹) from
    ⟨toQuantumPlane, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

@[simp] theorem toQuantumPlane_zero (q : ℂ) :
    (0 : DiscreteQuantumPlane q).toQuantumPlane = 0 := by rfl

@[simp] theorem toQuantumPlane_one (q : ℂ) :
    (1 : DiscreteQuantumPlane q).toQuantumPlane = 1 := by rfl

@[simp] theorem toQuantumPlane_add (q : ℂ) (a b : DiscreteQuantumPlane q) :
    (a + b).toQuantumPlane = a.toQuantumPlane + b.toQuantumPlane := by rfl

@[simp] theorem toQuantumPlane_sub (q : ℂ) (a b : DiscreteQuantumPlane q) :
    (a - b).toQuantumPlane = a.toQuantumPlane - b.toQuantumPlane := by rfl

@[simp] theorem toQuantumPlane_neg (q : ℂ) (a : DiscreteQuantumPlane q) :
    (-a).toQuantumPlane = -a.toQuantumPlane := by rfl

@[simp] theorem toQuantumPlane_mul (q : ℂ) (a b : DiscreteQuantumPlane q) :
    (a * b).toQuantumPlane = a.toQuantumPlane * b.toQuantumPlane := by rfl

/-- Complex algebra structure on `DiscreteQuantumPlane q`. -/
noncomputable instance instAlgebra (q : ℂ) : Algebra ℂ (DiscreteQuantumPlane q) where
  smul c a := ⟨c • a.1⟩
  algebraMap :=
    { toFun c := ⟨algebraMap ℂ _ c⟩
      map_one' := congrArg mk (by simp)
      map_mul' _ _ := congrArg mk (by simp)
      map_zero' := congrArg mk (by simp)
      map_add' _ _ := congrArg mk (by simp) }
  commutes' c a := congrArg mk <| by dsimp; exact Algebra.commutes c a.1
  smul_def' c a := congrArg mk <| by dsimp; exact Algebra.smul_def c a.1

@[simp] theorem toQuantumPlane_smul (q c : ℂ) (a : DiscreteQuantumPlane q) :
    (c • a).toQuantumPlane = c • a.toQuantumPlane := by rfl

/-- Discrete topology on `DiscreteQuantumPlane q`, ensuring every algebra homomorphism out of
`DiscreteQuantumPlane q` is continuous. -/
instance instTopologicalSpace (q : ℂ) : TopologicalSpace (DiscreteQuantumPlane q) := ⊥

instance instDiscreteTopology (q : ℂ) : DiscreteTopology (DiscreteQuantumPlane q) := ⟨rfl⟩

instance instContinuousSub (q : ℂ) : ContinuousSub (DiscreteQuantumPlane q) :=
  ⟨continuous_of_discreteTopology⟩

/-- Canonical `ℂ`-algebra isomorphism `DiscreteQuantumPlane q ≃ₐ[ℂ] TauCeti.QuantumPlane (q⁻¹)`. -/
noncomputable def toAlgEquiv (q : ℂ) :
    DiscreteQuantumPlane q ≃ₐ[ℂ] TauCeti.QuantumPlane (q⁻¹) where
  toFun := toQuantumPlane
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem toAlgEquiv_apply (q : ℂ) (a : DiscreteQuantumPlane q) :
    toAlgEquiv q a = a.toQuantumPlane := by rfl

@[simp] theorem toAlgEquiv_symm_apply (q : ℂ) (a : TauCeti.QuantumPlane (q⁻¹)) :
    (toAlgEquiv q).symm a = ⟨a⟩ := by rfl

/-- First quantum-plane generator `x`. -/
noncomputable def x (q : ℂ) : DiscreteQuantumPlane q := ⟨TauCeti.QuantumPlane.x (q⁻¹)⟩

/-- Second quantum-plane generator `y`. -/
noncomputable def y (q : ℂ) : DiscreteQuantumPlane q := ⟨TauCeti.QuantumPlane.y (q⁻¹)⟩

theorem toAlgEquiv_x (q : ℂ) :
    toAlgEquiv q (x q) = TauCeti.QuantumPlane.x (q⁻¹) := by rfl

theorem toAlgEquiv_y (q : ℂ) :
    toAlgEquiv q (y q) = TauCeti.QuantumPlane.y (q⁻¹) := by rfl

/-- Defining quantum-plane relation `x * y = q⁻¹ • (y * x)`. -/
theorem x_mul_y (q : ℂ) : x q * y q = q⁻¹ • (y q * x q) :=
  congrArg mk (TauCeti.QuantumPlane.x_mul_y (q⁻¹))

/-- Universal property of `DiscreteQuantumPlane q`. -/
noncomputable def lift {q : ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (a b : A)
    (h : a * b = q⁻¹ • (b * a)) : DiscreteQuantumPlane q →ₐ[ℂ] A :=
  (TauCeti.QuantumPlane.lift a b h).comp (toAlgEquiv q).toAlgHom

@[simp] theorem lift_x {q : ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (a b : A)
    (h : a * b = q⁻¹ • (b * a)) : lift a b h (x q) = a := by
  unfold lift x; simp

@[simp] theorem lift_y {q : ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (a b : A)
    (h : a * b = q⁻¹ • (b * a)) : lift a b h (y q) = b := by
  unfold lift y; simp

/-- Algebra homomorphisms out of `DiscreteQuantumPlane q` are determined on `x` and `y`. -/
theorem algHom_ext {q : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
    {f g : DiscreteQuantumPlane q →ₐ[ℂ] A} (hx : f (x q) = g (x q)) (hy : f (y q) = g (y q)) :
    f = g := by
  have h1 : f.comp (toAlgEquiv q).symm.toAlgHom = g.comp (toAlgEquiv q).symm.toAlgHom :=
    TauCeti.QuantumPlane.algHom_ext (by simpa [x] using hx) (by simpa [y] using hy)
  ext a
  simpa using AlgHom.congr_fun h1 (toAlgEquiv q a)

end DiscreteQuantumPlane

/-- The Arens–Michael envelope $\mathcal{O}_q(\mathbb{C}^2)$ of the algebraic quantum plane
$\mathfrak{A}_q = \mathrm{DiscreteQuantumPlane}(q)$. -/
abbrev QuantumPlaneAnalytic (q : ℂ) : Type :=
  ArensMichael.Envelope ℂ (DiscreteQuantumPlane q)

/-- Canonical dense embedding $\omega_q : \mathfrak{A}_q \to \mathcal{O}_q(\mathbb{C}^2)$. -/
noncomputable def toQuantumPlaneAnalytic (q : ℂ) :
    DiscreteQuantumPlane q →ₐ[ℂ] QuantumPlaneAnalytic q :=
  ArensMichael.toEnvelope

theorem toQuantumPlaneAnalytic_def (q : ℂ) (a : DiscreteQuantumPlane q) :
    toQuantumPlaneAnalytic q a = ArensMichael.toEnvelope a := by rfl

theorem denseRange_toQuantumPlaneAnalytic (q : ℂ) :
    DenseRange (toQuantumPlaneAnalytic q) :=
  ArensMichael.denseRange_toEnvelope

/-- Image of the generator `x` inside $\mathcal{O}_q(\mathbb{C}^2)$. -/
noncomputable def xHat (q : ℂ) : QuantumPlaneAnalytic q :=
  toQuantumPlaneAnalytic q (DiscreteQuantumPlane.x q)

/-- Image of the generator `y` inside $\mathcal{O}_q(\mathbb{C}^2)$. -/
noncomputable def yHat (q : ℂ) : QuantumPlaneAnalytic q :=
  toQuantumPlaneAnalytic q (DiscreteQuantumPlane.y q)

theorem xHat_def (q : ℂ) :
    xHat q = toQuantumPlaneAnalytic q (DiscreteQuantumPlane.x q) := by rfl

theorem yHat_def (q : ℂ) :
    yHat q = toQuantumPlaneAnalytic q (DiscreteQuantumPlane.y q) := by rfl

theorem xHat_mul_yHat (q : ℂ) : xHat q * yHat q = q⁻¹ • (yHat q * xHat q) := by
  unfold xHat yHat toQuantumPlaneAnalytic
  rw [← map_mul, DiscreteQuantumPlane.x_mul_y, map_smul, map_mul]

/-- Universal Arens–Michael envelope property of
`(QuantumPlaneAnalytic q, toQuantumPlaneAnalytic q)`. -/
theorem isEnvelope_toQuantumPlaneAnalytic.{v} (q : ℂ) :
    ArensMichael.IsEnvelope.{0, 0, 0, v} (toQuantumPlaneAnalytic q) :=
  ArensMichael.isEnvelope_toEnvelope

/-- The analytic coordinate cross $\mathbb{C}_{xy} = \mathbb{C}_x \cup \mathbb{C}_y
= \{(\gamma_1, \gamma_2) \in \mathbb{C}^2 : \gamma_1 \gamma_2 = 0\}$. -/
def cxy : Set (ℂ × ℂ) := {z | z.1 * z.2 = 0}

/-- First coordinate axis $\mathbb{C}_x = \mathbb{C} \times \{0\}$. -/
def cx : Set (ℂ × ℂ) := {z | z.2 = 0}

/-- Second coordinate axis $\mathbb{C}_y = \{0\} \times \mathbb{C}$. -/
def cy : Set (ℂ × ℂ) := {z | z.1 = 0}

@[simp] theorem mem_cxy_iff (z : ℂ × ℂ) : z ∈ cxy ↔ z.1 * z.2 = 0 := Iff.rfl
@[simp] theorem mem_cx_iff (z : ℂ × ℂ) : z ∈ cx ↔ z.2 = 0 := Iff.rfl
@[simp] theorem mem_cy_iff (z : ℂ × ℂ) : z ∈ cy ↔ z.1 = 0 := Iff.rfl

theorem cxy_eq_cx_union_cy : cxy = cx ∪ cy := by
  ext z
  simp [cxy, cx, cy, mul_eq_zero, or_comm]

theorem cx_subset_cxy : cx ⊆ cxy := fun _ h ↦ by simp [mem_cx_iff] at h; simp [h]
theorem cy_subset_cxy : cy ⊆ cxy := fun _ h ↦ by simp [mem_cy_iff] at h; simp [h]

/-- Character homomorphism $\gamma : \mathcal{O}_q(\mathbb{C}^2) \to \mathbb{C}$ corresponding to
$(z_1, z_2) \in \mathbb{C}_{xy}$. -/
noncomputable def charAlgHom (q : ℂ) (z : ℂ × ℂ) (hz : z ∈ cxy) :
    QuantumPlaneAnalytic q →A[ℂ] ℂ :=
  have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := ℂ)
  let f0 : DiscreteQuantumPlane q →ₐ[ℂ] ℂ :=
    DiscreteQuantumPlane.lift z.1 z.2 (by
      have h0 : z.1 * z.2 = 0 := hz
      have h1 : z.2 * z.1 = 0 := by rw [mul_comm, h0]
      simp [h0, h1])
  (isEnvelope_toQuantumPlaneAnalytic q).extend ℂ f0 continuous_of_discreteTopology

@[simp] theorem charAlgHom_xHat (q : ℂ) (z : ℂ × ℂ) (hz : z ∈ cxy) :
    charAlgHom q z hz (xHat q) = z.1 := by
  have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := ℂ)
  unfold charAlgHom xHat
  rw [ArensMichael.IsEnvelope.extend_apply]
  exact DiscreteQuantumPlane.lift_x z.1 z.2 _

@[simp] theorem charAlgHom_yHat (q : ℂ) (z : ℂ × ℂ) (hz : z ∈ cxy) :
    charAlgHom q z hz (yHat q) = z.2 := by
  have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := ℂ)
  unfold charAlgHom yHat
  rw [ArensMichael.IsEnvelope.extend_apply]
  exact DiscreteQuantumPlane.lift_y z.1 z.2 _

/-- When $q \notin \{0, 1\}$, evaluation at `(xHat q, yHat q)` identifies the continuous character
space $\mathrm{Spec}(\mathcal{O}_q(\mathbb{C}^2))$ with $\mathbb{C}_{xy}$. -/
noncomputable def specEquivCxy {q : ℂ} (hq1 : q ≠ 1) :
    WeakDual.characterSpace ℂ (QuantumPlaneAnalytic q) ≃ cxy where
  toFun ψ := ⟨(ψ (xHat q), ψ (yHat q)), by
    have hm : ψ (xHat q) * ψ (yHat q) = q⁻¹ * (ψ (yHat q) * ψ (xHat q)) := by
      have hxy := congrArg ψ (xHat_mul_yHat q)
      simpa [map_mul, map_smul, smul_eq_mul] using hxy
    have hdiff : (1 - q⁻¹) * (ψ (xHat q) * ψ (yHat q)) = 0 := by
      calc (1 - q⁻¹) * (ψ (xHat q) * ψ (yHat q))
        _ = ψ (xHat q) * ψ (yHat q) - q⁻¹ * (ψ (yHat q) * ψ (xHat q)) := by ring
        _ = 0 := sub_eq_zero.mpr hm
    have hne : (1 : ℂ) - q⁻¹ ≠ 0 := by
      intro h
      apply hq1
      have h' : q⁻¹ = 1 := (sub_eq_zero.mp h).symm
      exact inv_injective (by simpa using h')
    exact (mul_eq_zero.mp hdiff).resolve_left hne⟩
  invFun z :=
    let χ := ArensMichael.characterSpaceEquiv (isEnvelope_toQuantumPlaneAnalytic q)
    let f0 : DiscreteQuantumPlane q →ₐ[ℂ] ℂ :=
      DiscreteQuantumPlane.lift z.1.1 z.1.2 (by
        have h0 : z.1.1 * z.1.2 = 0 := z.2
        have h1 : z.1.2 * z.1.1 = 0 := by rw [mul_comm, h0]
        simp [h0, h1])
    let φ0 : WeakDual.characterSpace ℂ (DiscreteQuantumPlane q) :=
      { val := StrongDual.toWeakDual ⟨f0.toLinearMap, continuous_of_discreteTopology⟩
        property := by
          rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
          exact ⟨map_one f0, map_mul f0⟩ }
    χ.symm φ0
  left_inv ψ := by
    ext a
    have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := ℂ)
    let ψH : QuantumPlaneAnalytic q →A[ℂ] ℂ :=
      ⟨WeakDual.CharacterSpace.toAlgHom ψ, map_continuous ψ⟩
    let f0 : DiscreteQuantumPlane q →ₐ[ℂ] ℂ :=
      DiscreteQuantumPlane.lift (ψ (xHat q)) (ψ (yHat q)) (by
        have hm : ψ (xHat q) * ψ (yHat q) = q⁻¹ * (ψ (yHat q) * ψ (xHat q)) := by
          have hxy := congrArg ψ (xHat_mul_yHat q)
          simpa [map_mul, map_smul, smul_eq_mul] using hxy
        simpa [smul_eq_mul] using hm)
    let φ0 : WeakDual.characterSpace ℂ (DiscreteQuantumPlane q) :=
      { val := StrongDual.toWeakDual ⟨f0.toLinearMap, continuous_of_discreteTopology⟩
        property := by
          rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
          exact ⟨map_one f0, map_mul f0⟩ }
    let RHS := (ArensMichael.characterSpaceEquiv (isEnvelope_toQuantumPlaneAnalytic q)).symm φ0
    let RHSH : QuantumPlaneAnalytic q →A[ℂ] ℂ :=
      ⟨WeakDual.CharacterSpace.toAlgHom RHS, map_continuous RHS⟩
    suffices h : RHSH = ψH from DFunLike.congr_fun h a
    apply (isEnvelope_toQuantumPlaneAnalytic q).algHom_ext
    apply DiscreteQuantumPlane.algHom_ext
    · change RHS ((toQuantumPlaneAnalytic q) (DiscreteQuantumPlane.x q)) =
        ψ ((toQuantumPlaneAnalytic q) (DiscreteQuantumPlane.x q))
      dsimp [RHS]
      rw [ArensMichael.characterSpaceEquiv_symm_apply_comp]
      change f0 (DiscreteQuantumPlane.x q) = ψ (xHat q)
      simp [f0]
    · change RHS ((toQuantumPlaneAnalytic q) (DiscreteQuantumPlane.y q)) =
        ψ ((toQuantumPlaneAnalytic q) (DiscreteQuantumPlane.y q))
      dsimp [RHS]
      rw [ArensMichael.characterSpaceEquiv_symm_apply_comp]
      change f0 (DiscreteQuantumPlane.y q) = ψ (yHat q)
      simp [f0]
  right_inv z := by
    ext
    · change ((ArensMichael.characterSpaceEquiv
        (isEnvelope_toQuantumPlaneAnalytic q)).symm _ (xHat q)) = z.1.1
      dsimp [xHat]
      rw [ArensMichael.characterSpaceEquiv_symm_apply_comp]
      change (DiscreteQuantumPlane.lift _ _ _) (DiscreteQuantumPlane.x q) = _
      simp
    · change ((ArensMichael.characterSpaceEquiv
        (isEnvelope_toQuantumPlaneAnalytic q)).symm _ (yHat q)) = z.1.2
      dsimp [yHat]
      rw [ArensMichael.characterSpaceEquiv_symm_apply_comp]
      change (DiscreteQuantumPlane.lift _ _ _) (DiscreteQuantumPlane.y q) = _
      simp

/-- Left multiplication by `xHat q` on a continuous left `QuantumPlaneAnalytic q`-module `X`. -/
noncomputable def leftOpX (q : ℂ) (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] : X →L[ℂ] X where
  toFun ξ := xHat q • ξ
  map_add' _ _ := smul_add _ _ _
  map_smul' c ξ := by simp only [RingHom.id_apply]; exact smul_comm _ _ _
  cont := continuous_const.smul continuous_id

/-- Left multiplication by `yHat q` on a continuous left `QuantumPlaneAnalytic q`-module `X`. -/
noncomputable def leftOpY (q : ℂ) (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] : X →L[ℂ] X where
  toFun ξ := yHat q • ξ
  map_add' _ _ := smul_add _ _ _
  map_smul' c ξ := by simp only [RingHom.id_apply]; exact smul_comm _ _ _
  cont := continuous_const.smul continuous_id

@[simp] theorem leftOpX_apply (q : ℂ) {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (ξ : X) :
    leftOpX q X ξ = xHat q • ξ := by rfl

@[simp] theorem leftOpY_apply (q : ℂ) {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (ξ : X) :
    leftOpY q X ξ = yHat q • ξ := by rfl

theorem leftOpX_comp_leftOpY (q : ℂ) (X : Type*) [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X]
    [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    (leftOpX q X).comp (leftOpY q X) = q⁻¹ • (leftOpY q X).comp (leftOpX q X) := by
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, smul_apply, leftOpX_apply,
    leftOpY_apply, ← mul_smul, xHat_mul_yHat, smul_assoc]

/-- Continuous algebra homomorphism $\mathcal{O}_q(\mathbb{C}^2) \to \mathcal{B}(X)$ induced by
a Banach-space operator pair `(T, S)` satisfying `T ∘ S = q⁻¹ • S ∘ T`. -/
noncomputable def moduleActionHom {q : ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    QuantumPlaneAnalytic q →A[ℂ] (X →L[ℂ] X) :=
  have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := X →L[ℂ] X)
  let f0 : DiscreteQuantumPlane q →ₐ[ℂ] (X →L[ℂ] X) :=
    DiscreteQuantumPlane.lift T S (by simpa [ContinuousLinearMap.mul_def] using hTS)
  (isEnvelope_toQuantumPlaneAnalytic q).extend (X →L[ℂ] X) f0
    continuous_of_discreteTopology

@[simp] theorem moduleActionHom_xHat {q : ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    moduleActionHom T S hTS (xHat q) = T := by
  have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := X →L[ℂ] X)
  unfold moduleActionHom xHat
  rw [ArensMichael.IsEnvelope.extend_apply]
  exact DiscreteQuantumPlane.lift_x T S _

@[simp] theorem moduleActionHom_yHat {q : ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    moduleActionHom T S hTS (yHat q) = S := by
  have := IsArensMichaelAlgebra.of_normed (𝕜 := ℂ) (A := X →L[ℂ] X)
  unfold moduleActionHom yHat
  rw [ArensMichael.IsEnvelope.extend_apply]
  exact DiscreteQuantumPlane.lift_y T S _

/-- Wrapper equipping a Banach space `X` with the continuous left $\mathcal{O}_q(\mathbb{C}^2)$-
module structure generated by an operator pair `(T, S)` with `T ∘ S = q⁻¹ • S ∘ T`. -/
@[ext] structure QuantumPlaneModuleOfPair {q : ℂ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) where
  /-- Underlying Banach-space vector. -/
  toVal : X

namespace QuantumPlaneModuleOfPair

variable {q : ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {T S : X →L[ℂ] X} {hTS : T.comp S = q⁻¹ • S.comp T}

instance instNormedAddCommGroup :
    NormedAddCommGroup (QuantumPlaneModuleOfPair T S hTS) where
  __ := Equiv.addCommGroup
    (show QuantumPlaneModuleOfPair T S hTS ≃ X from ⟨toVal, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  norm x := ‖x.toVal‖
  toMetricSpace := MetricSpace.induced toVal (fun _ _ h ↦ congrArg mk h) inferInstance
  dist_eq x y := dist_eq_norm_neg_add x.toVal y.toVal

instance instNormedSpace : NormedSpace ℂ (QuantumPlaneModuleOfPair T S hTS) where
  smul c x := ⟨c • x.toVal⟩
  one_smul x := congrArg mk (one_smul _ x.toVal)
  mul_smul _ _ x := congrArg mk (mul_smul _ _ x.toVal)
  smul_zero c := congrArg mk (smul_zero c)
  zero_smul x := congrArg mk (zero_smul _ x.toVal)
  smul_add _ _ _ := congrArg mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg mk (add_smul _ _ _)
  norm_smul_le c x := norm_smul_le c x.toVal

/-- Canonical linear isometry `QuantumPlaneModuleOfPair T S hTS ≃ₗᵢ[ℂ] X`. -/
def linearIsometryEquiv : QuantumPlaneModuleOfPair T S hTS ≃ₗᵢ[ℂ] X where
  toFun := toVal
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (QuantumPlaneModuleOfPair T S hTS) :=
  linearIsometryEquiv.toIsometryEquiv.completeSpace

@[simp] theorem toVal_zero : (0 : QuantumPlaneModuleOfPair T S hTS).toVal = 0 := by rfl
@[simp] theorem toVal_add (x y : QuantumPlaneModuleOfPair T S hTS) :
    (x + y).toVal = x.toVal + y.toVal := by rfl
@[simp] theorem toVal_sub (x y : QuantumPlaneModuleOfPair T S hTS) :
    (x - y).toVal = x.toVal - y.toVal := by rfl
@[simp] theorem toVal_neg (x : QuantumPlaneModuleOfPair T S hTS) :
    (-x).toVal = -x.toVal := by rfl
@[simp] theorem toVal_smul (c : ℂ) (x : QuantumPlaneModuleOfPair T S hTS) :
    (c • x).toVal = c • x.toVal := by rfl

@[simp] theorem linearIsometryEquiv_apply (x : QuantumPlaneModuleOfPair T S hTS) :
    linearIsometryEquiv x = x.toVal := by rfl

@[simp] theorem linearIsometryEquiv_symm_apply (x : X) :
    (linearIsometryEquiv (T := T) (S := S) (hTS := hTS)).symm x = ⟨x⟩ := by rfl

noncomputable instance instSMulAnalytic :
    SMul (QuantumPlaneAnalytic q) (QuantumPlaneModuleOfPair T S hTS) where
  smul a x := ⟨(moduleActionHom T S hTS a) x.toVal⟩

@[simp] theorem smul_toVal (a : QuantumPlaneAnalytic q)
    (x : QuantumPlaneModuleOfPair T S hTS) :
    (a • x).toVal = (moduleActionHom T S hTS a) x.toVal := by rfl

noncomputable instance instModuleAnalytic :
    Module (QuantumPlaneAnalytic q) (QuantumPlaneModuleOfPair T S hTS) where
  one_smul x := congrArg mk (by simp)
  mul_smul a b x := congrArg mk (by simp [map_mul, ContinuousLinearMap.mul_def])
  smul_zero a := congrArg mk (by simp [map_zero])
  smul_add a x y := congrArg mk (by simp [map_add])
  zero_smul x := congrArg mk (by simp)
  add_smul a b x := congrArg mk (by simp)

instance instIsScalarTower :
    IsScalarTower ℂ (QuantumPlaneAnalytic q) (QuantumPlaneModuleOfPair T S hTS) where
  smul_assoc c a x := congrArg mk (by
    change (moduleActionHom T S hTS (c • a)) x.toVal = c • ((moduleActionHom T S hTS a) x.toVal)
    rw [map_smul, smul_apply])

instance instContinuousSMulAnalytic :
    ContinuousSMul (QuantumPlaneAnalytic q) (QuantumPlaneModuleOfPair T S hTS) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ?_
    have hev : Continuous (fun p : (X →L[ℂ] X) × X ↦ p.1 p.2) :=
      IsBoundedBilinearMap.continuous (𝕜 := ℂ)
        { add_left := fun _ _ _ ↦ rfl
          smul_left := fun _ _ _ ↦ rfl
          add_right := fun f _ _ ↦ f.map_add _ _
          smul_right := fun c f x ↦ f.map_smul c x
          bound := ⟨1, zero_lt_one, fun f x ↦ by simpa using f.le_opNorm x⟩ }
    exact hev.comp (((moduleActionHom T S hTS).continuous.comp continuous_fst).prodMk
      (linearIsometryEquiv.continuous.comp continuous_snd))

theorem leftOpX_toVal (x : QuantumPlaneModuleOfPair T S hTS) :
    (leftOpX q (QuantumPlaneModuleOfPair T S hTS) x).toVal = T x.toVal := by
  simp

theorem leftOpY_toVal (x : QuantumPlaneModuleOfPair T S hTS) :
    (leftOpY q (QuantumPlaneModuleOfPair T S hTS) x).toVal = S x.toVal := by
  simp

end QuantumPlaneModuleOfPair

end QuantumPlane

section ComplexesAndSpectra

noncomputable section

private theorem q_pseudo_comm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X]
    (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    T.comp S = S.comp (q⁻¹ • T) := by
  rw [ContinuousLinearMap.comp_smul, hTS]

private theorem q_right_pseudo_comm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X]
    {q : ℂ} (hq0 : q ≠ 0) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    S.comp T = T.comp (q • S) := by
  have h : q • T.comp S = S.comp T := by
    rw [hTS, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  rw [ContinuousLinearMap.comp_smul, ← h]

private theorem q_koszul_comm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X]
    {q : ℂ} (hq0 : q ≠ 0) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    S.comp T = q • T.comp S := by
  rw [hTS, smul_smul, mul_inv_cancel₀ hq0, one_smul]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

/-- Three-term complex $\mathcal{L}_\lambda(T, S; C) : 0 \to X \xrightarrow{l_\lambda^0} X \oplus X
\xrightarrow{l_\lambda^1} X \to 0$ associated to a pseudo-commuting triple `T ∘ S = S ∘ C`. -/
def pseudoCommutingComplex (T S C : X →L[ℂ] X) (hcomm : T.comp S = S.comp C) (lam : ℂ) :
    BanachComplex.ThreeTermComplex ℂ X (X × X) X where
  d0 := S.prod (lam • 1 - C)
  d1 := (lam • 1 - T).comp (.fst ℂ X X) - S.comp (.snd ℂ X X)
  d1_comp_d0 := by
    ext x
    have hc := DFunLike.congr_fun hcomm x
    simp only [ContinuousLinearMap.comp_apply, zero_apply, sub_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, one_apply_eq_self] at hc ⊢
    rw [map_sub, map_smul, hc]
    abel

@[simp] theorem pseudoCommutingComplex_d0 (T S C : X →L[ℂ] X) (hcomm : T.comp S = S.comp C)
    (lam : ℂ) (x : X) :
    (pseudoCommutingComplex T S C hcomm lam).d0 x = (S x, lam • x - C x) := by
  simp [pseudoCommutingComplex]

@[simp] theorem pseudoCommutingComplex_d1 (T S C : X →L[ℂ] X) (hcomm : T.comp S = S.comp C)
    (lam : ℂ) (p : X × X) :
    (pseudoCommutingComplex T S C hcomm lam).d1 p = lam • p.1 - T p.1 - S p.2 := by
  simp [pseudoCommutingComplex]

/-- Left spectrum $\sigma_l(T, S; C)$ of a pseudo-commuting pair `T ∘ S = S ∘ C`. -/
def pseudoCommutingSpectrum (T S C : X →L[ℂ] X) (hcomm : T.comp S = S.comp C) : Set ℂ :=
  BanachComplex.taylorSpectrum (pseudoCommutingComplex T S C hcomm)

@[simp] theorem mem_pseudoCommutingSpectrum_iff (T S C : X →L[ℂ] X)
    (hcomm : T.comp S = S.comp C) (lam : ℂ) :
    lam ∈ pseudoCommutingSpectrum T S C hcomm ↔
      ¬ (pseudoCommutingComplex T S C hcomm lam).IsExact :=
  BanachComplex.mem_taylorSpectrum_iff _ lam

/-- Parametrized left complex $\mathcal{L}_\lambda(T, S)$ with $C = q^{-1} T$. -/
def leftComplex (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (lam : ℂ) :
    BanachComplex.ThreeTermComplex ℂ X (X × X) X :=
  pseudoCommutingComplex T S (q⁻¹ • T) (q_pseudo_comm q T S hTS) lam

/-- Parametrized right complex $\mathcal{R}_\mu(T, S) = \mathcal{L}_\mu(S, T)$ with $C = q S$. -/
def rightComplex (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (mu : ℂ) : BanachComplex.ThreeTermComplex ℂ X (X × X) X :=
  pseudoCommutingComplex S T (q • S) (q_right_pseudo_comm hq0 T S hTS) mu

/-- Parametrized quantum-plane Koszul complex $\mathcal{K}((T, S), \gamma)$ over
$\gamma \in \mathbb{C}_{xy}$. -/
def quantumKoszulComplex (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (γ : cxy) : BanachComplex.ThreeTermComplex ℂ X (X × X) X where
  d0 := (γ.1.2 • 1 - q • S).prod (T - (q * γ.1.1) • 1)
  d1 := (T - γ.1.1 • 1).comp (.fst ℂ X X) + (S - γ.1.2 • 1).comp (.snd ℂ X X)
  d1_comp_d0 := by
    ext x
    have hcomm := DFunLike.congr_fun (q_koszul_comm hq0 T S hTS) x
    have hxy : γ.1.1 * γ.1.2 = 0 := γ.2
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, one_apply_eq_self, zero_apply] at hcomm ⊢
    simp only [map_sub, map_smul, smul_sub]
    rw [hcomm, ← mul_smul γ.1.1 q, mul_comm γ.1.1 q, mul_smul q γ.1.1,
      ← mul_smul γ.1.1 γ.1.2 x, hxy, zero_smul,
      ← mul_smul γ.1.2 (q * γ.1.1) x, show γ.1.2 * (q * γ.1.1) = q * (γ.1.1 * γ.1.2) by ring,
      hxy, mul_zero, zero_smul]
    abel

@[simp] theorem leftComplex_d0 (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (lam : ℂ) (x : X) : (leftComplex q T S hTS lam).d0 x = (S x, lam • x - q⁻¹ • T x) := by
  simp [leftComplex]

@[simp] theorem leftComplex_d1 (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (lam : ℂ) (p : X × X) : (leftComplex q T S hTS lam).d1 p = lam • p.1 - T p.1 - S p.2 := by
  simp [leftComplex]

@[simp] theorem rightComplex_d0 (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (mu : ℂ) (x : X) :
    (rightComplex q T S hTS hq0 mu).d0 x = (T x, mu • x - q • S x) := by
  simp [rightComplex]

@[simp] theorem rightComplex_d1 (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (mu : ℂ) (p : X × X) :
    (rightComplex q T S hTS hq0 mu).d1 p = mu • p.1 - S p.1 - T p.2 := by
  simp [rightComplex]

@[simp] theorem quantumKoszulComplex_d0 (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (γ : cxy) (x : X) :
    (quantumKoszulComplex q T S hTS hq0 γ).d0 x =
      (γ.1.2 • x - q • S x, T x - (q * γ.1.1) • x) := by
  simp [quantumKoszulComplex]

@[simp] theorem quantumKoszulComplex_d1 (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (γ : cxy) (p : X × X) :
    (quantumKoszulComplex q T S hTS hq0 γ).d1 p =
      (T p.1 - γ.1.1 • p.1) + (S p.2 - γ.1.2 • p.2) := by
  simp [quantumKoszulComplex]

/-- Left spectrum $\sigma_l(T, S)$. -/
def leftSpectrum (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) : Set ℂ :=
  BanachComplex.taylorSpectrum (leftComplex q T S hTS)

/-- Right spectrum $\sigma_r(T, S)$. -/
def rightSpectrum (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) : Set ℂ :=
  BanachComplex.taylorSpectrum (rightComplex q T S hTS hq0)

/-- Joint Taylor spectrum $\sigma(T, S) \subseteq \mathbb{C}_{xy}$. -/
def jointSpectrum (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) : Set (ℂ × ℂ) :=
  Subtype.val '' BanachComplex.taylorSpectrum (quantumKoszulComplex q T S hTS hq0)

/-- Horizontal slice $\sigma_x(T, S) = \sigma(T, S) \cap \mathbb{C}_x$. -/
def sigmaX (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    Set (ℂ × ℂ) :=
  jointSpectrum q T S hTS hq0 ∩ cx

/-- Vertical slice $\sigma_y(T, S) = \sigma(T, S) \cap \mathbb{C}_y$. -/
def sigmaY (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    Set (ℂ × ℂ) :=
  jointSpectrum q T S hTS hq0 ∩ cy

/-- Joint essential spectrum $\sigma_e(T, S) \subseteq \mathbb{C}_{xy}$. -/
def jointEssentialSpectrum (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) : Set (ℂ × ℂ) :=
  Subtype.val '' BanachComplex.essentialSpectrum (quantumKoszulComplex q T S hTS hq0)

/-- Joint cohomology support $\Sigma^n(T, S) \subseteq \mathbb{C}_{xy}$. -/
def jointSigma (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) : Set (ℂ × ℂ) :=
  Subtype.val '' BanachComplex.cohomologySupport (quantumKoszulComplex q T S hTS hq0) n

/-- Joint Slodkowski lower spectrum $\sigma^{\pi, n}(T, S) \subseteq \mathbb{C}_{xy}$. -/
def jointSlodkowskiPi (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) : Set (ℂ × ℂ) :=
  Subtype.val '' BanachComplex.slodkowskiPi (quantumKoszulComplex q T S hTS hq0) n

/-- Joint Slodkowski upper spectrum $\sigma^{\delta, n}(T, S) \subseteq \mathbb{C}_{xy}$. -/
def jointSlodkowskiDelta (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) : Set (ℂ × ℂ) :=
  Subtype.val '' BanachComplex.slodkowskiDelta (quantumKoszulComplex q T S hTS hq0) n

/-- Left cohomology support $\Sigma_l^n(T, S) \subseteq \mathbb{C}$. -/
def leftSigma (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (n : ℕ) : Set ℂ :=
  BanachComplex.cohomologySupport (leftComplex q T S hTS) n

/-- Left Slodkowski $\pi$-spectrum $\sigma_l^{\pi, n}(T, S) \subseteq \mathbb{C}$. -/
def leftSlodkowskiPi (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (n : ℕ) : Set ℂ :=
  BanachComplex.slodkowskiPi (leftComplex q T S hTS) n

/-- Left Slodkowski $\delta$-spectrum $\sigma_l^{\delta, n}(T, S) \subseteq \mathbb{C}$. -/
def leftSlodkowskiDelta (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (n : ℕ) : Set ℂ :=
  BanachComplex.slodkowskiDelta (leftComplex q T S hTS) n

/-- Right cohomology support $\Sigma_r^n(T, S) \subseteq \mathbb{C}$. -/
def rightSigma (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) : Set ℂ :=
  BanachComplex.cohomologySupport (rightComplex q T S hTS hq0) n

/-- Right Slodkowski $\pi$-spectrum $\sigma_r^{\pi, n}(T, S) \subseteq \mathbb{C}$. -/
def rightSlodkowskiPi (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) : Set ℂ :=
  BanachComplex.slodkowskiPi (rightComplex q T S hTS hq0) n

/-- Right Slodkowski $\delta$-spectrum $\sigma_r^{\delta, n}(T, S) \subseteq \mathbb{C}$. -/
def rightSlodkowskiDelta (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) : Set ℂ :=
  BanachComplex.slodkowskiDelta (rightComplex q T S hTS hq0) n

theorem leftSpectrum_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) :
    leftSpectrum q T S hTS = BanachComplex.taylorSpectrum (leftComplex q T S hTS) := by rfl

theorem leftSpectrum_eq_pseudoCommutingSpectrum (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) :
    leftSpectrum q T S hTS =
      pseudoCommutingSpectrum T S (q⁻¹ • T) (by rw [ContinuousLinearMap.comp_smul, hTS]) := by
  rfl

theorem rightSpectrum_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) :
    rightSpectrum q T S hTS hq0 = BanachComplex.taylorSpectrum (rightComplex q T S hTS hq0) := by
  rfl

theorem rightSpectrum_eq_pseudoCommutingSpectrum (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    rightSpectrum q T S hTS hq0 =
      pseudoCommutingSpectrum S T (q • S) (by
        have h : q • T.comp S = S.comp T := by
          rw [hTS, smul_smul, mul_inv_cancel₀ hq0, one_smul]
        rw [ContinuousLinearMap.comp_smul, ← h]) := by
  rfl

theorem jointSpectrum_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) :
    jointSpectrum q T S hTS hq0 =
      Subtype.val '' BanachComplex.taylorSpectrum (quantumKoszulComplex q T S hTS hq0) := by
  rfl

theorem sigmaX_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    sigmaX q T S hTS hq0 = jointSpectrum q T S hTS hq0 ∩ cx := by rfl

theorem sigmaY_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    sigmaY q T S hTS hq0 = jointSpectrum q T S hTS hq0 ∩ cy := by rfl

theorem jointEssentialSpectrum_def (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    jointEssentialSpectrum q T S hTS hq0 =
      Subtype.val '' BanachComplex.essentialSpectrum (quantumKoszulComplex q T S hTS hq0) := by
  rfl

theorem jointSigma_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) :
    jointSigma q T S hTS hq0 n =
      Subtype.val '' BanachComplex.cohomologySupport (quantumKoszulComplex q T S hTS hq0) n := by
  rfl

theorem jointSlodkowskiPi_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) :
    jointSlodkowskiPi q T S hTS hq0 n =
      Subtype.val '' BanachComplex.slodkowskiPi (quantumKoszulComplex q T S hTS hq0) n := by
  rfl

theorem jointSlodkowskiDelta_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) :
    jointSlodkowskiDelta q T S hTS hq0 n =
      Subtype.val '' BanachComplex.slodkowskiDelta (quantumKoszulComplex q T S hTS hq0) n := by
  rfl

theorem leftSigma_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (n : ℕ) :
    leftSigma q T S hTS n = BanachComplex.cohomologySupport (leftComplex q T S hTS) n := by rfl

theorem leftSlodkowskiPi_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (n : ℕ) :
    leftSlodkowskiPi q T S hTS n = BanachComplex.slodkowskiPi (leftComplex q T S hTS) n := by rfl

theorem leftSlodkowskiDelta_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (n : ℕ) :
    leftSlodkowskiDelta q T S hTS n =
      BanachComplex.slodkowskiDelta (leftComplex q T S hTS) n := by
  rfl

theorem rightSigma_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) :
    rightSigma q T S hTS hq0 n =
      BanachComplex.cohomologySupport (rightComplex q T S hTS hq0) n := by
  rfl

theorem rightSlodkowskiPi_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) :
    rightSlodkowskiPi q T S hTS hq0 n =
      BanachComplex.slodkowskiPi (rightComplex q T S hTS hq0) n := by
  rfl

theorem rightSlodkowskiDelta_def (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (n : ℕ) :
    rightSlodkowskiDelta q T S hTS hq0 n =
      BanachComplex.slodkowskiDelta (rightComplex q T S hTS hq0) n := by
  rfl

@[simp] theorem mem_jointSpectrum_iff (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (z : ℂ × ℂ) :
    z ∈ jointSpectrum q T S hTS hq0 ↔
      ∃ hz : z ∈ cxy, ¬ (quantumKoszulComplex q T S hTS hq0 ⟨z, hz⟩).IsExact := by
  simp [jointSpectrum, Subtype.exists]

theorem jointSpectrum_subset_cxy (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    jointSpectrum q T S hTS hq0 ⊆ cxy := fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ γ.2

theorem jointSpectrum_eq_sigmaX_union_sigmaY (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    jointSpectrum q T S hTS hq0 = sigmaX q T S hTS hq0 ∪ sigmaY q T S hTS hq0 := by
  ext z
  simp only [sigmaX, sigmaY, Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro hz
    have hxy : z ∈ cxy := jointSpectrum_subset_cxy q T S hTS hq0 hz
    rw [cxy_eq_cx_union_cy] at hxy
    rcases hxy with hx | hy
    · exact Or.inl ⟨hz, hx⟩
    · exact Or.inr ⟨hz, hy⟩
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz

end

end ComplexesAndSpectra

section ResolventAndDisks

noncomputable section

/-- The resolvent set $\mathrm{res}(X) \subseteq \mathbb{C}_{xy}$ of a continuous left
$\mathcal{O}_q(\mathbb{C}^2)$-module `X`: characters $\gamma \in \mathbb{C}_{xy}$ satisfying
$\mathrm{Tor}_k^{\mathcal{O}_q(\mathbb{C}^2)}(\mathbb{C}(\gamma), X) = \{0\}$ for all
$k \in \mathbb{N}$. -/
def resolventSet (q : ℂ) (X : Type*) [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] : Set (ℂ × ℂ) :=
  {z | ∃ hz : z ∈ cxy, ∀ k : ℕ,
    let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
    let _ : ContinuousSMul (QuantumPlaneAnalytic q)ᵐᵒᵖ
        (ArensMichael.CharacterModule γ) :=
      ArensMichael.CharacterModule.continuousSMul_op
        (charAlgHom q z hz).continuous
    Subsingleton (LocallyConvex.tor ℂ (QuantumPlaneAnalytic q)
      (ArensMichael.CharacterModule γ) X k)}

@[simp] theorem mem_resolventSet_iff (q : ℂ) (X : Type*) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [T2Space X] [CompleteSpace X]
    [PolynormableSpace ℂ X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (z : ℂ × ℂ) :
    z ∈ resolventSet q X ↔ ∃ hz : z ∈ cxy, ∀ k : ℕ,
      let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
      let _ : ContinuousSMul (QuantumPlaneAnalytic q)ᵐᵒᵖ
          (ArensMichael.CharacterModule γ) :=
        ArensMichael.CharacterModule.continuousSMul_op
          (charAlgHom q z hz).continuous
      Subsingleton (LocallyConvex.tor ℂ (QuantumPlaneAnalytic q)
        (ArensMichael.CharacterModule γ) X k) := Iff.rfl

/-- Closed disk $\mathbb{D}_r = \{z \in \mathbb{C} : |z| \le r\}$. -/
def closedDisk (r : ℝ) : Set ℂ := Metric.closedBall 0 r

/-- Open disk $\mathbb{D}_r^\circ = \{z \in \mathbb{C} : |z| < r\}$. -/
def openDisk (r : ℝ) : Set ℂ := Metric.ball 0 r

/-- Circle $\partial \mathbb{D}_r = \{z \in \mathbb{C} : |z| = r\}$. -/
def circle (r : ℝ) : Set ℂ := Metric.sphere 0 r

theorem closedDisk_def (r : ℝ) : closedDisk r = Metric.closedBall 0 r := by rfl

theorem openDisk_def (r : ℝ) : openDisk r = Metric.ball 0 r := by rfl

theorem circle_def (r : ℝ) : circle r = Metric.sphere 0 r := by rfl

@[simp] theorem mem_closedDisk_iff (r : ℝ) (z : ℂ) : z ∈ closedDisk r ↔ ‖z‖ ≤ r := by
  simp [closedDisk]

@[simp] theorem mem_openDisk_iff (r : ℝ) (z : ℂ) : z ∈ openDisk r ↔ ‖z‖ < r := by
  simp [openDisk]

@[simp] theorem mem_circle_iff (r : ℝ) (z : ℂ) : z ∈ circle r ↔ ‖z‖ = r := by
  simp [circle]

end

end ResolventAndDisks

end Papers.arxiv_2412_04824
