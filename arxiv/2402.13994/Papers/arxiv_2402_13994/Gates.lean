module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13994.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Quadratic Forms and Elementary Clifford Gates

This module defines symmetric bicharacters `SymBichar G`, quadratic forms `QuadraticFormG G`,
and the elementary Clifford gate families from Section 3 and Section 6 of
`arXiv:2402.13994`:
automorphism gates `autGate`, diagonal and quadratic phase gates `diagPhaseGate` and
`quadPhaseGate`, Fourier transform gates `fourierGate`, and the controlled-$X$ gate `cxGate`.

## Main definitions

* `SymBichar`, `QuadraticFormG`, `QuadraticFormG.bichar`, `dualIsoOfQuad`.
* `autGate`, `diagPhaseGate`, `quadPhaseGate`.
* `IsSymmetricDualIso`, `adjointDualIso`, `fourierGate`.
* `cxAut`, `cxGate`.
-/

public section

namespace Papers.arxiv_2402_13994

open scoped ComplexOrder InnerProductSpace
open Cslib.Quantum

/-! ### Symmetric bicharacters and quadratic forms -/

/-- A symmetric bicharacter $b : G \times G \to \mathbb{C}^\times$. -/
@[ext]
public structure SymBichar (G : Type*) [CommGroup G] where
  /-- Underlying binary function $G \to G \to \mathbb{C}^\times$. -/
  toFun : G → G → ℂˣ
  /-- Homomorphism property in the first argument. -/
  map_mul_left' : ∀ g₁ g₂ h : G, toFun (g₁ * g₂) h = toFun g₁ h * toFun g₂ h
  /-- Symmetry $b(g, h) = b(h, g)$. -/
  symm' : ∀ g h : G, toFun g h = toFun h g

public instance {G : Type*} [CommGroup G] : CoeFun (SymBichar G) (fun _ ↦ G → G → ℂˣ) :=
  ⟨SymBichar.toFun⟩

@[simp]
public theorem SymBichar.map_mul_left {G : Type*} [CommGroup G] (b : SymBichar G) (g₁ g₂ h : G) :
    b (g₁ * g₂) h = b g₁ h * b g₂ h := b.map_mul_left' g₁ g₂ h

public theorem SymBichar.symm {G : Type*} [CommGroup G] (b : SymBichar G) (g h : G) :
    b g h = b h g := b.symm' g h

@[simp]
public theorem SymBichar.map_mul_right {G : Type*} [CommGroup G] (b : SymBichar G) (g h₁ h₂ : G) :
    b g (h₁ * h₂) = b g h₁ * b g h₂ := by
  rw [b.symm, b.map_mul_left, b.symm h₁, b.symm h₂]

@[simp]
public theorem SymBichar.map_one_left {G : Type*} [CommGroup G] (b : SymBichar G) (h : G) :
    b 1 h = 1 := by
  have := b.map_mul_left 1 1 h
  simpa using this.symm

@[simp]
public theorem SymBichar.map_one_right {G : Type*} [CommGroup G] (b : SymBichar G) (g : G) :
    b g 1 = 1 := by
  rw [b.symm, b.map_one_left]

@[simp]
public theorem SymBichar.map_inv_left {G : Type*} [CommGroup G] (b : SymBichar G) (g h : G) :
    b g⁻¹ h = (b g h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← b.map_mul_left, inv_mul_cancel, b.map_one_left]

@[simp]
public theorem SymBichar.map_inv_right {G : Type*} [CommGroup G] (b : SymBichar G) (g h : G) :
    b g h⁻¹ = (b g h)⁻¹ := by
  rw [b.symm, b.map_inv_left, b.symm]

@[simp]
public theorem SymBichar.map_pow_left {G : Type*} [CommGroup G] (b : SymBichar G)
    (g h : G) (n : ℕ) : b (g ^ n) h = (b g h) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, b.map_mul_left, ih]

@[simp]
public theorem SymBichar.map_pow_right {G : Type*} [CommGroup G] (b : SymBichar G)
    (g h : G) (n : ℕ) : b g (h ^ n) = (b g h) ^ n := by
  rw [b.symm, b.map_pow_left, b.symm]

public instance {G : Type*} [CommGroup G] : CommGroup (SymBichar G) where
  one := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  mul b₁ b₂ := ⟨fun g h ↦ b₁ g h * b₂ g h,
    fun g₁ g₂ h ↦ by simp [mul_mul_mul_comm],
    fun g h ↦ by rw [b₁.symm, b₂.symm]⟩
  inv b := ⟨fun g h ↦ (b g h)⁻¹,
    fun g₁ g₂ h ↦ by simp [mul_comm],
    fun g h ↦ by rw [b.symm]⟩
  mul_assoc a b c := SymBichar.ext (funext fun g ↦ funext fun h ↦ mul_assoc (a g h) (b g h) (c g h))
  one_mul a := SymBichar.ext (funext fun g ↦ funext fun h ↦ one_mul (a g h))
  mul_one a := SymBichar.ext (funext fun g ↦ funext fun h ↦ mul_one (a g h))
  inv_mul_cancel a := SymBichar.ext (funext fun g ↦ funext fun h ↦ inv_mul_cancel (a g h))
  mul_comm a b := SymBichar.ext (funext fun g ↦ funext fun h ↦ mul_comm (a g h) (b g h))

@[simp]
public theorem SymBichar.one_apply {G : Type*} [CommGroup G] (g h : G) :
    (1 : SymBichar G) g h = 1 := by
  rfl

@[simp]
public theorem SymBichar.mul_apply {G : Type*} [CommGroup G] (b₁ b₂ : SymBichar G) (g h : G) :
    (b₁ * b₂) g h = b₁ g h * b₂ g h := by
  rfl

@[simp]
public theorem SymBichar.inv_apply {G : Type*} [CommGroup G] (b : SymBichar G) (g h : G) :
    b⁻¹ g h = (b g h)⁻¹ := by
  rfl

/-- The induced character $b(g, -) \in \widehat{G}$ for a symmetric bicharacter $b$. -/
public def SymBichar.toChar {G : Type*} [CommGroup G] (b : SymBichar G) (g : G) : Char G where
  toFun h := b g h
  map_one' := b.map_one_right g
  map_mul' h₁ h₂ := b.map_mul_right g h₁ h₂

@[simp]
public theorem SymBichar.toChar_apply {G : Type*} [CommGroup G] (b : SymBichar G) (g h : G) :
    b.toChar g h = b g h := by
  rfl

/-- The induced homomorphism $\tilde{b} : G \to \widehat{G}$ of a symmetric bicharacter $b$. -/
public def SymBichar.toHom {G : Type*} [CommGroup G] (b : SymBichar G) : G →* Char G where
  toFun := b.toChar
  map_one' := by ext h; simp
  map_mul' g₁ g₂ := by ext h; simp

@[simp]
public theorem SymBichar.toHom_apply {G : Type*} [CommGroup G] (b : SymBichar G) (g h : G) :
    b.toHom g h = b g h := by
  rfl

/-- A (possibly inhomogeneous) quadratic form $\xi : G \to \mathbb{C}^\times$, i.e., a map whose
polarization $b_\xi(g, h) = \xi(gh) / (\xi(g)\xi(h))$ is a character in each component. -/
@[ext]
public structure QuadraticFormG (G : Type*) [CommGroup G] where
  /-- Underlying function $G \to \mathbb{C}^\times$. -/
  toFun : G → ℂˣ
  /-- Homomorphism property of the polarization $b_\xi(-, h)$ in the first argument. -/
  bichar_mul_left' : ∀ g₁ g₂ h : G,
    toFun (g₁ * g₂ * h) * (toFun (g₁ * g₂) * toFun h)⁻¹ =
      (toFun (g₁ * h) * (toFun g₁ * toFun h)⁻¹) * (toFun (g₂ * h) * (toFun g₂ * toFun h)⁻¹)

public instance {G : Type*} [CommGroup G] : FunLike (QuadraticFormG G) G ℂˣ where
  coe := QuadraticFormG.toFun
  coe_injective _ _ h := QuadraticFormG.ext h

/-- The symmetric bicharacter $b_\xi(g, h) = \xi(gh) / (\xi(g)\xi(h))$ associated to $\xi$. -/
public def QuadraticFormG.bichar {G : Type*} [CommGroup G] (ξ : QuadraticFormG G) :
    SymBichar G where
  toFun g h := ξ (g * h) * (ξ g * ξ h)⁻¹
  map_mul_left' := ξ.bichar_mul_left'
  symm' g h := by rw [mul_comm g h, mul_comm (ξ g) (ξ h)]

@[simp]
public theorem QuadraticFormG.bichar_apply {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (g h : G) :
    ξ.bichar g h = ξ (g * h) * (ξ g * ξ h)⁻¹ := by
  rfl

/-- Every quadratic form automatically satisfies $\xi(1) = 1$. -/
@[simp]
public theorem QuadraticFormG.map_one {G : Type*} [CommGroup G] (ξ : QuadraticFormG G) :
    ξ 1 = 1 := by
  have h := ξ.bichar.map_one_left 1
  simpa [QuadraticFormG.bichar_apply] using h

/-- Power formula $\xi(g^n) = \xi(g)^n \cdot b_\xi(g, g)^{n(n-1)/2}$. -/
public theorem QuadraticFormG.map_pow {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (g : G) (n : ℕ) :
    ξ (g ^ n) = ξ g ^ n * ξ.bichar g g ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ξ (g ^ k * g) = ξ (g ^ k) * ξ g * ξ.bichar (g ^ k) g := by
      rw [QuadraticFormG.bichar_apply, mul_comm (ξ (g ^ k * g)), ← mul_assoc, mul_inv_cancel,
        one_mul]
    rw [pow_succ, hstep, ih, ξ.bichar.map_pow_left, pow_succ]
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) * m / 2 + (m + 1) = ((m + 1) * m + 2 * (m + 1)) / 2 := by
          omega
        have h2 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h1, h2]
    rw [Nat.add_sub_cancel, htri, pow_add]
    ac_rfl

/-- Every value of a quadratic form on a finite abelian group is a $(2 \cdot |G|)$-th root of
unity. -/
public theorem QuadraticFormG.mem_rootsOfUnity {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (g : G) :
    ξ g ∈ rootsOfUnity (2 * Fintype.card G) ℂ := by
  have : NeZero (2 * Fintype.card G) := ⟨by positivity⟩
  rw [_root_.mem_rootsOfUnity]
  have h1 := ξ.map_pow g (2 * Fintype.card G)
  have hpow : g ^ (2 * Fintype.card G) = 1 := by
    rw [mul_comm, pow_mul, pow_card_eq_one, one_pow]
  rw [hpow, ξ.map_one] at h1
  have hcard : ξ.bichar g g ^ Fintype.card G = 1 := by
    rw [← ξ.bichar.map_pow_left, pow_card_eq_one, ξ.bichar.map_one_left]
  have hdiv : Fintype.card G ∣ (2 * Fintype.card G) * (2 * Fintype.card G - 1) / 2 := by
    refine ⟨2 * Fintype.card G - 1, ?_⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨m, hm⟩ := hdiv
  rw [hm, pow_mul (ξ.bichar g g), hcard, one_pow, mul_one] at h1
  exact h1.symm

/-- Every value of a quadratic form on a finite abelian group has unit modulus. -/
public theorem QuadraticFormG.norm_apply {G : Type*} [CommGroup G] [Finite G]
    (ξ : QuadraticFormG G) (g : G) : ‖(ξ g : ℂ)‖ = 1 := by
  let _ := Fintype.ofFinite G
  have : NeZero (2 * Fintype.card G) := ⟨by positivity⟩
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (ξ.mem_rootsOfUnity g)

/-- Complex conjugation of a quadratic form value equals its inverse. -/
public theorem QuadraticFormG.star_apply {G : Type*} [CommGroup G] [Finite G]
    (ξ : QuadraticFormG G) (g : G) : star (ξ g : ℂ) = ((ξ g)⁻¹ : ℂˣ) := by
  let _ := Fintype.ofFinite G
  have : NeZero (2 * Fintype.card G) := ⟨by positivity⟩
  simpa using Complex.conj_rootsOfUnity (ξ.mem_rootsOfUnity g)

/-- Quadratic form value viewed in `Circle`. -/
public def QuadraticFormG.toCircle {G : Type*} [CommGroup G] [Finite G]
    (ξ : QuadraticFormG G) (g : G) : Circle :=
  ⟨(ξ g : ℂ), by
    change (ξ g : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact ξ.norm_apply g⟩

@[simp]
public theorem QuadraticFormG.coe_toCircle {G : Type*} [CommGroup G] [Finite G]
    (ξ : QuadraticFormG G) (g : G) : (ξ.toCircle g : ℂ) = (ξ g : ℂ) := by
  rfl

public instance {G : Type*} [CommGroup G] : CommGroup (QuadraticFormG G) where
  one := ⟨fun _ ↦ 1, fun _ _ _ ↦ by simp⟩
  mul ξ₁ ξ₂ := ⟨fun g ↦ ξ₁ g * ξ₂ g, fun g₁ g₂ h ↦ by
    have h1 := ξ₁.bichar_mul_left' g₁ g₂ h
    have h2 := ξ₂.bichar_mul_left' g₁ g₂ h
    change (ξ₁.toFun (g₁ * g₂ * h) * ξ₂.toFun (g₁ * g₂ * h)) *
        ((ξ₁.toFun (g₁ * g₂) * ξ₂.toFun (g₁ * g₂)) * (ξ₁.toFun h * ξ₂.toFun h))⁻¹ = _
    calc (ξ₁.toFun (g₁ * g₂ * h) * ξ₂.toFun (g₁ * g₂ * h)) *
            ((ξ₁.toFun (g₁ * g₂) * ξ₂.toFun (g₁ * g₂)) * (ξ₁.toFun h * ξ₂.toFun h))⁻¹
        = (ξ₁.toFun (g₁ * g₂ * h) * (ξ₁.toFun (g₁ * g₂) * ξ₁.toFun h)⁻¹) *
            (ξ₂.toFun (g₁ * g₂ * h) * (ξ₂.toFun (g₁ * g₂) * ξ₂.toFun h)⁻¹) := by
          simp only [mul_inv]; ac_rfl
      _ = _ := by rw [h1, h2]; simp only [mul_inv]; ac_rfl⟩
  inv ξ := ⟨fun g ↦ (ξ g)⁻¹, fun g₁ g₂ h ↦ by
    have h1 := ξ.bichar_mul_left' g₁ g₂ h
    have h1' := congrArg Inv.inv h1
    change (ξ.toFun (g₁ * g₂ * h))⁻¹ * ((ξ.toFun (g₁ * g₂))⁻¹ * (ξ.toFun h)⁻¹)⁻¹ =
      ((ξ.toFun (g₁ * h))⁻¹ * ((ξ.toFun g₁)⁻¹ * (ξ.toFun h)⁻¹)⁻¹) *
        ((ξ.toFun (g₂ * h))⁻¹ * ((ξ.toFun g₂)⁻¹ * (ξ.toFun h)⁻¹)⁻¹)
    simpa [mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1'⟩
  mul_assoc a b c := QuadraticFormG.ext (funext fun g ↦ mul_assoc (a g) (b g) (c g))
  one_mul a := QuadraticFormG.ext (funext fun g ↦ one_mul (a g))
  mul_one a := QuadraticFormG.ext (funext fun g ↦ mul_one (a g))
  inv_mul_cancel a := QuadraticFormG.ext (funext fun g ↦ inv_mul_cancel (a g))
  mul_comm a b := QuadraticFormG.ext (funext fun g ↦ mul_comm (a g) (b g))

@[simp]
public theorem QuadraticFormG.one_apply {G : Type*} [CommGroup G] (g : G) :
    (1 : QuadraticFormG G) g = 1 := by
  rfl

@[simp]
public theorem QuadraticFormG.mul_apply {G : Type*} [CommGroup G]
    (ξ₁ ξ₂ : QuadraticFormG G) (g : G) : (ξ₁ * ξ₂) g = ξ₁ g * ξ₂ g := by
  rfl

@[simp]
public theorem QuadraticFormG.inv_apply {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (g : G) : ξ⁻¹ g = (ξ g)⁻¹ := by
  rfl

/-- A quadratic form $\xi$ is non-degenerate if its polarization homomorphism
$g \mapsto b_\xi(g, -)$ is bijective. -/
public def QuadraticFormG.IsNonDegenerate {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) : Prop :=
  Function.Bijective ξ.bichar.toHom

/-- Characterization of non-degeneracy of a quadratic form. -/
public theorem QuadraticFormG.isNonDegenerate_iff {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) : ξ.IsNonDegenerate ↔ Function.Bijective ξ.bichar.toHom :=
  Iff.rfl

/-- The isomorphism $i_\xi : \widehat{G} \xrightarrow{\sim} G$ associated to a non-degenerate
quadratic form $\xi$, characterized by $\xi(g)\xi(i_\xi(\chi))/\xi(g i_\xi(\chi)) = \chi(g)$. -/
public noncomputable def dualIsoOfQuad {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) : Char G ≃* G :=
  (MulEquiv.inv (Char G)).trans (MulEquiv.ofBijective ξ.bichar.toHom hξ).symm

/-- Defining relation of $i_\xi$:
$\xi(g) \xi(i_\xi(\chi)) (\xi(g \cdot i_\xi(\chi)))^{-1} = \chi(g)$. -/
public theorem dualIsoOfQuad_spec {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) (g : G) (χ : Char G) :
    ξ g * ξ (dualIsoOfQuad ξ hξ χ) * (ξ (g * dualIsoOfQuad ξ hξ χ))⁻¹ = χ g := by
  have hb : ξ.bichar (dualIsoOfQuad ξ hξ χ) g = (χ g)⁻¹ := by
    have heval : ξ.bichar.toHom (dualIsoOfQuad ξ hξ χ) = χ⁻¹ := by
      unfold dualIsoOfQuad
      change (MulEquiv.ofBijective ξ.bichar.toHom hξ)
        ((MulEquiv.ofBijective ξ.bichar.toHom hξ).symm χ⁻¹) = χ⁻¹
      exact MulEquiv.apply_symm_apply _ _
    have := congrArg (fun φ : Char G ↦ φ g) heval
    simpa using this
  rw [ξ.bichar.symm, QuadraticFormG.bichar_apply] at hb
  have hinv := congrArg Inv.inv hb
  simpa [mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv

/-- Equivalent multiplicative form of the defining relation of $i_\xi$:
$\xi(g \cdot i_\xi(\chi)) = \xi(g) \xi(i_\xi(\chi)) \chi(g)^{-1}$. -/
public theorem quad_mul_dualIsoOfQuad {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) (g : G) (χ : Char G) :
    ξ (g * dualIsoOfQuad ξ hξ χ) = ξ g * ξ (dualIsoOfQuad ξ hξ χ) * (χ g)⁻¹ := by
  have h := dualIsoOfQuad_spec ξ hξ g χ
  calc ξ (g * dualIsoOfQuad ξ hξ χ)
      = (ξ g * ξ (dualIsoOfQuad ξ hξ χ)) *
          ((ξ g * ξ (dualIsoOfQuad ξ hξ χ)) * (ξ (g * dualIsoOfQuad ξ hξ χ))⁻¹)⁻¹ := by
        rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = ξ g * ξ (dualIsoOfQuad ξ hξ χ) * (χ g)⁻¹ := by rw [h]

/-! ### Elementary Clifford gates: $A_\tau$, $S_\xi$, $\mathcal{F}_i$, and $\mathrm{C}X$ -/

/-- The automorphism gate $A_\tau : \ket{g} \mapsto \ket{\tau(g)}$ for
$\tau \in \mathrm{Aut}(G)$. -/
public noncomputable def autGate {G : Type*} [CommGroup G] [Fintype G]
    (τ : G ≃* G) : UnitaryOp G :=
  mkUnitary (permLIE τ.toEquiv)

@[simp]
public theorem autGate_apply_ofLp {G : Type*} [CommGroup G] [Fintype G]
    (τ : G ≃* G) (ψ : EuclideanSpace ℂ G) (h : G) :
    (((autGate τ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      ψ.ofLp (τ.symm h) := by
  simp [autGate]

@[simp]
public theorem autGate_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (τ : G ≃* G) (g : G) :
    ((autGate τ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      ket (τ g) := by
  ext h
  simp [ket_apply, MulEquiv.symm_apply_eq]

@[simp]
public theorem autGate_refl {G : Type*} [CommGroup G] [Fintype G] :
    autGate (MulEquiv.refl G) = 1 := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp

@[simp]
public theorem autGate_trans {G : Type*} [CommGroup G] [Fintype G] (τ₁ τ₂ : G ≃* G) :
    autGate τ₂ * autGate τ₁ = autGate (τ₁.trans τ₂) := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp

@[simp]
public theorem autGate_inv {G : Type*} [CommGroup G] [Fintype G] (τ : G ≃* G) :
    (autGate τ)⁻¹ = autGate τ.symm :=
  inv_eq_of_mul_eq_one_right (by rw [autGate_trans, MulEquiv.symm_trans_self, autGate_refl])

/-- General diagonal phase gate $S_\xi : \ket{g} \mapsto \xi(g)\ket{g}$ for any
$\xi : G \to U(1)$. -/
public noncomputable def diagPhaseGate {G : Type*} [Fintype G] (ξ : G → Circle) : UnitaryOp G :=
  mkUnitary (diagLIE ξ)

@[simp]
public theorem diagPhaseGate_apply_ofLp {G : Type*} [Fintype G] (ξ : G → Circle)
    (ψ : EuclideanSpace ℂ G) (h : G) :
    (((diagPhaseGate ξ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      (ξ h : ℂ) * ψ.ofLp h := by
  simp [diagPhaseGate]

@[simp]
public theorem diagPhaseGate_ket {G : Type*} [Fintype G] [DecidableEq G]
    (ξ : G → Circle) (g : G) :
    ((diagPhaseGate ξ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      (ξ g : ℂ) • ket g := by
  ext h
  by_cases hh : h = g
  · subst hh; simp [ket_apply]
  · simp [ket_apply, hh]

/-- The quadratic phase gate $S_\xi : \ket{g} \mapsto \xi(g)\ket{g}$ for a quadratic form
$\xi \in \mathrm{Quad}(G)$. -/
public noncomputable def quadPhaseGate {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) : UnitaryOp G :=
  diagPhaseGate ξ.toCircle

@[simp]
public theorem quadPhaseGate_apply_ofLp {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (ψ : EuclideanSpace ℂ G) (h : G) :
    (((quadPhaseGate ξ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      (ξ h : ℂ) * ψ.ofLp h := by
  simp [quadPhaseGate]

@[simp]
public theorem quadPhaseGate_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ξ : QuadraticFormG G) (g : G) :
    ((quadPhaseGate ξ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      (ξ g : ℂ) • ket g := by
  simp [quadPhaseGate]

@[simp]
public theorem quadPhaseGate_one {G : Type*} [CommGroup G] [Fintype G] :
    quadPhaseGate (1 : QuadraticFormG G) = 1 := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp

@[simp]
public theorem quadPhaseGate_mul {G : Type*} [CommGroup G] [Fintype G]
    (ξ₁ ξ₂ : QuadraticFormG G) :
    quadPhaseGate ξ₁ * quadPhaseGate ξ₂ = quadPhaseGate (ξ₁ * ξ₂) := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp [mul_assoc]

@[simp]
public theorem quadPhaseGate_inv {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) :
    (quadPhaseGate ξ)⁻¹ = quadPhaseGate ξ⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [quadPhaseGate_mul, mul_inv_cancel, quadPhaseGate_one])

/-- A dual isomorphism $i : \widehat{G} \xrightarrow{\sim} G$ is symmetric if
$\eta(i(\chi)) = \chi(i(\eta))$ for all $\chi, \eta \in \widehat{G}$. -/
public def IsSymmetricDualIso {G : Type*} [CommGroup G] (i : Char G ≃* G) : Prop :=
  ∀ χ η : Char G, η (i χ) = χ (i η)

/-- Pointwise characterization of symmetry for a dual isomorphism. -/
public theorem isSymmetricDualIso_iff {G : Type*} [CommGroup G] (i : Char G ≃* G) :
    IsSymmetricDualIso i ↔ ∀ χ η : Char G, η (i χ) = χ (i η) :=
  Iff.rfl

/-- The adjoint dual isomorphism $i^* : \widehat{G} \xrightarrow{\sim} G$ characterized by
$\eta(i^*(\chi)) = \chi(i(\eta))$ (identifying $\chi \circ i \in \widehat{\widehat{G}}$ with an
element of $G$ via double duality). -/
public noncomputable def adjointDualIso {G : Type*} [CommGroup G] [Finite G]
    (i : Char G ≃* G) : Char G ≃* G :=
  { toFun := fun χ ↦ doubleDualEquiv G (χ.comp i.toMonoidHom)
    invFun := fun g ↦ ((doubleDualEquiv G).symm g).comp i.symm.toMonoidHom
    left_inv := fun χ ↦ by
      ext g
      simp
    right_inv := fun g ↦ by
      apply eq_of_forall_char_eq
      intro η
      simp
    map_mul' := fun χ₁ χ₂ ↦ by
      apply eq_of_forall_char_eq
      intro η
      simp [map_mul] }

@[simp]
public theorem apply_adjointDualIso {G : Type*} [CommGroup G] [Finite G]
    (i : Char G ≃* G) (χ η : Char G) : η (adjointDualIso i χ) = χ (i η) := by
  simp [adjointDualIso]

/-- $i^* = i$ if and only if $i$ is symmetric (cf. Section 3 of `arXiv:2402.13994`). -/
public theorem adjointDualIso_eq_self_iff {G : Type*} [CommGroup G] [Finite G]
    (i : Char G ≃* G) : adjointDualIso i = i ↔ IsSymmetricDualIso i := by
  constructor
  · intro h χ η
    calc η (i χ) = η (adjointDualIso i χ) := by rw [h]
      _ = χ (i η) := apply_adjointDualIso i χ η
  · intro h
    ext χ
    apply eq_of_forall_char_eq
    intro η
    rw [apply_adjointDualIso, h χ η]

/-- The dual isomorphism `dualIsoOfQuad ξ hξ` of a non-degenerate quadratic form is symmetric. -/
public theorem isSymmetricDualIso_dualIsoOfQuad {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (hξ : ξ.IsNonDegenerate) :
    IsSymmetricDualIso (dualIsoOfQuad ξ hξ) := by
  intro χ η
  have h1 := dualIsoOfQuad_spec ξ hξ (dualIsoOfQuad ξ hξ χ) η
  have h2 := dualIsoOfQuad_spec ξ hξ (dualIsoOfQuad ξ hξ η) χ
  rw [← h1, ← h2, mul_comm (dualIsoOfQuad ξ hξ χ) (dualIsoOfQuad ξ hξ η),
    mul_comm (ξ (dualIsoOfQuad ξ hξ χ))]

/-- Linear isometric equivalence underlying the Fourier transform $\mathcal{F}_i$. -/
private noncomputable def fourierLIE {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G := by
  classical
  let c : ℂ := ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹
  have hc_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : c * c = ((Fintype.card G : ℂ))⁻¹ := by
    simp only [c, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos.le,
      Complex.ofReal_natCast]
  refine
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun h ↦ c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext h
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a ψ ↦ by
        ext h
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      invFun := fun ψ ↦ WithLp.toLp 2 (fun g ↦ c * ∑ h : G, (i.symm h g : ℂ) * ψ.ofLp h)
      left_inv := fun ψ ↦ by
        ext g
        trans ((Fintype.card G : ℂ))⁻¹ *
          ∑ g' : G, (∑ h : G, (i.symm h g : ℂ) * star (i.symm h g' : ℂ)) * ψ.ofLp g'
        · rw [← hc_sq]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun h _ ↦ by ring
        · have hinner : ∀ g' : G,
              ∑ h : G, (i.symm h g : ℂ) * star (i.symm h g' : ℂ) =
                if g * g'⁻¹ = 1 then (Fintype.card G : ℂ) else 0 := by
            intro g'
            have hsum : ∑ h : G, (i.symm h g : ℂ) * star (i.symm h g' : ℂ) =
                ∑ χ : Char G, (χ (g * g'⁻¹) : ℂ) := by
              refine Fintype.sum_equiv i.symm.toEquiv _ _ fun h ↦ ?_
              simp [star_char_eq_inv, map_mul, map_inv]
            rw [hsum, sum_char_eq_ite]
          simp_rw [hinner]
          have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [Finset.sum_eq_single g]
          · simp [hcard_ne]
          · intro g' _ hg'
            have : g * g'⁻¹ ≠ 1 := fun h0 ↦ hg' (mul_inv_eq_one.mp h0).symm
            simp [this]
          · intro hg; exact absurd (Finset.mem_univ g) hg
      right_inv := fun ψ ↦ by
        ext h
        trans ((Fintype.card G : ℂ))⁻¹ *
          ∑ h' : G, (∑ g : G, star (i.symm h g : ℂ) * (i.symm h' g : ℂ)) * ψ.ofLp h'
        · rw [← hc_sq]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
        · have hinner : ∀ h' : G,
              ∑ g : G, star (i.symm h g : ℂ) * (i.symm h' g : ℂ) =
                if (i.symm h)⁻¹ * i.symm h' = 1 then (Fintype.card G : ℂ) else 0 := by
            intro h'
            have hsum : ∑ g : G, star (i.symm h g : ℂ) * (i.symm h' g : ℂ) =
                ∑ g : G, (((i.symm h)⁻¹ * i.symm h') g : ℂ) := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              simp [star_char_eq_inv]
            rw [hsum, sum_char_apply_eq_ite]
          simp_rw [hinner]
          have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [Finset.sum_eq_single h]
          · simp [hcard_ne]
          · intro h' _ hh'
            have : (i.symm h)⁻¹ * i.symm h' ≠ 1 := by
              intro h0
              have := inv_mul_eq_one.mp h0
              exact hh' (i.symm.injective this.symm)
            simp [this]
          · intro hh; exact absurd (Finset.mem_univ h) hh
      norm_map' := fun ψ ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simp_rw [hsq]
        change ∑ h : G,
            (star (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g) *
              (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g)).re = _
        have hre : ∑ h : G,
            (star (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g) *
              (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g)).re =
            (∑ h : G,
              star (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g) *
                (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g)).re := by
          rw [Complex.re_sum]
        rw [hre]
        have hre2 : ∑ g : G, (star (ψ.ofLp g) * ψ.ofLp g).re =
            (∑ g : G, star (ψ.ofLp g) * ψ.ofLp g).re := by
          rw [Complex.re_sum]
        rw [hre2]
        congr 1
        have hstar_c : star c = c := by
          change star (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹) = _
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hsum_eq :
            ∑ h : G, star (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g) *
              (c * ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g) =
            ((Fintype.card G : ℂ))⁻¹ *
              ∑ g₁ : G, ∑ g₂ : G,
                (∑ h : G, (i.symm h g₁ : ℂ) * star (i.symm h g₂ : ℂ)) *
                  (star (ψ.ofLp g₁) * ψ.ofLp g₂) := by
          trans ∑ h : G, (c * c) *
            ((∑ g₁ : G, (i.symm h g₁ : ℂ) * star (ψ.ofLp g₁)) *
              (∑ g₂ : G, star (i.symm h g₂ : ℂ) * ψ.ofLp g₂))
          · refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [star_mul, hstar_c, star_sum]
            simp_rw [star_mul, star_star, mul_comm (star (ψ.ofLp _))]
            ring
          · rw [← Finset.mul_sum, hc_sq]
            congr 1
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
            refine Finset.sum_congr rfl fun h _ ↦ by ring
        rw [hsum_eq]
        have hinner : ∀ g₁ g₂ : G,
            ∑ h : G, (i.symm h g₁ : ℂ) * star (i.symm h g₂ : ℂ) =
              if g₁ * g₂⁻¹ = 1 then (Fintype.card G : ℂ) else 0 := by
          intro g₁ g₂
          have hsum : ∑ h : G, (i.symm h g₁ : ℂ) * star (i.symm h g₂ : ℂ) =
              ∑ χ : Char G, (χ (g₁ * g₂⁻¹) : ℂ) := by
            refine Fintype.sum_equiv i.symm.toEquiv _ _ fun h ↦ ?_
            simp [star_char_eq_inv, map_mul, map_inv]
          rw [hsum, sum_char_eq_ite]
        simp_rw [hinner]
        have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.sum_eq_single g₁]
        · simp [← mul_assoc]
        · intro g₂ _ hg₂
          have : g₁ * g₂⁻¹ ≠ 1 := fun h0 ↦ hg₂ (mul_inv_eq_one.mp h0).symm
          simp [this]
        · intro hg₁; exact absurd (Finset.mem_univ g₁) hg₁ }

/-- The Fourier transform gate $\mathcal{F}_i : \ket{g} \mapsto |G|^{-1/2} \sum_{\chi}
\overline{\chi(g)} \ket{i(\chi)}$ parameterized by an isomorphism $i : \widehat{G} \simeq G$. -/
public noncomputable def fourierGate {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) : UnitaryOp G :=
  mkUnitary (fourierLIE i)

/-- Coordinate formula for `fourierGate i`. -/
public theorem fourierGate_apply_ofLp {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (ψ : EuclideanSpace ℂ G) (h : G) :
    (((fourierGate i : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
        ∑ g : G, star (i.symm h g : ℂ) * ψ.ofLp g := by
  simp [fourierGate, fourierLIE]

/-- Action of `fourierGate i` on a computational basis state $\ket{g}$. -/
public theorem fourierGate_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (i : Char G ≃* G) (g : G) :
    ((fourierGate i : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ •
        ∑ χ : Char G, star (χ g : ℂ) • ket (i χ) := by
  ext h
  rw [fourierGate_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum_ofLp : (∑ χ : Char G, star (χ g : ℂ) • ket (i χ)).ofLp h =
      ∑ χ : Char G, star (χ g : ℂ) * (ket (i χ)).ofLp h := by
    simp
  rw [hsum_ofLp]
  rw [Finset.sum_eq_single g]
  · simp only [ket_apply, ite_true, mul_one]
    rw [Finset.sum_eq_single (i.symm h)]
    · simp
    · intro χ _ hχ
      have : h ≠ i χ := fun heq ↦ hχ (by rw [heq, MulEquiv.symm_apply_apply])
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro g' _ hg'
    simp [ket_apply, hg']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Coordinate formula for `(fourierGate i)⁻¹`. -/
public theorem fourierGate_inv_apply_ofLp {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (ψ : EuclideanSpace ℂ G) (g : G) :
    ((((fourierGate i)⁻¹ : UnitaryOp G) :
      EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp g =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
        ∑ h : G, (i.symm h g : ℂ) * ψ.ofLp h := by
  have hinv : (fourierGate i)⁻¹ = mkUnitary (fourierLIE i).symm := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro ψ'
    rw [unitaryOp_mul_apply, unitaryOp_one_apply, fourierGate, mkUnitary_apply, mkUnitary_apply]
    exact (fourierLIE i).apply_symm_apply ψ'
  rw [hinv, mkUnitary_apply]
  rfl

/-- Action of `(fourierGate i)⁻¹` on a computational basis state $\ket{g}$ (cf. Section 3). -/
public theorem fourierGate_inv_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (i : Char G ≃* G) (g : G) :
    (((fourierGate i)⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ •
        ∑ χ : Char G, (χ g : ℂ) • ket (adjointDualIso i χ) := by
  ext k
  rw [fourierGate_inv_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum_ofLp : (∑ χ : Char G, (χ g : ℂ) • ket (adjointDualIso i χ)).ofLp k =
      ∑ χ : Char G, (χ g : ℂ) * (ket (adjointDualIso i χ)).ofLp k := by
    simp
  rw [hsum_ofLp]
  rw [Finset.sum_eq_single g]
  · simp only [ket_apply, ite_true, mul_one]
    rw [Finset.sum_eq_single ((adjointDualIso i).symm k)]
    · simp only [MulEquiv.apply_symm_apply, ite_true, mul_one]
      have hspec := apply_adjointDualIso i ((adjointDualIso i).symm k) (i.symm g)
      simp only [MulEquiv.apply_symm_apply] at hspec
      exact congrArg Units.val hspec
    · intro χ _ hχ
      have : k ≠ adjointDualIso i χ := fun heq ↦ hχ (by rw [heq, MulEquiv.symm_apply_apply])
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro h' _ hh'
    simp [ket_apply, hh']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The controlled-shift automorphism $(g, h) \mapsto (g, gh)$ on $G \times G$. -/
public def cxAut (G : Type*) [CommGroup G] : (G × G) ≃* (G × G) where
  toFun p := (p.1, p.1 * p.2)
  invFun p := (p.1, p.1⁻¹ * p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' p q := by ext <;> simp [mul_mul_mul_comm]

@[simp]
public theorem cxAut_apply {G : Type*} [CommGroup G] (g h : G) :
    cxAut G (g, h) = (g, g * h) := by
  rfl

@[simp]
public theorem cxAut_symm_apply {G : Type*} [CommGroup G] (g h : G) :
    (cxAut G).symm (g, h) = (g, g⁻¹ * h) := by
  rfl

/-- The generalized controlled-$X$ gate $\mathrm{C}X : \ket{g}\ket{h} \mapsto \ket{g}\ket{gh}$. -/
public noncomputable def cxGate (G : Type*) [CommGroup G] [Fintype G] : UnitaryOp (G × G) :=
  autGate (cxAut G)

@[simp]
public theorem cxGate_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (g h : G) :
    ((cxGate G : UnitaryOp (G × G)) :
      EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) (ket (g, h)) =
      ket (g, g * h) :=
  autGate_ket (cxAut G) (g, h)

@[simp]
public theorem cxGate_inv_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (g h : G) :
    (((cxGate G)⁻¹ : UnitaryOp (G × G)) :
      EuclideanSpace ℂ (G × G) →L[ℂ] EuclideanSpace ℂ (G × G)) (ket (g, h)) =
      ket (g, g⁻¹ * h) := by
  rw [cxGate, autGate_inv]
  exact autGate_ket (cxAut G).symm (g, h)

end Papers.arxiv_2402_13994
