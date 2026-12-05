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

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Core Definitions for Generalized Pauli, Clifford, and Symplectic Groups

This module defines the foundational objects of Milo Moses, Jacek Horecki, Konrad Deka, and
Jan Tułowiecki, *Clifford circuits over non-cyclic abelian groups* (`arXiv:2402.13994`):
the character group `Char G`, unitary operators `UnitaryOp G` on `EuclideanSpace ℂ G`,
the generalized Pauli group `pauliGroup G`, the generalized Clifford group `cliffordGroup G`,
tensor products `tensorOp`, and the symplectic group `symplecticGroup G`.

## Main definitions

* `Char G`: the multiplicative character group `G →* ℂˣ`.
* `UnitaryOp G`: the unitary group `unitary (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)`.
* `pauliX`, `pauliZ`, `phaseOp`, `pauliGroup`: generalized $G$-Pauli operators and group.
* `cliffordGroup`: the normalizer of `pauliGroup G` inside `UnitaryOp G`.
* `tensorOp`: tensor product of unitary operators on $\mathbb{C}[G \times H]$.
* `symplecticForm`, `symplecticGroup`: alternating bicharacter and symplectic group on
  $G \times \widehat{G}$.
* `hasEnoughRootsOfUnity_complex`: root-of-unity support over $\mathbb{C}$ for Pontryagin duality.
-/

public section

namespace Papers.arxiv_2402_13994

open scoped ComplexOrder InnerProductSpace
open Cslib.Quantum

/-- The character group $\widehat{G} = \mathrm{Hom}(G, \mathbb{C}^\times)$ of a finite abelian
group `G`. -/
public abbrev Char (G : Type*) [CommGroup G] := G →* ℂˣ

/-- The unitary operator group on the group algebra Hilbert space $\mathbb{C}[G]$. -/
public noncomputable abbrev UnitaryOp (G : Type*) [Fintype G] :=
  unitary (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)

/-! ### Complex roots of unity and character duality -/

/-- `ℂ` has enough `n`-th roots of unity for every positive `n`. -/
public theorem hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])

/-- `ℂ` has enough roots of unity of order `Monoid.exponent G` for any finite abelian group `G`. -/
public theorem hasEnoughRootsOfUnity_complex_exponent (G : Type*) [CommGroup G] [Finite G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact hasEnoughRootsOfUnity_complex (Monoid.exponent G)

/-- Every value of a complex character on a finite group is a root of unity of order `|G|`. -/
public theorem char_mem_rootsOfUnity {G : Type*} [CommGroup G] [Fintype G]
    (χ : Char G) (g : G) : χ g ∈ rootsOfUnity (Fintype.card G) ℂ := by
  rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]

/-- Every value of a complex character on a finite group has unit modulus. -/
public theorem norm_char_eq_one {G : Type*} [CommGroup G] [Finite G]
    (χ : Char G) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  let _ := Fintype.ofFinite G
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (char_mem_rootsOfUnity χ g)

/-- Complex conjugation of a character value equals its multiplicative inverse. -/
public theorem star_char_eq_inv {G : Type*} [CommGroup G] [Finite G]
    (χ : Char G) (g : G) : star (χ g : ℂ) = ((χ g)⁻¹ : ℂˣ) := by
  let _ := Fintype.ofFinite G
  simpa using Complex.conj_rootsOfUnity (char_mem_rootsOfUnity χ g)

/-- A character value viewed as an element of the unit circle `Circle`. -/
public def charCircle {G : Type*} [CommGroup G] [Finite G]
    (χ : Char G) (g : G) : Circle :=
  ⟨(χ g : ℂ), by
    change (χ g : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact norm_char_eq_one χ g⟩

@[simp]
public theorem coe_charCircle {G : Type*} [CommGroup G] [Finite G]
    (χ : Char G) (g : G) : (charCircle χ g : ℂ) = (χ g : ℂ) := by
  rfl

/-- The canonical double-dual isomorphism $\widehat{\widehat{G}} \xrightarrow{\sim} G$. -/
public noncomputable def doubleDualEquiv (G : Type*) [CommGroup G] [Finite G] :
    Char (Char G) ≃* G := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex_exponent G
  exact CommGroup.monoidHomMonoidHomEquiv G ℂ

@[simp]
public theorem apply_doubleDualEquiv {G : Type*} [CommGroup G] [Finite G]
    (χ : Char G) (η : Char (Char G)) : χ (doubleDualEquiv G η) = η χ := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex_exponent G
  exact CommGroup.apply_monoidHomMonoidHomEquiv (G := G) (M := ℂ) χ η

@[simp]
public theorem doubleDualEquiv_symm_apply {G : Type*} [CommGroup G] [Finite G]
    (g : G) (χ : Char G) : (doubleDualEquiv G).symm g χ = χ g := by
  have h := apply_doubleDualEquiv χ ((doubleDualEquiv G).symm g)
  simpa using h.symm

/-- Column orthogonality for complex characters of a finite abelian group. -/
public theorem sum_char_eq_ite {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (g : G) : ∑ χ : Char G, (χ g : ℂ) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex_exponent G
  simp [Nat.card_eq_fintype_card]

/-- Row orthogonality for complex characters of a finite abelian group. -/
public theorem sum_char_apply_eq_ite {G : Type*} [CommGroup G] [Fintype G] [DecidableEq (Char G)]
    (χ : Char G) : ∑ g : G, (χ g : ℂ) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    simp
  · simp only [hχ, ↓reduceIte]
    have hne : ∃ g : G, (χ g : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hχ
      ext g
      exact hall g
    obtain ⟨g₀, hg₀⟩ := hne
    have hshift : (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g ↦ ?_
      simp [map_mul]
    have hsub : ((χ g₀ : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg₀)

/-- Cardinality of the character group equals the cardinality of `G`. -/
public theorem card_char_eq {G : Type*} [CommGroup G] [Fintype G] :
    Fintype.card (Char G) = Fintype.card G := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex_exponent G
  simpa [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

/-- A finite abelian group is non-canonically isomorphic to its character group. -/
public theorem nonempty_char_mulEquiv (G : Type*) [CommGroup G] [Finite G] :
    Nonempty (Char G ≃* G) := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex_exponent G
  exact CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ

/-- Two elements of a finite abelian group are equal iff all characters agree on them. -/
public theorem eq_of_forall_char_eq {G : Type*} [CommGroup G] [Finite G] {g g' : G}
    (h : ∀ χ : Char G, χ g = χ g') : g = g' := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex_exponent G
  exact (CommGroup.forall_apply_eq_apply_iff (G := G) (M := ℂ)).mp h

/-! ### Constructors and extensionality for unitary operators -/

/-- Build an element of `UnitaryOp G` from a linear isometric equivalence of
`EuclideanSpace ℂ G`. -/
public noncomputable def mkUnitary {G : Type*} [Fintype G]
    (e : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) : UnitaryOp G :=
  Unitary.linearIsometryEquiv.symm e

@[simp]
public theorem mkUnitary_apply {G : Type*} [Fintype G]
    (e : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G) (ψ : EuclideanSpace ℂ G) :
    ((mkUnitary e : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = e ψ := by
  rfl

/-- Build a `LinearIsometryEquiv` on `EuclideanSpace ℂ G` from a permutation of `G`. -/
public noncomputable def permLIE {G : Type*} [Fintype G] (σ : Equiv.Perm G) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun ψ := WithLp.toLp 2 (fun h ↦ ψ.ofLp (σ.symm h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := WithLp.toLp 2 (fun h ↦ ψ.ofLp (σ h))
  left_inv ψ := by ext h; simp
  right_inv ψ := by ext h; simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

@[simp]
public theorem permLIE_apply_ofLp {G : Type*} [Fintype G] (σ : Equiv.Perm G)
    (ψ : EuclideanSpace ℂ G) (h : G) : (permLIE σ ψ).ofLp h = ψ.ofLp (σ.symm h) := by
  rfl

/-- Build a `LinearIsometryEquiv` on `EuclideanSpace ℂ G` from a unit-modulus diagonal function. -/
public noncomputable def diagLIE {G : Type*} [Fintype G] (d : G → Circle) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun ψ := WithLp.toLp 2 (fun h ↦ (d h : ℂ) * ψ.ofLp h)
  map_add' _ _ := by ext h; simp [mul_add]
  map_smul' c ψ := by ext h; simp [mul_left_comm]
  invFun ψ := WithLp.toLp 2 (fun h ↦ ((d h)⁻¹ : Circle) * ψ.ofLp h)
  left_inv ψ := by
    ext h
    change (((d h)⁻¹ : Circle) : ℂ) * ((d h : ℂ) * ψ.ofLp h) = ψ.ofLp h
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv ψ := by
    ext h
    change (d h : ℂ) * ((((d h)⁻¹ : Circle) : ℂ) * ψ.ofLp h) = ψ.ofLp h
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp

@[simp]
public theorem diagLIE_apply_ofLp {G : Type*} [Fintype G] (d : G → Circle)
    (ψ : EuclideanSpace ℂ G) (h : G) : (diagLIE d ψ).ofLp h = (d h : ℂ) * ψ.ofLp h := by
  rfl

/-- Extensionality for `UnitaryOp G` via action on computational basis kets. -/
public theorem unitaryOp_ext_ket {G : Type*} [Fintype G] [DecidableEq G]
    {U V : UnitaryOp G}
    (h : ∀ g : G, (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      (V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)) : U = V := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro ψ
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, map_smul, h g]

/-- Extensionality for `UnitaryOp G` via coordinates of applied vectors. -/
public theorem unitaryOp_ext_ofLp {G : Type*} [Fintype G]
    {U V : UnitaryOp G}
    (h : ∀ (ψ : EuclideanSpace ℂ G) (g : G),
      ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp g =
      ((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp g) : U = V := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro ψ
  ext g
  exact h ψ g

/-- Multiplication in `UnitaryOp G` acts by composition of operators. -/
public theorem unitaryOp_mul_apply {G : Type*} [Fintype G]
    (U V : UnitaryOp G) (ψ : EuclideanSpace ℂ G) :
    ((U * V : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ =
      (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
        ((V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) := by
  rfl

/-- The identity in `UnitaryOp G` acts as the identity map. -/
public theorem unitaryOp_one_apply {G : Type*} [Fintype G] (ψ : EuclideanSpace ℂ G) :
    ((1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ := by
  rfl

/-- The inverse of a unitary operator acts as its Hilbert-space adjoint. -/
public theorem unitaryOp_inv_coe {G : Type*} [Fintype G] (U : UnitaryOp G) :
    ((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) =
      ContinuousLinearMap.adjoint (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  rfl

/-! ### Phase, Pauli $X$, Pauli $Z$, and the Pauli group -/

/-- Global phase unitary operator $\omega I$ for $\omega \in U(1)$. -/
public noncomputable def phaseOp {G : Type*} [Fintype G] (ω : Circle) : UnitaryOp G :=
  mkUnitary (diagLIE fun _ ↦ ω)

/-- Coordinate action of `phaseOp ω` on a state vector. -/
public theorem phaseOp_apply_ofLp {G : Type*} [Fintype G] (ω : Circle)
    (ψ : EuclideanSpace ℂ G) (h : G) :
    (((phaseOp ω : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      (ω : ℂ) * ψ.ofLp h := by
  rfl

/-- Action of `phaseOp ω` on a state vector. -/
public theorem phaseOp_apply {G : Type*} [Fintype G] (ω : Circle) (ψ : EuclideanSpace ℂ G) :
    ((phaseOp ω : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ =
      (ω : ℂ) • ψ := by
  ext h; rfl

@[simp]
public theorem phaseOp_coe {G : Type*} [Fintype G] (ω : Circle) :
    ((phaseOp ω : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) =
      (ω : ℂ) • (1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) := by
  ext ψ h; rfl

@[simp]
public theorem phaseOp_one {G : Type*} [Fintype G] : (phaseOp 1 : UnitaryOp G) = 1 := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp

@[simp]
public theorem phaseOp_mul {G : Type*} [Fintype G] (ω₁ ω₂ : Circle) :
    (phaseOp ω₁ : UnitaryOp G) * phaseOp ω₂ = phaseOp (ω₁ * ω₂) := by
  apply unitaryOp_ext_ofLp
  intro ψ h
  simp only [unitaryOp_mul_apply, phaseOp_apply_ofLp, Circle.coe_mul]
  ring

@[simp]
public theorem phaseOp_inv {G : Type*} [Fintype G] (ω : Circle) :
    (phaseOp ω : UnitaryOp G)⁻¹ = phaseOp ω⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [phaseOp_mul, mul_inv_cancel, phaseOp_one])

/-- Global phases lie in the center of `UnitaryOp G`. -/
public theorem phaseOp_comm {G : Type*} [Fintype G] (ω : Circle) (U : UnitaryOp G) :
    phaseOp ω * U = U * phaseOp ω := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro ψ
  simp

/-- The generalized Pauli shift operator $X_g : \ket{h} \mapsto \ket{gh}$. -/
public noncomputable def pauliX {G : Type*} [CommGroup G] [Fintype G] (g : G) : UnitaryOp G :=
  mkUnitary (permLIE (Equiv.mulLeft g))

@[simp]
public theorem pauliX_apply_ofLp {G : Type*} [CommGroup G] [Fintype G] (g : G)
    (ψ : EuclideanSpace ℂ G) (h : G) :
    (((pauliX g : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      ψ.ofLp (g⁻¹ * h) := by
  rfl

@[simp]
public theorem pauliX_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (g h : G) :
    ((pauliX g : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket h) =
      ket (g * h) := by
  ext k
  simp [ket_apply, inv_mul_eq_iff_eq_mul]

@[simp]
public theorem pauliX_one {G : Type*} [CommGroup G] [Fintype G] :
    (pauliX (1 : G) : UnitaryOp G) = 1 := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp

@[simp]
public theorem pauliX_mul {G : Type*} [CommGroup G] [Fintype G] (g₁ g₂ : G) :
    pauliX g₁ * pauliX g₂ = pauliX (g₁ * g₂) := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp [mul_assoc]

@[simp]
public theorem pauliX_inv {G : Type*} [CommGroup G] [Fintype G] (g : G) :
    (pauliX g)⁻¹ = pauliX g⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [pauliX_mul, mul_inv_cancel, pauliX_one])

/-- The generalized Pauli phase operator $Z_\chi : \ket{g} \mapsto \chi(g)\ket{g}$. -/
public noncomputable def pauliZ {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    UnitaryOp G :=
  mkUnitary (diagLIE (charCircle χ))

@[simp]
public theorem pauliZ_apply_ofLp {G : Type*} [CommGroup G] [Fintype G] (χ : Char G)
    (ψ : EuclideanSpace ℂ G) (h : G) :
    (((pauliZ χ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h =
      (χ h : ℂ) * ψ.ofLp h := by
  rfl

@[simp]
public theorem pauliZ_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (χ : Char G) (g : G) :
    ((pauliZ χ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      (χ g : ℂ) • ket g := by
  ext k
  by_cases hk : k = g
  · subst hk; simp [ket_apply]
  · simp [ket_apply, hk]

@[simp]
public theorem pauliZ_one {G : Type*} [CommGroup G] [Fintype G] :
    (pauliZ (1 : Char G) : UnitaryOp G) = 1 := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp

@[simp]
public theorem pauliZ_mul {G : Type*} [CommGroup G] [Fintype G] (χ₁ χ₂ : Char G) :
    pauliZ χ₁ * pauliZ χ₂ = pauliZ (χ₁ * χ₂) := by
  apply unitaryOp_ext_ofLp; intro ψ h; simp [mul_assoc]

@[simp]
public theorem pauliZ_inv {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    (pauliZ χ)⁻¹ = pauliZ χ⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [pauliZ_mul, mul_inv_cancel, pauliZ_one])

/-- Weyl commutation relation: $Z_\chi X_g = \chi(g) X_g Z_\chi$. -/
public theorem pauliZ_mul_pauliX {G : Type*} [CommGroup G] [Fintype G]
    (χ : Char G) (g : G) :
    pauliZ χ * pauliX g = phaseOp (charCircle χ g) * pauliX g * pauliZ χ := by
  apply unitaryOp_ext_ofLp
  intro ψ h
  simp only [unitaryOp_mul_apply, pauliZ_apply_ofLp, pauliX_apply_ofLp, phaseOp_apply_ofLp,
    coe_charCircle]
  rw [← mul_assoc]
  congr 1
  have hmul : (χ h : ℂ) = (χ g : ℂ) * (χ (g⁻¹ * h) : ℂ) := by
    have : g * (g⁻¹ * h) = h := by simp
    conv_lhs => rw [← this, map_mul, Units.val_mul]
  exact hmul

/-- Helper moving a `phaseOp` past a factor on the left. -/
private theorem mul_phaseOp_pull {G : Type*} [Fintype G]
    (U : UnitaryOp G) (ω : Circle) (V : UnitaryOp G) :
    U * (phaseOp ω * V) = phaseOp ω * (U * V) := by
  rw [← mul_assoc, ← phaseOp_comm ω U, mul_assoc]

/-- The generalized Pauli group $\mathrm{Pauli}(G) = \{\omega X_g Z_\chi\}$. -/
public noncomputable def pauliGroup (G : Type*) [CommGroup G] [Fintype G] :
    Subgroup (UnitaryOp G) where
  carrier := { U | ∃ (ω : Circle) (g : G) (χ : Char G), U = phaseOp ω * pauliX g * pauliZ χ }
  one_mem' := ⟨1, 1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨ω₁, g₁, χ₁, rfl⟩ ⟨ω₂, g₂, χ₂, rfl⟩
    refine ⟨ω₁ * ω₂ * charCircle χ₁ g₂, g₁ * g₂, χ₁ * χ₂, ?_⟩
    calc (phaseOp ω₁ * pauliX g₁ * pauliZ χ₁) * (phaseOp ω₂ * pauliX g₂ * pauliZ χ₂)
        = phaseOp ω₁ * (pauliX g₁ * (pauliZ χ₁ * (phaseOp ω₂ * (pauliX g₂ * pauliZ χ₂)))) := by
          simp only [mul_assoc]
      _ = phaseOp ω₁ * (phaseOp ω₂ * (pauliX g₁ * (pauliZ χ₁ * (pauliX g₂ * pauliZ χ₂)))) := by
          rw [mul_phaseOp_pull (pauliZ χ₁), mul_phaseOp_pull (pauliX g₁)]
      _ = phaseOp ω₁ * (phaseOp ω₂ *
            (pauliX g₁ * ((phaseOp (charCircle χ₁ g₂) * pauliX g₂ * pauliZ χ₁) * pauliZ χ₂))) := by
          rw [← mul_assoc (pauliZ χ₁) (pauliX g₂), pauliZ_mul_pauliX]
      _ = phaseOp ω₁ * (phaseOp ω₂ *
            (phaseOp (charCircle χ₁ g₂) *
              (pauliX g₁ * (pauliX g₂ * (pauliZ χ₁ * pauliZ χ₂))))) := by
          simp only [mul_assoc]
          rw [mul_phaseOp_pull (pauliX g₁)]
      _ = phaseOp (ω₁ * ω₂ * charCircle χ₁ g₂) * pauliX (g₁ * g₂) * pauliZ (χ₁ * χ₂) := by
          simp only [← mul_assoc, phaseOp_mul, pauliX_mul, pauliZ_mul]
  inv_mem' := by
    rintro _ ⟨ω, g, χ, rfl⟩
    refine ⟨ω⁻¹ * charCircle χ g, g⁻¹, χ⁻¹, ?_⟩
    have hcomm : pauliZ χ⁻¹ * pauliX g⁻¹ = phaseOp (charCircle χ g) * pauliX g⁻¹ * pauliZ χ⁻¹ := by
      rw [pauliZ_mul_pauliX]
      have hcc : charCircle χ⁻¹ g⁻¹ = charCircle χ g := by
        apply Subtype.ext
        simp [charCircle]
      rw [hcc]
    calc (phaseOp ω * pauliX g * pauliZ χ)⁻¹
        = pauliZ χ⁻¹ * pauliX g⁻¹ * phaseOp ω⁻¹ := by
          simp [mul_assoc]
      _ = (phaseOp (charCircle χ g) * pauliX g⁻¹ * pauliZ χ⁻¹) * phaseOp ω⁻¹ := by
          rw [hcomm]
      _ = phaseOp ω⁻¹ * (phaseOp (charCircle χ g) * pauliX g⁻¹ * pauliZ χ⁻¹) := by
          rw [phaseOp_comm ω⁻¹]
      _ = phaseOp (ω⁻¹ * charCircle χ g) * pauliX g⁻¹ * pauliZ χ⁻¹ := by
          simp only [← mul_assoc, phaseOp_mul]

/-- Membership characterization for `pauliGroup G`. -/
public theorem mem_pauliGroup_iff {G : Type*} [CommGroup G] [Fintype G] {U : UnitaryOp G} :
    U ∈ pauliGroup G ↔
      ∃ (ω : Circle) (g : G) (χ : Char G), U = phaseOp ω * pauliX g * pauliZ χ := Iff.rfl

/-- Every `phaseOp ω` lies in `pauliGroup G`. -/
public theorem phaseOp_mem_pauliGroup {G : Type*} [CommGroup G] [Fintype G] (ω : Circle) :
    phaseOp ω ∈ pauliGroup G := ⟨ω, 1, 1, by simp⟩

/-- Every `pauliX g` lies in `pauliGroup G`. -/
public theorem pauliX_mem_pauliGroup {G : Type*} [CommGroup G] [Fintype G] (g : G) :
    pauliX g ∈ pauliGroup G := ⟨1, g, 1, by simp⟩

/-- Every `pauliZ χ` lies in `pauliGroup G`. -/
public theorem pauliZ_mem_pauliGroup {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    pauliZ χ ∈ pauliGroup G := ⟨1, 1, χ, by simp⟩

/-- Uniqueness of the normal form $\omega X_g Z_\chi$ for Pauli operators. -/
public theorem pauli_normal_form_unique {G : Type*} [CommGroup G] [Fintype G]
    {ω₁ ω₂ : Circle} {g₁ g₂ : G} {χ₁ χ₂ : Char G}
    (h : phaseOp ω₁ * pauliX g₁ * pauliZ χ₁ = phaseOp ω₂ * pauliX g₂ * pauliZ χ₂) :
    ω₁ = ω₂ ∧ g₁ = g₂ ∧ χ₁ = χ₂ := by
  classical
  have hket : ∀ k : G, ((ω₁ : ℂ) * (χ₁ k : ℂ)) • ket (g₁ * k) =
      ((ω₂ : ℂ) * (χ₂ k : ℂ)) • ket (g₂ * k) := by
    intro k
    have hk := congrArg (fun (U : UnitaryOp G) ↦
      (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket k)) h
    simpa [mul_assoc, map_smul, smul_smul] using hk
  have h1 := congrArg (fun v : EuclideanSpace ℂ G ↦ v.ofLp g₁) (hket 1)
  simp only [map_one, Units.val_one, mul_one, PiLp.smul_apply, smul_eq_mul, ket_apply,
    ite_true] at h1
  have hω₁_ne : (ω₁ : ℂ) ≠ 0 := Circle.coe_ne_zero ω₁
  have hg : g₁ = g₂ := by
    by_contra hne
    simp [hne, hω₁_ne] at h1
  subst hg
  simp only [ite_true, mul_one] at h1
  have hω : ω₁ = ω₂ := Subtype.ext h1
  subst hω
  refine ⟨rfl, rfl, ?_⟩
  ext k
  have hk := congrArg (fun v : EuclideanSpace ℂ G ↦ v.ofLp (g₁ * k)) (hket k)
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ite_true, mul_one] at hk
  exact mul_left_cancel₀ hω₁_ne hk

/-! ### The generalized Clifford group -/

/-- Conjugation by a unitary mapping `pauliGroup G` into itself is automatically surjective onto
`pauliGroup G` (since `G × Char G` is finite). -/
private theorem conj_surj_pauliGroup {G : Type*} [CommGroup G] [Fintype G]
    {U : UnitaryOp G} (hU : ∀ M ∈ pauliGroup G, U * M * U⁻¹ ∈ pauliGroup G) :
    ∀ M ∈ pauliGroup G, U⁻¹ * M * U ∈ pauliGroup G := by
  let f : G × Char G → G × Char G := fun p ↦
    let h := hU (pauliX p.1 * pauliZ p.2) (mul_mem (pauliX_mem_pauliGroup p.1)
      (pauliZ_mem_pauliGroup p.2))
    (h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  have hf_spec : ∀ p : G × Char G, ∃ ω : Circle,
      U * (pauliX p.1 * pauliZ p.2) * U⁻¹ = phaseOp ω * pauliX (f p).1 * pauliZ (f p).2 := by
    intro p
    let h := hU (pauliX p.1 * pauliZ p.2) (mul_mem (pauliX_mem_pauliGroup p.1)
      (pauliZ_mem_pauliGroup p.2))
    exact ⟨h.choose, h.choose_spec.choose_spec.choose_spec⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    obtain ⟨ω₁, h₁⟩ := hf_spec p
    obtain ⟨ω₂, h₂⟩ := hf_spec q
    rw [hpq] at h₁
    have hconj : U * (pauliX p.1 * pauliZ p.2) * U⁻¹ =
        phaseOp (ω₁ * ω₂⁻¹) * (U * (pauliX q.1 * pauliZ q.2) * U⁻¹) := by
      rw [h₁, h₂]
      simp only [← mul_assoc, phaseOp_mul]
      congr 2
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hconj2 : U * (pauliX p.1 * pauliZ p.2) * U⁻¹ =
        U * (phaseOp (ω₁ * ω₂⁻¹) * pauliX q.1 * pauliZ q.2) * U⁻¹ := by
      rw [hconj, ← mul_assoc (phaseOp (ω₁ * ω₂⁻¹)), ← mul_assoc (phaseOp (ω₁ * ω₂⁻¹)),
        phaseOp_comm (ω₁ * ω₂⁻¹) U]
      simp only [mul_assoc]
    have heq : pauliX p.1 * pauliZ p.2 = phaseOp (ω₁ * ω₂⁻¹) * pauliX q.1 * pauliZ q.2 :=
      mul_left_cancel (mul_right_cancel hconj2)
    have h1 : phaseOp 1 * pauliX p.1 * pauliZ p.2 =
        phaseOp (ω₁ * ω₂⁻¹) * pauliX q.1 * pauliZ q.2 := by
      simpa using heq
    obtain ⟨_, h12, h22⟩ := pauli_normal_form_unique h1
    exact Prod.ext h12 h22
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  rintro M ⟨ω, g, χ, rfl⟩
  obtain ⟨p, hp⟩ := hf_surj (g, χ)
  obtain ⟨ω', hω'⟩ := hf_spec p
  rw [hp] at hω'
  have hM : phaseOp ω * pauliX g * pauliZ χ =
      U * (phaseOp (ω * ω'⁻¹) * pauliX p.1 * pauliZ p.2) * U⁻¹ := by
    calc phaseOp ω * pauliX g * pauliZ χ
        = phaseOp (ω * ω'⁻¹) * (phaseOp ω' * pauliX g * pauliZ χ) := by
          simp only [← mul_assoc, phaseOp_mul]
          congr 2
          rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = phaseOp (ω * ω'⁻¹) * (U * (pauliX p.1 * pauliZ p.2) * U⁻¹) := by rw [← hω']
      _ = U * (phaseOp (ω * ω'⁻¹) * pauliX p.1 * pauliZ p.2) * U⁻¹ := by
          rw [← mul_assoc (phaseOp (ω * ω'⁻¹)), ← mul_assoc (phaseOp (ω * ω'⁻¹)),
            phaseOp_comm (ω * ω'⁻¹) U]
          simp only [mul_assoc]
  have hinv : U⁻¹ * (phaseOp ω * pauliX g * pauliZ χ) * U =
      phaseOp (ω * ω'⁻¹) * pauliX p.1 * pauliZ p.2 := by
    rw [hM]
    group
  rw [hinv]
  exact ⟨ω * ω'⁻¹, p.1, p.2, rfl⟩

/-- The generalized Clifford group $\mathrm{Cliff}(G)$, defined as the normalizer of
$\mathrm{Pauli}(G)$ in the unitary group $U(\mathbb{C}[G])$. -/
public noncomputable def cliffordGroup (G : Type*) [CommGroup G] [Fintype G] :
    Subgroup (UnitaryOp G) where
  carrier := { U | ∀ M ∈ pauliGroup G, U * M * U⁻¹ ∈ pauliGroup G }
  one_mem' M hM := by simpa using hM
  mul_mem' {U V} hU hV M hM := by
    have hVM := hV M hM
    have hUVM := hU (V * M * V⁻¹) hVM
    have : U * (V * M * V⁻¹) * U⁻¹ = (U * V) * M * (U * V)⁻¹ := by group
    rwa [← this]
  inv_mem' {U} hU M hM := by
    simpa using conj_surj_pauliGroup hU M hM

/-- Membership characterization for `cliffordGroup G`. -/
public theorem mem_cliffordGroup_iff {G : Type*} [CommGroup G] [Fintype G] {U : UnitaryOp G} :
    U ∈ cliffordGroup G ↔ ∀ M ∈ pauliGroup G, U * M * U⁻¹ ∈ pauliGroup G := Iff.rfl

/-- Every Pauli operator lies in the Clifford group. -/
public theorem pauliGroup_le_cliffordGroup (G : Type*) [CommGroup G] [Fintype G] :
    pauliGroup G ≤ cliffordGroup G := by
  intro P hP M hM
  exact mul_mem (mul_mem hP hM) (inv_mem hP)

/-! ### Tensor products of unitary operators -/

/-- Lift a unitary operator on `G` to the left tensor factor of `G × H`. -/
private noncomputable def tensorLeftLIE {G H : Type*} [Fintype G] [Fintype H]
    (U : UnitaryOp G) :
    EuclideanSpace ℂ (G × H) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × H) where
  toFun ψ := WithLp.toLp 2 (fun p ↦
    ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ ψ.ofLp (g, p.2)))).ofLp p.1)
  map_add' ψ₁ ψ₂ := by
    ext ⟨g, h⟩
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g' ↦ ψ₁.ofLp (g', h)) +
        WithLp.toLp 2 (fun g' ↦ ψ₂.ofLp (g', h)))).ofLp g = _
    rw [map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨g, h⟩
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (c • WithLp.toLp 2 (fun g' ↦ ψ.ofLp (g', h)))).ofLp g = _
    rw [map_smul]
    rfl
  invFun ψ := WithLp.toLp 2 (fun p ↦
    (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g ↦ ψ.ofLp (g, p.2)))).ofLp p.1)
  left_inv ψ := by
    ext ⟨g, h⟩
    have hslice : WithLp.toLp 2 (fun g' ↦
        ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g'' ↦ ψ.ofLp (g'', h)))).ofLp g') =
        (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g'' ↦ ψ.ofLp (g'', h))) := by
      ext g'; rfl
    change (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g' ↦ ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
        (WithLp.toLp 2 (fun g'' ↦ ψ.ofLp (g'', h)))).ofLp g'))).ofLp g = ψ.ofLp (g, h)
    rw [hslice, ← unitaryOp_mul_apply, inv_mul_cancel, unitaryOp_one_apply]
  right_inv ψ := by
    ext ⟨g, h⟩
    have hslice : WithLp.toLp 2 (fun g' ↦
        (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g'' ↦ ψ.ofLp (g'', h)))).ofLp g') =
        ((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          (WithLp.toLp 2 (fun g'' ↦ ψ.ofLp (g'', h))) := by
      ext g'; rfl
    change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (WithLp.toLp 2 (fun g' ↦ (((U⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
        (WithLp.toLp 2 (fun g'' ↦ ψ.ofLp (g'', h)))).ofLp g'))).ofLp g = ψ.ofLp (g, h)
    rw [hslice, ← unitaryOp_mul_apply, mul_inv_cancel, unitaryOp_one_apply]
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hnorm := Unitary.norm_map U (WithLp.toLp 2 (fun g ↦ ψ.ofLp (g, h)))
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa using hsq

/-- Lift a unitary operator on `H` to the right tensor factor of `G × H`. -/
private noncomputable def tensorRightLIE {G H : Type*} [Fintype G] [Fintype H]
    (V : UnitaryOp H) :
    EuclideanSpace ℂ (G × H) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × H) where
  toFun ψ := WithLp.toLp 2 (fun p ↦
    ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (WithLp.toLp 2 (fun h ↦ ψ.ofLp (p.1, h)))).ofLp p.2)
  map_add' ψ₁ ψ₂ := by
    ext ⟨g, h⟩
    change ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (WithLp.toLp 2 (fun h' ↦ ψ₁.ofLp (g, h')) +
        WithLp.toLp 2 (fun h' ↦ ψ₂.ofLp (g, h')))).ofLp h = _
    rw [map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨g, h⟩
    change ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (c • WithLp.toLp 2 (fun h' ↦ ψ.ofLp (g, h')))).ofLp h = _
    rw [map_smul]
    rfl
  invFun ψ := WithLp.toLp 2 (fun p ↦
    (((V⁻¹ : UnitaryOp H) : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (WithLp.toLp 2 (fun h ↦ ψ.ofLp (p.1, h)))).ofLp p.2)
  left_inv ψ := by
    ext ⟨g, h⟩
    have hslice : WithLp.toLp 2 (fun h' ↦
        ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
          (WithLp.toLp 2 (fun h'' ↦ ψ.ofLp (g, h'')))).ofLp h') =
        (V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
          (WithLp.toLp 2 (fun h'' ↦ ψ.ofLp (g, h''))) := by
      ext h'; rfl
    change (((V⁻¹ : UnitaryOp H) : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (WithLp.toLp 2 (fun h' ↦ ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
        (WithLp.toLp 2 (fun h'' ↦ ψ.ofLp (g, h'')))).ofLp h'))).ofLp h = ψ.ofLp (g, h)
    rw [hslice, ← unitaryOp_mul_apply, inv_mul_cancel, unitaryOp_one_apply]
  right_inv ψ := by
    ext ⟨g, h⟩
    have hslice : WithLp.toLp 2 (fun h' ↦
        (((V⁻¹ : UnitaryOp H) : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
          (WithLp.toLp 2 (fun h'' ↦ ψ.ofLp (g, h'')))).ofLp h') =
        ((V⁻¹ : UnitaryOp H) : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
          (WithLp.toLp 2 (fun h'' ↦ ψ.ofLp (g, h''))) := by
      ext h'; rfl
    change ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (WithLp.toLp 2 (fun h' ↦ (((V⁻¹ : UnitaryOp H) : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
        (WithLp.toLp 2 (fun h'' ↦ ψ.ofLp (g, h'')))).ofLp h'))).ofLp h = ψ.ofLp (g, h)
    rw [hslice, ← unitaryOp_mul_apply, mul_inv_cancel, unitaryOp_one_apply]
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hnorm := Unitary.norm_map V (WithLp.toLp 2 (fun h ↦ ψ.ofLp (g, h)))
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa using hsq

/-- Tensor product $U \otimes V$ of unitary operators on $\mathbb{C}[G]$ and $\mathbb{C}[H]$,
acting on $\mathbb{C}[G \times H]$. -/
public noncomputable def tensorOp {G H : Type*} [Fintype G] [Fintype H]
    (U : UnitaryOp G) (V : UnitaryOp H) : UnitaryOp (G × H) :=
  mkUnitary (tensorLeftLIE U) * mkUnitary (tensorRightLIE V)

/-- Action of `tensorOp U V` on a product state `prodState ψ φ`. -/
@[simp]
public theorem tensorOp_prodState {G H : Type*} [Fintype G] [Fintype H]
    (U : UnitaryOp G) (V : UnitaryOp H)
    (ψ : EuclideanSpace ℂ G) (φ : EuclideanSpace ℂ H) :
    ((tensorOp U V : UnitaryOp (G × H)) :
      EuclideanSpace ℂ (G × H) →L[ℂ] EuclideanSpace ℂ (G × H)) (prodState ψ φ) =
      prodState ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ)
        ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) φ) := by
  ext ⟨g, h⟩
  simp only [tensorOp, unitaryOp_mul_apply, mkUnitary_apply, prodState_apply]
  have hright : (tensorRightLIE V (prodState ψ φ)) =
      prodState ψ ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) φ) := by
    ext ⟨g', h'⟩
    have hslice : WithLp.toLp 2 (fun k ↦ (prodState ψ φ).ofLp (g', k)) =
        ψ.ofLp g' • φ := by
      ext k; simp [prodState_apply]
    change ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H)
      (WithLp.toLp 2 (fun k ↦ (prodState ψ φ).ofLp (g', k)))).ofLp h' = _
    rw [hslice, map_smul]
    simp [prodState_apply]
  rw [hright]
  have hslice2 : WithLp.toLp 2 (fun g' ↦
      (prodState ψ ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) φ)).ofLp (g', h)) =
      ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) φ).ofLp h • ψ := by
    ext g'; simp [prodState_apply, mul_comm]
  change ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
    (WithLp.toLp 2 (fun g' ↦
      (prodState ψ ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) φ)).ofLp (g', h)))).ofLp g = _
  rw [hslice2, map_smul]
  simp [mul_comm]

/-- Action of `tensorOp U V` on a computational basis state `ket (g, h)`. -/
@[simp]
public theorem tensorOp_ket {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (U : UnitaryOp G) (V : UnitaryOp H) (g : G) (h : H) :
    ((tensorOp U V : UnitaryOp (G × H)) :
      EuclideanSpace ℂ (G × H) →L[ℂ] EuclideanSpace ℂ (G × H)) (ket (g, h)) =
      prodState ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g))
        ((V : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) (ket h)) := by
  rw [← prodState_ket, tensorOp_prodState]

/-- Functoriality of `tensorOp` under composition. -/
@[simp]
public theorem tensorOp_mul {G H : Type*} [Fintype G] [Fintype H]
    (U₁ U₂ : UnitaryOp G) (V₁ V₂ : UnitaryOp H) :
    tensorOp U₁ V₁ * tensorOp U₂ V₂ = tensorOp (U₁ * U₂) (V₁ * V₂) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨g, h⟩
  simp only [unitaryOp_mul_apply, tensorOp_ket, tensorOp_prodState]

/-- `tensorOp 1 1 = 1`. -/
@[simp]
public theorem tensorOp_one {G H : Type*} [Fintype G] [Fintype H] :
    (tensorOp (1 : UnitaryOp G) (1 : UnitaryOp H)) = 1 := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨g, h⟩
  simp [prodState_ket]

/-- Inverse of a tensor product of unitary operators. -/
@[simp]
public theorem tensorOp_inv {G H : Type*} [Fintype G] [Fintype H]
    (U : UnitaryOp G) (V : UnitaryOp H) :
    (tensorOp U V)⁻¹ = tensorOp U⁻¹ V⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [tensorOp_mul, mul_inv_cancel, mul_inv_cancel, tensorOp_one])

/-! ### The symplectic form and symplectic group on $G \times \widehat{G}$ -/

/-- The canonical alternating symplectic bicharacter
$\beta((g_0, \chi_0), (g_1, \chi_1)) = \chi_0(g_1) \overline{\chi_1(g_0)}$ on
$G \times \widehat{G}$. -/
public def symplecticForm (G : Type*) [CommGroup G] (x y : G × Char G) : ℂˣ :=
  x.2 y.1 * (y.2 x.1)⁻¹

@[simp]
public theorem symplecticForm_apply {G : Type*} [CommGroup G]
    (g₀ g₁ : G) (χ₀ χ₁ : Char G) :
    symplecticForm G (g₀, χ₀) (g₁, χ₁) = χ₀ g₁ * (χ₁ g₀)⁻¹ := by
  rfl

public theorem symplecticForm_mul_left {G : Type*} [CommGroup G] (x₁ x₂ y : G × Char G) :
    symplecticForm G (x₁ * x₂) y = symplecticForm G x₁ y * symplecticForm G x₂ y := by
  simp only [symplecticForm, Prod.fst_mul, Prod.snd_mul, MonoidHom.mul_apply, map_mul, mul_inv]
  ac_rfl

public theorem symplecticForm_mul_right {G : Type*} [CommGroup G] (x y₁ y₂ : G × Char G) :
    symplecticForm G x (y₁ * y₂) = symplecticForm G x y₁ * symplecticForm G x y₂ := by
  simp only [symplecticForm, Prod.fst_mul, Prod.snd_mul, MonoidHom.mul_apply, map_mul, mul_inv]
  ac_rfl

public theorem symplecticForm_self {G : Type*} [CommGroup G] (x : G × Char G) :
    symplecticForm G x x = 1 := by
  simp [symplecticForm]

public theorem symplecticForm_swap {G : Type*} [CommGroup G] (x y : G × Char G) :
    symplecticForm G y x = (symplecticForm G x y)⁻¹ := by
  simp [symplecticForm]

/-- The symplectic group $\mathrm{Sp}(G) = \{\sigma \in \mathrm{Aut}(G \times \widehat{G}) \mid
\beta(\sigma(x), \sigma(y)) = \beta(x, y)\}$. -/
public def symplecticGroup (G : Type*) [CommGroup G] :
    Subgroup ((G × Char G) ≃* (G × Char G)) where
  carrier := { σ | ∀ x y : G × Char G, symplecticForm G (σ x) (σ y) = symplecticForm G x y }
  one_mem' _ _ := rfl
  mul_mem' {σ₁ σ₂} h₁ h₂ x y := by
    change symplecticForm G (σ₁ (σ₂ x)) (σ₁ (σ₂ y)) = symplecticForm G x y
    rw [h₁, h₂]
  inv_mem' {σ} h x y := by
    have h' := h (σ.symm x) (σ.symm y)
    simpa using h'.symm

/-- Membership characterization for `symplecticGroup G`. -/
public theorem mem_symplecticGroup_iff {G : Type*} [CommGroup G]
    {σ : (G × Char G) ≃* (G × Char G)} :
    σ ∈ symplecticGroup G ↔
      ∀ x y : G × Char G, symplecticForm G (σ x) (σ y) = symplecticForm G x y := Iff.rfl

end Papers.arxiv_2402_13994
