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
public import Papers.arxiv_2402_13994.Gates

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Pauli Properties, Elementary Clifford Conjugations, and Exact Sequences

This module formalizes five core results of `arXiv:2402.13994`:
1. Section 2 Proposition (`main.tex:166-180`): the five defining properties of $\mathrm{Pauli}(G)$
   (unitarity, group homomorphisms & commutativity, Weyl relation, centralizer = scalar phases,
   and phase-centralizer = $\mathrm{Pauli}(G)$).
2. Section 3 Proposition `clifford-prop` (`main.tex:289-310`): $A_\tau$, $S_\xi$, and
   $\mathcal{F}_i$ are Clifford gates with explicit Pauli conjugation formulas.
3. Section 3 Proposition (`main.tex:340-370`): $\mathrm{C}X$ is a Clifford gate with its four
   explicit Pauli commutation identities.
4. Section 7 Proposition `short-exact` (`main.tex:535-548`): the natural homomorphism
   $\mathrm{Cliff}(G) \to \mathrm{Sp}(G)$ fits into the exact sequence
   $1 \to \mathrm{Pauli}(G) \to \mathrm{Cliff}(G) \to \mathrm{Sp}(G)$.
5. Section 7 Lemma `short-exact-mini` (`main.tex:558-566`): the short exact sequence
   $0 \to \widehat{G} \to \mathrm{Quad}(G) \to \mathrm{SymBil}(G) \to 0$.

## Main results

* `pauli_group_proposition`: all 5 statements of the Section 2 Proposition.
* `clifford_generators_proposition`: Proposition `clifford-prop`.
* `cxGate_clifford_proposition`: Section 3 $\mathrm{C}X$ Proposition.
* `cliffordToSymplectic`, `short_exact_pauli_clifford_symplectic`: Proposition `short-exact`.
* `charToQuad`, `quadToSymBichar`, `short_exact_char_quad_symBichar`: Lemma `short-exact-mini`.
-/

public section

namespace Papers.arxiv_2402_13994

open scoped ComplexOrder InnerProductSpace
open Cslib.Quantum

/-! ### Section 2 Proposition: Properties of $\mathrm{Pauli}(G)$ -/

/-- Item (4) of Section 2 Proposition (`main.tex:175, 193`): any unitary commuting with all
elements of $\mathrm{Pauli}(G)$ is a global phase multiple of the identity. -/
public theorem centralizer_pauliGroup_eq_phase {G : Type*} [CommGroup G] [Fintype G]
    (U : UnitaryOp G) (hU : ∀ M ∈ pauliGroup G, M * U = U * M) :
    ∃ ω : Circle, U = phaseOp ω := by
  classical
  have hZ : ∀ χ : Char G, pauliZ χ * U = U * pauliZ χ :=
    fun χ ↦ hU (pauliZ χ) (pauliZ_mem_pauliGroup χ)
  have hX : ∀ g : G, pauliX g * U = U * pauliX g :=
    fun g ↦ hU (pauliX g) (pauliX_mem_pauliGroup g)
  let v : EuclideanSpace ℂ G := (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))
  have hv_zero : ∀ g : G, g ≠ 1 → v.ofLp g = 0 := by
    intro g hg
    by_contra hne
    have hchar : ∀ χ : Char G, (χ g : ℂ) = 1 := by
      intro χ
      have hz := congrArg (fun (T : UnitaryOp G) ↦
        ((T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp g) (hZ χ)
      simp only [unitaryOp_mul_apply, pauliZ_apply_ofLp, pauliZ_ket, map_one, Units.val_one,
        one_smul] at hz
      have hmul : (χ g : ℂ) * v.ofLp g = 1 * v.ofLp g := by simpa [v] using hz
      exact mul_right_cancel₀ hne hmul
    have hge : g = 1 := eq_of_forall_char_eq fun χ ↦ by
      apply Units.ext
      simpa using hchar χ
    exact hg hge
  have hv_eq : v = v.ofLp 1 • ket (1 : G) := by
    ext g
    by_cases hg : g = 1
    · subst hg; simp [ket_apply]
    · simp [ket_apply, hg, hv_zero g hg]
  have hnorm : ‖v.ofLp 1‖ = 1 := by
    have h1 : ‖v‖ = 1 := by
      simpa [v, norm_ket] using Unitary.norm_map U (ket (1 : G))
    rw [hv_eq, norm_smul, norm_ket, mul_one] at h1
    exact h1
  let ω : Circle := ⟨v.ofLp 1, by
    change v.ofLp 1 ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact hnorm⟩
  refine ⟨ω, ?_⟩
  apply unitaryOp_ext_ket
  intro g
  have hxg := congrArg (fun (T : UnitaryOp G) ↦
    (T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))) (hX g)
  simp only [unitaryOp_mul_apply, pauliX_ket, mul_one] at hxg
  calc (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)
      = (pauliX g : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) v := hxg.symm
    _ = (pauliX g : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (v.ofLp 1 • ket (1 : G)) := by
        conv_lhs => rw [hv_eq]
    _ = (ω : ℂ) • ket g := by simp [ω, map_smul]
    _ = ((phaseOp ω : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) := by
        simp

/-- Item (5) of Section 2 Proposition (`main.tex:177`): any unitary commuting with every element
of $\mathrm{Pauli}(G)$ up to phase belongs to $\mathrm{Pauli}(G)$. -/
public theorem mem_pauliGroup_of_commute_up_to_phase {G : Type*} [CommGroup G] [Fintype G]
    (U : UnitaryOp G)
    (hU : ∀ M ∈ pauliGroup G, ∃ ω : Circle, M * U = phaseOp ω * U * M) :
    U ∈ pauliGroup G := by
  classical
  have hZ_ex : ∀ χ : Char G, ∃ ω : Circle, pauliZ χ * U = phaseOp ω * U * pauliZ χ :=
    fun χ ↦ hU (pauliZ χ) (pauliZ_mem_pauliGroup χ)
  choose α hα using hZ_ex
  have hα_mul : ∀ χ₁ χ₂ : Char G, α (χ₁ * χ₂) = α χ₁ * α χ₂ := by
    intro χ₁ χ₂
    have h12 := hα (χ₁ * χ₂)
    have hprod : pauliZ (χ₁ * χ₂) * U = phaseOp (α χ₁ * α χ₂) * U * pauliZ (χ₁ * χ₂) := by
      calc pauliZ (χ₁ * χ₂) * U
          = pauliZ χ₁ * (pauliZ χ₂ * U) := by rw [← pauliZ_mul, mul_assoc]
        _ = pauliZ χ₁ * (phaseOp (α χ₂) * U * pauliZ χ₂) := by rw [hα χ₂]
        _ = phaseOp (α χ₂) * (pauliZ χ₁ * U) * pauliZ χ₂ := by
            rw [← mul_assoc (pauliZ χ₁), ← mul_assoc (pauliZ χ₁),
              ← phaseOp_comm (α χ₂) (pauliZ χ₁)]
            simp only [mul_assoc]
        _ = phaseOp (α χ₂) * (phaseOp (α χ₁) * U * pauliZ χ₁) * pauliZ χ₂ := by rw [hα χ₁]
        _ = phaseOp (α χ₁ * α χ₂) * U * pauliZ (χ₁ * χ₂) := by
            simp only [← mul_assoc, phaseOp_mul, mul_comm (α χ₂) (α χ₁)]
            simp only [mul_assoc, pauliZ_mul]
    have heq : phaseOp (α (χ₁ * χ₂)) * (U * pauliZ (χ₁ * χ₂)) =
        phaseOp (α χ₁ * α χ₂) * (U * pauliZ (χ₁ * χ₂)) := by
      simpa only [mul_assoc] using h12.symm.trans hprod
    have hp := mul_right_cancel heq
    have hv := congrArg (fun (T : UnitaryOp G) ↦
      ((T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp 1) hp
    simp only [phaseOp_apply_ofLp, ket_apply, ite_true, mul_one] at hv
    exact Subtype.ext hv
  let αHom : Char (Char G) :=
    { toFun := fun χ ↦ Units.mk0 (α χ : ℂ) (Circle.coe_ne_zero (α χ))
      map_one' := by
        apply Units.ext
        have h1 : α 1 = 1 := by
          have := hα_mul 1 1
          simpa using this.symm
        simp [h1]
      map_mul' := fun χ₁ χ₂ ↦ by
        apply Units.ext
        simp [hα_mul χ₁ χ₂] }
  let g : G := doubleDualEquiv G αHom
  have hg_spec : ∀ χ : Char G, (α χ : ℂ) = (χ g : ℂ) := by
    intro χ
    exact (by simp [g, αHom] : (χ g : ℂ) = (α χ : ℂ)).symm
  have hX_ex : ∀ h : G, ∃ ω : Circle, pauliX h * U = phaseOp ω * U * pauliX h :=
    fun h ↦ hU (pauliX h) (pauliX_mem_pauliGroup h)
  choose β hβ using hX_ex
  have hβ_mul : ∀ h₁ h₂ : G, β (h₁ * h₂) = β h₁ * β h₂ := by
    intro h₁ h₂
    have h12 := hβ (h₁ * h₂)
    have hprod : pauliX (h₁ * h₂) * U = phaseOp (β h₁ * β h₂) * U * pauliX (h₁ * h₂) := by
      calc pauliX (h₁ * h₂) * U
          = pauliX h₁ * (pauliX h₂ * U) := by rw [← pauliX_mul, mul_assoc]
        _ = pauliX h₁ * (phaseOp (β h₂) * U * pauliX h₂) := by rw [hβ h₂]
        _ = phaseOp (β h₂) * (pauliX h₁ * U) * pauliX h₂ := by
            rw [← mul_assoc (pauliX h₁), ← mul_assoc (pauliX h₁),
              ← phaseOp_comm (β h₂) (pauliX h₁)]
            simp only [mul_assoc]
        _ = phaseOp (β h₂) * (phaseOp (β h₁) * U * pauliX h₁) * pauliX h₂ := by rw [hβ h₁]
        _ = phaseOp (β h₁ * β h₂) * U * pauliX (h₁ * h₂) := by
            simp only [← mul_assoc, phaseOp_mul, mul_comm (β h₂) (β h₁)]
            simp only [mul_assoc, pauliX_mul]
    have heq : phaseOp (β (h₁ * h₂)) * (U * pauliX (h₁ * h₂)) =
        phaseOp (β h₁ * β h₂) * (U * pauliX (h₁ * h₂)) := by
      simpa only [mul_assoc] using h12.symm.trans hprod
    have hp := mul_right_cancel heq
    have hv := congrArg (fun (T : UnitaryOp G) ↦
      ((T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp 1) hp
    simp only [phaseOp_apply_ofLp, ket_apply, ite_true, mul_one] at hv
    exact Subtype.ext hv
  let χ : Char G :=
    { toFun := fun h ↦ (Units.mk0 (β h : ℂ) (Circle.coe_ne_zero (β h)))⁻¹
      map_one' := by
        apply Units.ext
        have h1 : β 1 = 1 := by
          have := hβ_mul 1 1
          simpa using this.symm
        simp [h1]
      map_mul' := fun h₁ h₂ ↦ by
        apply Units.ext
        simp [hβ_mul h₁ h₂, mul_comm] }
  have hχ_spec : ∀ h : G, ((β h)⁻¹ : Circle) = charCircle χ h := by
    intro h
    apply Subtype.ext
    simp [χ]
  let v : EuclideanSpace ℂ G := (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))
  have hv_zero : ∀ h : G, h ≠ g → v.ofLp h = 0 := by
    intro h hh
    by_contra hne
    have hchar : ∀ φ : Char G, φ h = φ g := by
      intro φ
      apply Units.ext
      have hz := congrArg (fun (T : UnitaryOp G) ↦
        ((T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp h) (hα φ)
      simp only [unitaryOp_mul_apply, pauliZ_apply_ofLp, pauliZ_ket, map_one, Units.val_one,
        one_smul, phaseOp_apply_ofLp, hg_spec φ] at hz
      exact mul_right_cancel₀ hne hz
    exact hh (eq_of_forall_char_eq hchar)
  have hv_eq : v = v.ofLp g • ket g := by
    ext h
    by_cases hh : h = g
    · subst hh; simp [ket_apply]
    · simp [ket_apply, hh, hv_zero h hh]
  have hnorm : ‖v.ofLp g‖ = 1 := by
    have h1 : ‖v‖ = 1 := by
      simpa [v, norm_ket] using Unitary.norm_map U (ket (1 : G))
    rw [hv_eq, norm_smul, norm_ket, mul_one] at h1
    exact h1
  let ω : Circle := ⟨v.ofLp g, by
    change v.ofLp g ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact hnorm⟩
  rw [mem_pauliGroup_iff]
  refine ⟨ω, g, χ, ?_⟩
  apply unitaryOp_ext_ket
  intro h
  have hxh : U * pauliX h = phaseOp (β h)⁻¹ * pauliX h * U := by
    have h1 := hβ h
    have h2 : phaseOp (β h)⁻¹ * (pauliX h * U) =
        phaseOp (β h)⁻¹ * (phaseOp (β h) * U * pauliX h) :=
      congrArg (phaseOp (β h)⁻¹ * ·) h1
    rw [← mul_assoc (phaseOp (β h)⁻¹) (phaseOp (β h) * U),
      ← mul_assoc (phaseOp (β h)⁻¹) (phaseOp (β h)), phaseOp_mul, inv_mul_cancel,
      phaseOp_one, one_mul] at h2
    rw [← h2, mul_assoc]
  have hket := congrArg (fun (T : UnitaryOp G) ↦
    (T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))) hxh
  simp only [unitaryOp_mul_apply, pauliX_ket, mul_one] at hket
  rw [hket]
  change ((phaseOp (β h)⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
    ((pauliX h : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) v) = _
  rw [hv_eq, map_smul, map_smul, pauliX_ket, phaseOp_apply, hχ_spec h]
  simp only [unitaryOp_mul_apply, pauliZ_ket, map_smul, pauliX_ket]
  rw [phaseOp_apply]
  simp only [coe_charCircle, smul_smul, mul_comm h g, ω]
  congr 1
  ring

/-- Section 2 Proposition (`main.tex:166-180`): the five basic properties of $\mathrm{Pauli}(G)$.
For item (4), as stated in the source proof (`main.tex:193`), commuting with all Pauli operators
forces $U$ to be the identity up to a global phase $\omega \in U(1)$. -/
public theorem pauli_group_proposition (G : Type*) [CommGroup G] [Fintype G] :
    (∀ M ∈ pauliGroup G, ∀ ψ : EuclideanSpace ℂ G,
      ‖(M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ‖ = ‖ψ‖) ∧
    ((∀ g₀ g₁ : G, pauliX g₀ * pauliX g₁ = pauliX (g₀ * g₁)) ∧
      (∀ χ₀ χ₁ : Char G, pauliZ χ₀ * pauliZ χ₁ = pauliZ (χ₀ * χ₁))) ∧
    (∀ (g : G) (χ : Char G),
      pauliZ χ * pauliX g = phaseOp (charCircle χ g) * pauliX g * pauliZ χ) ∧
    (∀ U : UnitaryOp G, (∀ M ∈ pauliGroup G, M * U = U * M) → ∃ ω : Circle, U = phaseOp ω) ∧
    (∀ U : UnitaryOp G,
      (∀ M ∈ pauliGroup G, ∃ ω : Circle, M * U = phaseOp ω * U * M) → U ∈ pauliGroup G) := by
  refine ⟨fun M _ ψ ↦ Unitary.norm_map M ψ, ⟨pauliX_mul, pauliZ_mul⟩,
    fun g χ ↦ pauliZ_mul_pauliX χ g, centralizer_pauliGroup_eq_phase,
    mem_pauliGroup_of_commute_up_to_phase⟩

/-! ### Section 3 Proposition `clifford-prop`: Conjugations for $A_\tau, S_\xi, \mathcal{F}_i$ -/

/-- Helper: a unitary `U` lies in `cliffordGroup G` if `U * X_g * U⁻¹` and `U * Z_χ * U⁻¹` lie
in `pauliGroup G` for all `g, χ`. -/
public theorem mem_cliffordGroup_of_conj_generators {G : Type*} [CommGroup G] [Fintype G]
    {U : UnitaryOp G}
    (hX : ∀ g : G, U * pauliX g * U⁻¹ ∈ pauliGroup G)
    (hZ : ∀ χ : Char G, U * pauliZ χ * U⁻¹ ∈ pauliGroup G) :
    U ∈ cliffordGroup G := by
  rw [mem_cliffordGroup_iff]
  intro M hM
  obtain ⟨ω, g, χ, rfl⟩ := mem_pauliGroup_iff.mp hM
  have hrew : U * (phaseOp ω * pauliX g * pauliZ χ) * U⁻¹ =
      phaseOp ω * (U * pauliX g * U⁻¹) * (U * pauliZ χ * U⁻¹) := by
    calc U * (phaseOp ω * pauliX g * pauliZ χ) * U⁻¹
        = (U * phaseOp ω) * pauliX g * pauliZ χ * U⁻¹ := by simp only [mul_assoc]
      _ = (phaseOp ω * U) * pauliX g * pauliZ χ * U⁻¹ := by rw [phaseOp_comm ω U]
      _ = phaseOp ω * (U * pauliX g * U⁻¹) * (U * pauliZ χ * U⁻¹) := by group
  rw [hrew]
  exact mul_mem (mul_mem (phaseOp_mem_pauliGroup ω) (hX g)) (hZ χ)

/-- Proposition `clifford-prop` (1a): $A_\tau X_g A_\tau^\dagger = X_{\tau(g)}$. -/
public theorem autGate_conj_pauliX {G : Type*} [CommGroup G] [Fintype G]
    (τ : G ≃* G) (g : G) :
    autGate τ * pauliX g * (autGate τ)⁻¹ = pauliX (τ g) := by
  classical
  apply unitaryOp_ext_ket
  intro h
  simp [autGate_inv]

/-- Proposition `clifford-prop` (1b): $A_\tau Z_\chi A_\tau^\dagger = Z_{\chi \circ \tau^{-1}}$. -/
public theorem autGate_conj_pauliZ {G : Type*} [CommGroup G] [Fintype G]
    (τ : G ≃* G) (χ : Char G) :
    autGate τ * pauliZ χ * (autGate τ)⁻¹ = pauliZ (χ.comp τ.symm.toMonoidHom) := by
  classical
  apply unitaryOp_ext_ket
  intro h
  simp [autGate_inv, map_smul]

/-- Proposition `clifford-prop` (1): $A_\tau \in \mathrm{Cliff}(G)$. -/
public theorem autGate_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G]
    (τ : G ≃* G) : autGate τ ∈ cliffordGroup G :=
  mem_cliffordGroup_of_conj_generators
    (fun g ↦ by rw [autGate_conj_pauliX]; exact pauliX_mem_pauliGroup _)
    (fun χ ↦ by rw [autGate_conj_pauliZ]; exact pauliZ_mem_pauliGroup _)

/-- Proposition `clifford-prop` (2a):
$S_\xi X_g S_\xi^\dagger = \xi(g) X_g Z_{b_\xi(g, -)}$. -/
public theorem quadPhaseGate_conj_pauliX {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (g : G) :
    quadPhaseGate ξ * pauliX g * (quadPhaseGate ξ)⁻¹ =
      phaseOp (ξ.toCircle g) * pauliX g * pauliZ (ξ.bichar.toChar g) := by
  classical
  apply unitaryOp_ext_ket
  intro h
  simp only [unitaryOp_mul_apply, quadPhaseGate_inv, quadPhaseGate_ket, pauliX_ket, pauliZ_ket,
    phaseOp_apply, map_smul, smul_smul, QuadraticFormG.inv_apply, QuadraticFormG.coe_toCircle,
    SymBichar.toChar_apply, QuadraticFormG.bichar_apply]
  congr 1
  have hmul : (((ξ h)⁻¹ : ℂˣ) : ℂ) * (ξ (g * h) : ℂ) =
      ((ξ (g * h) * (ξ g * ξ h)⁻¹ : ℂˣ) : ℂ) * (ξ g : ℂ) := by
    norm_cast
    rw [mul_inv]
    calc (ξ h)⁻¹ * ξ (g * h)
        = (ξ h)⁻¹ * ξ (g * h) * ((ξ g)⁻¹ * ξ g) := by rw [inv_mul_cancel, mul_one]
      _ = ξ (g * h) * ((ξ g)⁻¹ * (ξ h)⁻¹) * ξ g := by ac_rfl
  exact hmul

/-- Proposition `clifford-prop` (2b): $S_\xi Z_\chi S_\xi^\dagger = Z_\chi$. -/
public theorem quadPhaseGate_conj_pauliZ {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (χ : Char G) :
    quadPhaseGate ξ * pauliZ χ * (quadPhaseGate ξ)⁻¹ = pauliZ χ := by
  classical
  apply unitaryOp_ext_ket
  intro h
  simp only [unitaryOp_mul_apply, quadPhaseGate_inv, quadPhaseGate_ket, pauliZ_ket, map_smul,
    smul_smul, QuadraticFormG.inv_apply]
  congr 1
  rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Proposition `clifford-prop` (2): $S_\xi \in \mathrm{Cliff}(G)$. -/
public theorem quadPhaseGate_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) : quadPhaseGate ξ ∈ cliffordGroup G :=
  mem_cliffordGroup_of_conj_generators
    (fun g ↦ by
      rw [quadPhaseGate_conj_pauliX, mem_pauliGroup_iff]
      exact ⟨ξ.toCircle g, g, ξ.bichar.toChar g, rfl⟩)
    (fun χ ↦ by
      rw [quadPhaseGate_conj_pauliZ]
      exact pauliZ_mem_pauliGroup χ)

/-- Proposition `clifford-prop` (3a):
$\mathcal{F}_i X_g \mathcal{F}_i^\dagger = Z_{\overline{g \circ i^{-1}}}$. -/
public theorem fourierGate_conj_pauliX {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (g : G) :
    fourierGate i * pauliX g * (fourierGate i)⁻¹ =
      pauliZ (((doubleDualEquiv G).symm g).comp i.symm.toMonoidHom)⁻¹ := by
  apply unitaryOp_ext_ofLp
  intro ψ h
  simp only [unitaryOp_mul_apply, fourierGate_apply_ofLp, pauliX_apply_ofLp,
    fourierGate_inv_apply_ofLp, pauliZ_apply_ofLp]
  have hshift :
      ∑ k : G, star (i.symm h k : ℂ) *
        (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
          ∑ m : G, (i.symm m (g⁻¹ * k) : ℂ) * ψ.ofLp m) =
      star (i.symm h g : ℂ) *
        ∑ k : G, star (i.symm h k : ℂ) *
          (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
            ∑ m : G, (i.symm m k : ℂ) * ψ.ofLp m) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun k ↦ ?_
    have hchar : star (i.symm h k : ℂ) = star (i.symm h g : ℂ) * star (i.symm h (g⁻¹ * k) : ℂ) := by
      have : g * (g⁻¹ * k) = k := by simp
      conv_lhs => rw [← this, map_mul, Units.val_mul, star_mul]
      rw [mul_comm]
    change star (i.symm h k : ℂ) * _ = star (i.symm h g : ℂ) * (star (i.symm h (g⁻¹ * k) : ℂ) * _)
    rw [hchar, mul_assoc]
    rfl
  rw [hshift, mul_left_comm]
  have hid :
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
        ∑ k : G, star (i.symm h k : ℂ) *
          (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
            ∑ m : G, (i.symm m k : ℂ) * ψ.ofLp m) = ψ.ofLp h := by
    have hmul := congrArg (fun (U : UnitaryOp G) ↦
      ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp h) (mul_inv_cancel (fourierGate i))
    simpa only [unitaryOp_mul_apply, unitaryOp_one_apply, fourierGate_apply_ofLp,
      fourierGate_inv_apply_ofLp] using hmul
  rw [hid, star_char_eq_inv]
  simp

/-- Proposition `clifford-prop` (3b):
$\mathcal{F}_i Z_\chi \mathcal{F}_i^\dagger = X_{i(\chi)}$. -/
public theorem fourierGate_conj_pauliZ {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (χ : Char G) :
    fourierGate i * pauliZ χ * (fourierGate i)⁻¹ = pauliX (i χ) := by
  apply unitaryOp_ext_ofLp
  intro ψ h
  simp only [unitaryOp_mul_apply, fourierGate_apply_ofLp, pauliZ_apply_ofLp,
    fourierGate_inv_apply_ofLp, pauliX_apply_ofLp]
  have hchar : ∀ k : G, star (i.symm h k : ℂ) * (χ k : ℂ) =
      star (i.symm ((i χ)⁻¹ * h) k : ℂ) := by
    intro k
    rw [star_char_eq_inv, star_char_eq_inv, map_mul, map_inv, MulEquiv.symm_apply_apply]
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, inv_inv, mul_inv, Units.val_mul]
    rw [mul_comm]
  have hrew :
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
        ∑ k : G, star (i.symm h k : ℂ) *
          ((χ k : ℂ) *
            (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
              ∑ m : G, (i.symm m k : ℂ) * ψ.ofLp m)) =
      ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
        ∑ k : G, star (i.symm ((i χ)⁻¹ * h) k : ℂ) *
          (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
            ∑ m : G, (i.symm m k : ℂ) * ψ.ofLp m) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, hchar k]
  rw [hrew]
  have hmul := congrArg (fun (U : UnitaryOp G) ↦
    ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ).ofLp ((i χ)⁻¹ * h))
    (mul_inv_cancel (fourierGate i))
  simpa only [unitaryOp_mul_apply, unitaryOp_one_apply, fourierGate_apply_ofLp,
    fourierGate_inv_apply_ofLp] using hmul

/-- Proposition `clifford-prop` (3): $\mathcal{F}_i \in \mathrm{Cliff}(G)$. -/
public theorem fourierGate_mem_cliffordGroup {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) : fourierGate i ∈ cliffordGroup G :=
  mem_cliffordGroup_of_conj_generators
    (fun g ↦ by rw [fourierGate_conj_pauliX]; exact pauliZ_mem_pauliGroup _)
    (fun χ ↦ by rw [fourierGate_conj_pauliZ]; exact pauliX_mem_pauliGroup _)

/-- Proposition `clifford-prop` (`main.tex:289-310`): all three elementary gate families
$A_\tau$, $S_\xi$, and $\mathcal{F}_i$ are Clifford gates with explicit conjugation formulas. -/
public theorem clifford_generators_proposition (G : Type*) [CommGroup G] [Fintype G] :
    (∀ τ : G ≃* G, autGate τ ∈ cliffordGroup G ∧
      (∀ g : G, autGate τ * pauliX g * (autGate τ)⁻¹ = pauliX (τ g)) ∧
      (∀ χ : Char G, autGate τ * pauliZ χ * (autGate τ)⁻¹ =
        pauliZ (χ.comp τ.symm.toMonoidHom))) ∧
    (∀ ξ : QuadraticFormG G, quadPhaseGate ξ ∈ cliffordGroup G ∧
      (∀ g : G, quadPhaseGate ξ * pauliX g * (quadPhaseGate ξ)⁻¹ =
        phaseOp (ξ.toCircle g) * pauliX g * pauliZ (ξ.bichar.toChar g)) ∧
      (∀ χ : Char G, quadPhaseGate ξ * pauliZ χ * (quadPhaseGate ξ)⁻¹ = pauliZ χ)) ∧
    (∀ i : Char G ≃* G, fourierGate i ∈ cliffordGroup G ∧
      (∀ g : G, fourierGate i * pauliX g * (fourierGate i)⁻¹ =
        pauliZ (((doubleDualEquiv G).symm g).comp i.symm.toMonoidHom)⁻¹) ∧
      (∀ χ : Char G, fourierGate i * pauliZ χ * (fourierGate i)⁻¹ = pauliX (i χ))) :=
  ⟨fun τ ↦ ⟨autGate_mem_cliffordGroup τ, autGate_conj_pauliX τ, autGate_conj_pauliZ τ⟩,
   fun ξ ↦ ⟨quadPhaseGate_mem_cliffordGroup ξ, quadPhaseGate_conj_pauliX ξ,
     quadPhaseGate_conj_pauliZ ξ⟩,
   fun i ↦ ⟨fourierGate_mem_cliffordGroup i, fourierGate_conj_pauliX i,
     fourierGate_conj_pauliZ i⟩⟩

/-! ### Section 3 Proposition (`main.tex:340-370`): The $\mathrm{C}X$ gate -/

/-- $\mathrm{C}X$ is a Clifford gate on $G \times G$. -/
public theorem cxGate_mem_cliffordGroup (G : Type*) [CommGroup G] [Fintype G] :
    cxGate G ∈ cliffordGroup (G × G) := by
  have heq : cxGate G = autGate (cxAut G) := by
    classical
    apply unitaryOp_ext_ket
    rintro ⟨g, h⟩
    simp
  rw [heq]
  exact autGate_mem_cliffordGroup (cxAut G)

/-- First $\mathrm{C}X$ commutation identity (`main.tex:343-346`):
$(X_g \otimes I)\,\mathrm{C}X = \mathrm{C}X\,(X_g \otimes X_{g^{-1}})$. -/
public theorem cxGate_comm_pauliX_left {G : Type*} [CommGroup G] [Fintype G] (g : G) :
    tensorOp (pauliX g) 1 * cxGate G = cxGate G * tensorOp (pauliX g) (pauliX g⁻¹) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨a, b⟩
  simp only [unitaryOp_mul_apply, cxGate_ket, tensorOp_ket, pauliX_ket, unitaryOp_one_apply,
    prodState_ket]
  congr 1
  ext
  · rfl
  · simp [mul_comm g a, mul_assoc]

/-- Second $\mathrm{C}X$ commutation identity (`main.tex:350-353`):
$(Z_\chi \otimes I)\,\mathrm{C}X = \mathrm{C}X\,(Z_\chi \otimes I)$. -/
public theorem cxGate_comm_pauliZ_left {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    tensorOp (pauliZ χ) 1 * cxGate G = cxGate G * tensorOp (pauliZ χ) 1 := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨a, b⟩
  simp [prodState_smul_left, prodState_ket, map_smul]

/-- Third $\mathrm{C}X$ commutation identity (`main.tex:357-360`):
$(I \otimes X_g)\,\mathrm{C}X = \mathrm{C}X\,(I \otimes X_g)$. -/
public theorem cxGate_comm_pauliX_right {G : Type*} [CommGroup G] [Fintype G] (g : G) :
    tensorOp 1 (pauliX g) * cxGate G = cxGate G * tensorOp 1 (pauliX g) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨a, b⟩
  simp [prodState_ket, mul_left_comm]

/-- Fourth $\mathrm{C}X$ commutation identity (`main.tex:364-367`):
$(I \otimes Z_\chi)\,\mathrm{C}X = \mathrm{C}X\,(Z_\chi \otimes Z_\chi)$. -/
public theorem cxGate_comm_pauliZ_right {G : Type*} [CommGroup G] [Fintype G] (χ : Char G) :
    tensorOp 1 (pauliZ χ) * cxGate G = cxGate G * tensorOp (pauliZ χ) (pauliZ χ) := by
  classical
  apply unitaryOp_ext_ket
  rintro ⟨a, b⟩
  have hsmul_r : ∀ (c : ℂ) (u v : EuclideanSpace ℂ G),
      prodState u (c • v) = c • prodState u v := fun c u v ↦ by
    ext ⟨x, y⟩; simp [prodState_apply]; ring
  simp only [unitaryOp_mul_apply, cxGate_ket, tensorOp_ket, unitaryOp_one_apply, pauliZ_ket,
    map_mul, Units.val_mul]
  rw [hsmul_r, prodState_smul_left, hsmul_r, prodState_ket, prodState_ket, map_smul, map_smul,
    cxGate_ket, smul_smul]

/-- Section 3 $\mathrm{C}X$ Proposition (`main.tex:340-370`): $\mathrm{C}X$ is Clifford and
satisfies all four Pauli commutation identities. -/
public theorem cxGate_clifford_proposition (G : Type*) [CommGroup G] [Fintype G] :
    cxGate G ∈ cliffordGroup (G × G) ∧
    (∀ g : G, tensorOp (pauliX g) 1 * cxGate G = cxGate G * tensorOp (pauliX g) (pauliX g⁻¹)) ∧
    (∀ χ : Char G, tensorOp (pauliZ χ) 1 * cxGate G = cxGate G * tensorOp (pauliZ χ) 1) ∧
    (∀ g : G, tensorOp 1 (pauliX g) * cxGate G = cxGate G * tensorOp 1 (pauliX g)) ∧
    (∀ χ : Char G, tensorOp 1 (pauliZ χ) * cxGate G =
      cxGate G * tensorOp (pauliZ χ) (pauliZ χ)) :=
  ⟨cxGate_mem_cliffordGroup G, cxGate_comm_pauliX_left, cxGate_comm_pauliZ_left,
   cxGate_comm_pauliX_right, cxGate_comm_pauliZ_right⟩

/-! ### Section 7 Proposition `short-exact`: Exactness of Pauli → Clifford → Symplectic -/

/-- The relative phase $\beta((g_0, \chi_0), (g_1, \chi_1))$ viewed on the unit circle. -/
public noncomputable def symplecticFormCircle {G : Type*} [CommGroup G] [Finite G]
    (x y : G × Char G) : Circle :=
  charCircle x.2 y.1 * (charCircle y.2 x.1)⁻¹

@[simp]
public theorem coe_symplecticFormCircle {G : Type*} [CommGroup G] [Finite G]
    (x y : G × Char G) : (symplecticFormCircle x y : ℂ) = (symplecticForm G x y : ℂ) := by
  rcases x with ⟨g₀, χ₀⟩
  rcases y with ⟨g₁, χ₁⟩
  simp [symplecticFormCircle, symplecticForm_apply]

/-- Relative phase upon commuting two Pauli operators (`main.tex:543`):
$(X_{g_0} Z_{\chi_0})(X_{g_1} Z_{\chi_1}) = \beta((g_0, \chi_0), (g_1, \chi_1))
(X_{g_1} Z_{\chi_1})(X_{g_0} Z_{\chi_0})$. -/
public theorem pauliXZ_comm_phase {G : Type*} [CommGroup G] [Fintype G]
    (x y : G × Char G) :
    (pauliX x.1 * pauliZ x.2) * (pauliX y.1 * pauliZ y.2) =
      phaseOp (symplecticFormCircle x y) *
        ((pauliX y.1 * pauliZ y.2) * (pauliX x.1 * pauliZ x.2)) := by
  have h1 : (pauliX x.1 * pauliZ x.2) * (pauliX y.1 * pauliZ y.2) =
      phaseOp (charCircle x.2 y.1) * pauliX (x.1 * y.1) * pauliZ (x.2 * y.2) := by
    calc (pauliX x.1 * pauliZ x.2) * (pauliX y.1 * pauliZ y.2)
        = pauliX x.1 * (pauliZ x.2 * pauliX y.1) * pauliZ y.2 := by simp only [mul_assoc]
      _ = pauliX x.1 * (phaseOp (charCircle x.2 y.1) * pauliX y.1 * pauliZ x.2) *
            pauliZ y.2 := by rw [pauliZ_mul_pauliX]
      _ = (pauliX x.1 * phaseOp (charCircle x.2 y.1)) * pauliX y.1 * pauliZ x.2 *
            pauliZ y.2 := by simp only [mul_assoc]
      _ = (phaseOp (charCircle x.2 y.1) * pauliX x.1) * pauliX y.1 * pauliZ x.2 *
            pauliZ y.2 := by rw [phaseOp_comm]
      _ = phaseOp (charCircle x.2 y.1) * pauliX (x.1 * y.1) * pauliZ (x.2 * y.2) := by
          simp only [pauliX_mul, pauliZ_mul, mul_assoc]
  have h2 : (pauliX y.1 * pauliZ y.2) * (pauliX x.1 * pauliZ x.2) =
      phaseOp (charCircle y.2 x.1) * pauliX (x.1 * y.1) * pauliZ (x.2 * y.2) := by
    calc (pauliX y.1 * pauliZ y.2) * (pauliX x.1 * pauliZ x.2)
        = pauliX y.1 * (pauliZ y.2 * pauliX x.1) * pauliZ x.2 := by simp only [mul_assoc]
      _ = pauliX y.1 * (phaseOp (charCircle y.2 x.1) * pauliX x.1 * pauliZ y.2) *
            pauliZ x.2 := by rw [pauliZ_mul_pauliX]
      _ = (pauliX y.1 * phaseOp (charCircle y.2 x.1)) * pauliX x.1 * pauliZ y.2 *
            pauliZ x.2 := by simp only [mul_assoc]
      _ = (phaseOp (charCircle y.2 x.1) * pauliX y.1) * pauliX x.1 * pauliZ y.2 *
            pauliZ x.2 := by rw [phaseOp_comm]
      _ = phaseOp (charCircle y.2 x.1) * pauliX (x.1 * y.1) * pauliZ (x.2 * y.2) := by
          simp only [pauliX_mul, pauliZ_mul, mul_comm y.1 x.1, mul_comm y.2 x.2, mul_assoc]
  rw [h1, h2, symplecticFormCircle]
  simp only [← mul_assoc, phaseOp_mul]
  congr 2
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Underlying automorphism of $G \times \widehat{G}$ induced by a Clifford operator $U$. -/
private noncomputable def cliffordToAutFun {G : Type*} [CommGroup G] [Fintype G]
    (U : cliffordGroup G) (p : G × Char G) : G × Char G :=
  let h := mem_pauliGroup_iff.mp ((mem_cliffordGroup_iff.mp U.property) (pauliX p.1 * pauliZ p.2)
    (mul_mem (pauliX_mem_pauliGroup p.1) (pauliZ_mem_pauliGroup p.2)))
  (h.choose_spec.choose, h.choose_spec.choose_spec.choose)

private theorem cliffordToAutFun_spec {G : Type*} [CommGroup G] [Fintype G]
    (U : cliffordGroup G) (p : G × Char G) :
    ∃ ω : Circle, U.1 * (pauliX p.1 * pauliZ p.2) * U.1⁻¹ =
      phaseOp ω * pauliX (cliffordToAutFun U p).1 * pauliZ (cliffordToAutFun U p).2 := by
  let h := mem_pauliGroup_iff.mp ((mem_cliffordGroup_iff.mp U.property) (pauliX p.1 * pauliZ p.2)
    (mul_mem (pauliX_mem_pauliGroup p.1) (pauliZ_mem_pauliGroup p.2)))
  exact ⟨h.choose, h.choose_spec.choose_spec.choose_spec⟩

private theorem cliffordToAutFun_unique {G : Type*} [CommGroup G] [Fintype G]
    (U : cliffordGroup G) {p q : G × Char G} {ω : Circle}
    (h : U.1 * (pauliX p.1 * pauliZ p.2) * U.1⁻¹ = phaseOp ω * pauliX q.1 * pauliZ q.2) :
    cliffordToAutFun U p = q := by
  obtain ⟨ω', h'⟩ := cliffordToAutFun_spec U p
  obtain ⟨_, h1, h2⟩ := pauli_normal_form_unique (h'.symm.trans h)
  exact Prod.ext h1 h2

/-- The natural homomorphism $\mathrm{Cliff}(G) \to \mathrm{Sp}(G)$ (`main.tex:535-548`). -/
public noncomputable def cliffordToSymplectic (G : Type*) [CommGroup G] [Fintype G] :
    cliffordGroup G →* symplecticGroup G := by
  have hmul : ∀ (U : cliffordGroup G) (p q : G × Char G),
      cliffordToAutFun U (p * q) = cliffordToAutFun U p * cliffordToAutFun U q := by
    intro U p q
    obtain ⟨ω₁, h₁⟩ := cliffordToAutFun_spec U p
    obtain ⟨ω₂, h₂⟩ := cliffordToAutFun_spec U q
    have hprod : pauliX (p * q).1 * pauliZ (p * q).2 =
        phaseOp (charCircle p.2 q.1)⁻¹ *
          ((pauliX p.1 * pauliZ p.2) * (pauliX q.1 * pauliZ q.2)) := by
      have hcomm : (pauliX p.1 * pauliZ p.2) * (pauliX q.1 * pauliZ q.2) =
          phaseOp (charCircle p.2 q.1) * (pauliX (p.1 * q.1) * pauliZ (p.2 * q.2)) := by
        calc (pauliX p.1 * pauliZ p.2) * (pauliX q.1 * pauliZ q.2)
            = pauliX p.1 * (pauliZ p.2 * pauliX q.1) * pauliZ q.2 := by simp only [mul_assoc]
          _ = pauliX p.1 * (phaseOp (charCircle p.2 q.1) * pauliX q.1 * pauliZ p.2) *
                pauliZ q.2 := by rw [pauliZ_mul_pauliX]
          _ = (pauliX p.1 * phaseOp (charCircle p.2 q.1)) * pauliX q.1 * pauliZ p.2 *
                pauliZ q.2 := by simp only [mul_assoc]
          _ = (phaseOp (charCircle p.2 q.1) * pauliX p.1) * pauliX q.1 * pauliZ p.2 *
                pauliZ q.2 := by rw [phaseOp_comm]
          _ = phaseOp (charCircle p.2 q.1) * (pauliX (p.1 * q.1) * pauliZ (p.2 * q.2)) := by
              simp only [pauliX_mul, pauliZ_mul, mul_assoc]
      rw [hcomm, ← mul_assoc, phaseOp_mul, inv_mul_cancel, phaseOp_one, one_mul]
      rfl
    have hconj : U.1 * (pauliX (p * q).1 * pauliZ (p * q).2) * U.1⁻¹ =
        phaseOp ((charCircle p.2 q.1)⁻¹ * ω₁ * ω₂ *
          charCircle (cliffordToAutFun U p).2 (cliffordToAutFun U q).1) *
          pauliX ((cliffordToAutFun U p).1 * (cliffordToAutFun U q).1) *
          pauliZ ((cliffordToAutFun U p).2 * (cliffordToAutFun U q).2) := by
      have hc1 : U.1 * (pauliX (p * q).1 * pauliZ (p * q).2) * U.1⁻¹ =
          phaseOp (charCircle p.2 q.1)⁻¹ *
            ((U.1 * (pauliX p.1 * pauliZ p.2) * U.1⁻¹) *
              (U.1 * (pauliX q.1 * pauliZ q.2) * U.1⁻¹)) := by
        rw [hprod]
        calc U.1 * (phaseOp (charCircle p.2 q.1)⁻¹ *
              (pauliX p.1 * pauliZ p.2 * (pauliX q.1 * pauliZ q.2))) * U.1⁻¹
            = (U.1 * phaseOp (charCircle p.2 q.1)⁻¹) *
              (pauliX p.1 * pauliZ p.2 * (pauliX q.1 * pauliZ q.2)) * U.1⁻¹ := by
              simp only [mul_assoc]
          _ = (phaseOp (charCircle p.2 q.1)⁻¹ * U.1) *
              (pauliX p.1 * pauliZ p.2 * (pauliX q.1 * pauliZ q.2)) * U.1⁻¹ := by
              rw [phaseOp_comm]
          _ = phaseOp (charCircle p.2 q.1)⁻¹ *
              ((U.1 * (pauliX p.1 * pauliZ p.2) * U.1⁻¹) *
                (U.1 * (pauliX q.1 * pauliZ q.2) * U.1⁻¹)) := by group
      rw [hc1, h₁, h₂]
      set a := cliffordToAutFun U p
      set b := cliffordToAutFun U q
      calc phaseOp (charCircle p.2 q.1)⁻¹ *
            (phaseOp ω₁ * pauliX a.1 * pauliZ a.2 * (phaseOp ω₂ * pauliX b.1 * pauliZ b.2))
          = phaseOp (charCircle p.2 q.1)⁻¹ * (phaseOp ω₁ *
              (pauliX a.1 * (pauliZ a.2 * (phaseOp ω₂ * (pauliX b.1 * pauliZ b.2))))) := by
            simp only [mul_assoc]
        _ = phaseOp (charCircle p.2 q.1)⁻¹ * (phaseOp ω₁ * (phaseOp ω₂ *
              (pauliX a.1 * (pauliZ a.2 * (pauliX b.1 * pauliZ b.2))))) := by
            rw [← mul_assoc (pauliZ a.2), ← phaseOp_comm ω₂ (pauliZ a.2), mul_assoc (phaseOp ω₂),
              ← mul_assoc (pauliX a.1), ← phaseOp_comm ω₂ (pauliX a.1), mul_assoc (phaseOp ω₂)]
        _ = phaseOp (charCircle p.2 q.1)⁻¹ * (phaseOp ω₁ * (phaseOp ω₂ *
              (pauliX a.1 * ((phaseOp (charCircle a.2 b.1) * pauliX b.1 * pauliZ a.2) *
                pauliZ b.2)))) := by
            rw [← mul_assoc (pauliZ a.2) (pauliX b.1), pauliZ_mul_pauliX]
        _ = phaseOp (charCircle p.2 q.1)⁻¹ * (phaseOp ω₁ * (phaseOp ω₂ *
              (phaseOp (charCircle a.2 b.1) *
                (pauliX a.1 * (pauliX b.1 * (pauliZ a.2 * pauliZ b.2)))))) := by
            simp only [mul_assoc]
            rw [← mul_assoc (pauliX a.1), ← phaseOp_comm (charCircle a.2 b.1) (pauliX a.1),
              mul_assoc (phaseOp (charCircle a.2 b.1))]
        _ = phaseOp ((charCircle p.2 q.1)⁻¹ * ω₁ * ω₂ * charCircle a.2 b.1) *
              pauliX (a.1 * b.1) * pauliZ (a.2 * b.2) := by
            simp only [← mul_assoc, phaseOp_mul, pauliX_mul, pauliZ_mul]
    exact cliffordToAutFun_unique U hconj
  have hcomp : ∀ (U V : cliffordGroup G) (p : G × Char G),
      cliffordToAutFun (U * V) p = cliffordToAutFun U (cliffordToAutFun V p) := by
    intro U V p
    obtain ⟨ω₁, h₁⟩ := cliffordToAutFun_spec V p
    obtain ⟨ω₂, h₂⟩ := cliffordToAutFun_spec U (cliffordToAutFun V p)
    have hconj : (U * V).1 * (pauliX p.1 * pauliZ p.2) * (U * V).1⁻¹ =
        phaseOp (ω₁ * ω₂) * pauliX (cliffordToAutFun U (cliffordToAutFun V p)).1 *
          pauliZ (cliffordToAutFun U (cliffordToAutFun V p)).2 := by
      have hsub : (U * V).1 * (pauliX p.1 * pauliZ p.2) * (U * V).1⁻¹ =
          U.1 * (V.1 * (pauliX p.1 * pauliZ p.2) * V.1⁻¹) * U.1⁻¹ := by
        change (U.1 * V.1) * (pauliX p.1 * pauliZ p.2) * (U.1 * V.1)⁻¹ = _
        group
      rw [hsub, h₁]
      calc U.1 * (phaseOp ω₁ * pauliX (cliffordToAutFun V p).1 *
            pauliZ (cliffordToAutFun V p).2) * U.1⁻¹
          = (U.1 * phaseOp ω₁) * (pauliX (cliffordToAutFun V p).1 *
              pauliZ (cliffordToAutFun V p).2) * U.1⁻¹ := by simp only [mul_assoc]
        _ = (phaseOp ω₁ * U.1) * (pauliX (cliffordToAutFun V p).1 *
              pauliZ (cliffordToAutFun V p).2) * U.1⁻¹ := by rw [phaseOp_comm]
        _ = phaseOp ω₁ * (U.1 * (pauliX (cliffordToAutFun V p).1 *
              pauliZ (cliffordToAutFun V p).2) * U.1⁻¹) := by simp only [mul_assoc]
        _ = phaseOp ω₁ * (phaseOp ω₂ * pauliX (cliffordToAutFun U (cliffordToAutFun V p)).1 *
              pauliZ (cliffordToAutFun U (cliffordToAutFun V p)).2) := by rw [h₂]
        _ = phaseOp (ω₁ * ω₂) * pauliX (cliffordToAutFun U (cliffordToAutFun V p)).1 *
              pauliZ (cliffordToAutFun U (cliffordToAutFun V p)).2 := by
            simp only [← mul_assoc, phaseOp_mul]
    exact cliffordToAutFun_unique (U * V) hconj
  have hone : ∀ p : G × Char G, cliffordToAutFun (1 : cliffordGroup G) p = p := by
    intro p
    apply cliffordToAutFun_unique (1 : cliffordGroup G) (ω := 1)
    simp
  have hsymp : ∀ (U : cliffordGroup G) (x y : G × Char G),
      symplecticForm G (cliffordToAutFun U x) (cliffordToAutFun U y) = symplecticForm G x y := by
    intro U x y
    obtain ⟨ωx, hx⟩ := cliffordToAutFun_spec U x
    obtain ⟨ωy, hy⟩ := cliffordToAutFun_spec U y
    set Px := pauliX x.1 * pauliZ x.2
    set Py := pauliX y.1 * pauliZ y.2
    set Qx := pauliX (cliffordToAutFun U x).1 * pauliZ (cliffordToAutFun U x).2
    set Qy := pauliX (cliffordToAutFun U y).1 * pauliZ (cliffordToAutFun U y).2
    have h1 : (U.1 * Px * U.1⁻¹) * (U.1 * Py * U.1⁻¹) =
        phaseOp (symplecticFormCircle x y) * ((U.1 * Py * U.1⁻¹) * (U.1 * Px * U.1⁻¹)) := by
      have hstep : (U.1 * Px * U.1⁻¹) * (U.1 * Py * U.1⁻¹) = U.1 * (Px * Py) * U.1⁻¹ := by group
      have hstep2 : (U.1 * Py * U.1⁻¹) * (U.1 * Px * U.1⁻¹) = U.1 * (Py * Px) * U.1⁻¹ := by group
      rw [hstep, hstep2, pauliXZ_comm_phase x y]
      calc U.1 * (phaseOp (symplecticFormCircle x y) * (Py * Px)) * U.1⁻¹
          = (U.1 * phaseOp (symplecticFormCircle x y)) * (Py * Px) * U.1⁻¹ := by
            simp only [mul_assoc]
        _ = (phaseOp (symplecticFormCircle x y) * U.1) * (Py * Px) * U.1⁻¹ := by
            rw [phaseOp_comm]
        _ = phaseOp (symplecticFormCircle x y) * (U.1 * (Py * Px) * U.1⁻¹) := by
            simp only [mul_assoc]
    have h2 : (U.1 * Px * U.1⁻¹) * (U.1 * Py * U.1⁻¹) =
        phaseOp (symplecticFormCircle (cliffordToAutFun U x) (cliffordToAutFun U y)) *
          ((U.1 * Py * U.1⁻¹) * (U.1 * Px * U.1⁻¹)) := by
      have hx' : U.1 * Px * U.1⁻¹ = phaseOp ωx * Qx := by simpa [Px, Qx, mul_assoc] using hx
      have hy' : U.1 * Py * U.1⁻¹ = phaseOp ωy * Qy := by simpa [Py, Qy, mul_assoc] using hy
      rw [hx', hy']
      calc (phaseOp ωx * Qx) * (phaseOp ωy * Qy)
          = phaseOp ωx * (Qx * phaseOp ωy) * Qy := by simp only [mul_assoc]
        _ = phaseOp ωx * (phaseOp ωy * Qx) * Qy := by rw [← phaseOp_comm ωy Qx]
        _ = phaseOp (ωx * ωy) * (Qx * Qy) := by
            rw [← phaseOp_mul]
            simp only [mul_assoc]
        _ = phaseOp (ωx * ωy) *
              (phaseOp (symplecticFormCircle (cliffordToAutFun U x) (cliffordToAutFun U y)) *
                (Qy * Qx)) := by rw [pauliXZ_comm_phase]
        _ = phaseOp (symplecticFormCircle (cliffordToAutFun U x) (cliffordToAutFun U y)) *
              (phaseOp (ωy * ωx) * (Qy * Qx)) := by
            simp only [← mul_assoc, phaseOp_mul]
            congr 2
            ac_rfl
        _ = phaseOp (symplecticFormCircle (cliffordToAutFun U x) (cliffordToAutFun U y)) *
              ((phaseOp ωy * Qy) * (phaseOp ωx * Qx)) := by
            congr 1
            calc phaseOp (ωy * ωx) * (Qy * Qx)
                = phaseOp ωy * (phaseOp ωx * Qy) * Qx := by
                  rw [← phaseOp_mul]
                  simp only [mul_assoc]
              _ = phaseOp ωy * (Qy * phaseOp ωx) * Qx := by rw [phaseOp_comm ωx Qy]
              _ = (phaseOp ωy * Qy) * (phaseOp ωx * Qx) := by simp only [mul_assoc]
    have hp := mul_right_cancel (h2.symm.trans h1)
    classical
    have hval := congrArg (fun (T : UnitaryOp G) ↦
      ((T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp 1) hp
    have hval' : (symplecticFormCircle (cliffordToAutFun U x) (cliffordToAutFun U y) : ℂ) =
        (symplecticFormCircle x y : ℂ) := by
      simpa [ket_apply] using hval
    apply Units.ext
    simpa [coe_symplecticFormCircle] using hval'
  refine
    { toFun := fun U ↦
        ⟨{ toFun := cliffordToAutFun U
           invFun := cliffordToAutFun U⁻¹
           left_inv := fun p ↦ by rw [← hcomp, inv_mul_cancel, hone]
           right_inv := fun p ↦ by rw [← hcomp, mul_inv_cancel, hone]
           map_mul' := hmul U }, mem_symplecticGroup_iff.mpr (hsymp U)⟩
      map_one' := by
        apply Subtype.ext; apply MulEquiv.ext; intro p; exact hone p
      map_mul' := fun U V ↦ by
        apply Subtype.ext; apply MulEquiv.ext; intro p; exact hcomp U V p }

/-- Specification of `cliffordToSymplectic`: conjugating $X_g Z_\chi$ by $U$ produces
$\Phi(U)(g, \chi)$ up to global phase. -/
public theorem cliffordToSymplectic_spec {G : Type*} [CommGroup G] [Fintype G]
    (U : cliffordGroup G) (p : G × Char G) :
    ∃ ω : Circle, U.1 * (pauliX p.1 * pauliZ p.2) * U.1⁻¹ =
      phaseOp ω * pauliX ((cliffordToSymplectic G U).1 p).1 *
        pauliZ ((cliffordToSymplectic G U).1 p).2 :=
  cliffordToAutFun_spec U p

/-- Uniqueness criterion for evaluating `cliffordToSymplectic`. -/
public theorem cliffordToSymplectic_apply_eq {G : Type*} [CommGroup G] [Fintype G]
    (U : cliffordGroup G) {p q : G × Char G} {ω : Circle}
    (h : U.1 * (pauliX p.1 * pauliZ p.2) * U.1⁻¹ = phaseOp ω * pauliX q.1 * pauliZ q.2) :
    (cliffordToSymplectic G U).1 p = q :=
  cliffordToAutFun_unique U h

/-- Inclusion homomorphism $\mathrm{Pauli}(G) \hookrightarrow \mathrm{Cliff}(G)$. -/
public noncomputable def pauliIncl (G : Type*) [CommGroup G] [Fintype G] :
    pauliGroup G →* cliffordGroup G :=
  Subgroup.inclusion (pauliGroup_le_cliffordGroup G)

@[simp]
public theorem pauliIncl_apply {G : Type*} [CommGroup G] [Fintype G] (P : pauliGroup G) :
    (pauliIncl G P).1 = P.1 := by
  rfl

/-- Proposition `short-exact` (`main.tex:535-548`): the sequence
$1 \to \mathrm{Pauli}(G) \to \mathrm{Cliff}(G) \to \mathrm{Sp}(G)$ is exact. -/
public theorem short_exact_pauli_clifford_symplectic (G : Type*) [CommGroup G] [Fintype G] :
    Function.Injective (pauliIncl G) ∧
      (cliffordToSymplectic G).ker = (pauliIncl G).range := by
  refine ⟨Subgroup.inclusion_injective (pauliGroup_le_cliffordGroup G), ?_⟩
  ext U
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, pauliIncl]
  constructor
  · intro hU
    have hcomm : ∀ M ∈ pauliGroup G, ∃ ω : Circle, M * U.1 = phaseOp ω * U.1 * M := by
      intro M hM
      obtain ⟨ω₀, g, χ, rfl⟩ := mem_pauliGroup_iff.mp hM
      obtain ⟨ω, hω⟩ := cliffordToSymplectic_spec U (g, χ)
      have hfix : (cliffordToSymplectic G U).1 (g, χ) = (g, χ) := by
        rw [hU]; rfl
      rw [hfix] at hω
      refine ⟨ω⁻¹, ?_⟩
      have h1 : (pauliX g * pauliZ χ) * U.1 = phaseOp ω⁻¹ * U.1 * (pauliX g * pauliZ χ) := by
        have ha : U.1 * (pauliX g * pauliZ χ) =
            phaseOp ω * (pauliX g * pauliZ χ) * U.1 := by
          have := congrArg (· * U.1) hω
          simpa [mul_assoc] using this
        have hb : phaseOp ω⁻¹ * (U.1 * (pauliX g * pauliZ χ)) =
            (pauliX g * pauliZ χ) * U.1 := by
          rw [ha, ← mul_assoc, ← mul_assoc, phaseOp_mul, inv_mul_cancel, phaseOp_one, one_mul]
        simpa [mul_assoc] using hb.symm
      calc (phaseOp ω₀ * pauliX g * pauliZ χ) * U.1
          = phaseOp ω₀ * ((pauliX g * pauliZ χ) * U.1) := by simp only [mul_assoc]
        _ = phaseOp ω₀ * (phaseOp ω⁻¹ * U.1 * (pauliX g * pauliZ χ)) := by rw [h1]
        _ = phaseOp ω⁻¹ * U.1 * (phaseOp ω₀ * pauliX g * pauliZ χ) := by
            calc phaseOp ω₀ * (phaseOp ω⁻¹ * U.1 * (pauliX g * pauliZ χ))
                = (phaseOp ω₀ * phaseOp ω⁻¹) * U.1 * (pauliX g * pauliZ χ) := by
                  simp only [mul_assoc]
              _ = (phaseOp ω⁻¹ * phaseOp ω₀) * U.1 * (pauliX g * pauliZ χ) := by
                  rw [phaseOp_mul, phaseOp_mul, mul_comm ω₀ ω⁻¹]
              _ = phaseOp ω⁻¹ * (phaseOp ω₀ * U.1) * (pauliX g * pauliZ χ) := by
                  simp only [mul_assoc]
              _ = phaseOp ω⁻¹ * (U.1 * phaseOp ω₀) * (pauliX g * pauliZ χ) := by
                  rw [phaseOp_comm ω₀ U.1]
              _ = phaseOp ω⁻¹ * U.1 * (phaseOp ω₀ * pauliX g * pauliZ χ) := by
                  simp only [mul_assoc]
    have hmem : U.1 ∈ pauliGroup G := mem_pauliGroup_of_commute_up_to_phase U.1 hcomm
    exact ⟨⟨U.1, hmem⟩, rfl⟩
  · rintro ⟨⟨P, hP⟩, rfl⟩
    apply Subtype.ext
    apply MulEquiv.ext
    intro p
    obtain ⟨ω₀, g₀, χ₀, rfl⟩ := mem_pauliGroup_iff.mp hP
    apply cliffordToSymplectic_apply_eq
      ((Subgroup.inclusion (pauliGroup_le_cliffordGroup G))
        ⟨phaseOp ω₀ * pauliX g₀ * pauliZ χ₀, hP⟩)
      (ω := symplecticFormCircle (g₀, χ₀) p)
    have hcomm := pauliXZ_comm_phase (g₀, χ₀) p
    set A := pauliX g₀ * pauliZ χ₀
    set B := pauliX p.1 * pauliZ p.2
    have hAB : A * B * A⁻¹ = phaseOp (symplecticFormCircle (g₀, χ₀) p) * B := by
      calc A * B * A⁻¹
          = (phaseOp (symplecticFormCircle (g₀, χ₀) p) * (B * A)) * A⁻¹ := by rw [hcomm]
        _ = phaseOp (symplecticFormCircle (g₀, χ₀) p) * B := by group
    calc (phaseOp ω₀ * pauliX g₀ * pauliZ χ₀) * B * (phaseOp ω₀ * pauliX g₀ * pauliZ χ₀)⁻¹
        = (phaseOp ω₀ * A) * B * (phaseOp ω₀ * A)⁻¹ := by simp only [A, mul_assoc]
      _ = phaseOp ω₀ * (A * B * A⁻¹) * phaseOp ω₀⁻¹ := by
          simp only [mul_inv_rev, phaseOp_inv, mul_assoc]
      _ = phaseOp ω₀ * phaseOp ω₀⁻¹ * (A * B * A⁻¹) := by
          rw [mul_assoc (phaseOp ω₀), ← phaseOp_comm ω₀⁻¹ (A * B * A⁻¹), ← mul_assoc]
      _ = A * B * A⁻¹ := by rw [phaseOp_mul, mul_inv_cancel, phaseOp_one, one_mul]
      _ = phaseOp (symplecticFormCircle (g₀, χ₀) p) * pauliX p.1 * pauliZ p.2 := by
          simpa [B, mul_assoc] using hAB

/-- Symplectic action of `autGate τ`: $(g, \chi) \mapsto (\tau(g), \chi \circ \tau^{-1})$. -/
public theorem cliffordToSymplectic_autGate {G : Type*} [CommGroup G] [Fintype G]
    (τ : G ≃* G) (g : G) (χ : Char G) :
    (cliffordToSymplectic G ⟨autGate τ, autGate_mem_cliffordGroup τ⟩).1 (g, χ) =
      (τ g, χ.comp τ.symm.toMonoidHom) := by
  apply cliffordToSymplectic_apply_eq _ (ω := 1)
  have h1 : autGate τ * (pauliX g * pauliZ χ) * (autGate τ)⁻¹ =
      (autGate τ * pauliX g * (autGate τ)⁻¹) * (autGate τ * pauliZ χ * (autGate τ)⁻¹) := by group
  rw [h1, autGate_conj_pauliX, autGate_conj_pauliZ, phaseOp_one, one_mul]

/-- Symplectic action of `quadPhaseGate ξ`: $(g, \chi) \mapsto (g, \chi \cdot b_\xi(g, -))$. -/
public theorem cliffordToSymplectic_quadPhaseGate {G : Type*} [CommGroup G] [Fintype G]
    (ξ : QuadraticFormG G) (g : G) (χ : Char G) :
    (cliffordToSymplectic G ⟨quadPhaseGate ξ, quadPhaseGate_mem_cliffordGroup ξ⟩).1 (g, χ) =
      (g, ξ.bichar.toChar g * χ) := by
  apply cliffordToSymplectic_apply_eq _ (ω := ξ.toCircle g)
  have h1 : quadPhaseGate ξ * (pauliX g * pauliZ χ) * (quadPhaseGate ξ)⁻¹ =
      (quadPhaseGate ξ * pauliX g * (quadPhaseGate ξ)⁻¹) *
        (quadPhaseGate ξ * pauliZ χ * (quadPhaseGate ξ)⁻¹) := by group
  rw [h1, quadPhaseGate_conj_pauliX, quadPhaseGate_conj_pauliZ, mul_assoc, pauliZ_mul]

/-- Symplectic action of `fourierGate i`:
$(g, \chi) \mapsto (i(\chi), \overline{\mathrm{ev}(g) \circ i^{-1}})$. -/
public theorem cliffordToSymplectic_fourierGate {G : Type*} [CommGroup G] [Fintype G]
    (i : Char G ≃* G) (g : G) (χ : Char G) :
    (cliffordToSymplectic G ⟨fourierGate i, fourierGate_mem_cliffordGroup i⟩).1 (g, χ) =
      (i χ, (((doubleDualEquiv G).symm g).comp i.symm.toMonoidHom)⁻¹) := by
  let ψ : Char G := (((doubleDualEquiv G).symm g).comp i.symm.toMonoidHom)⁻¹
  apply cliffordToSymplectic_apply_eq _ (ω := charCircle ψ (i χ))
  have h1 : fourierGate i * (pauliX g * pauliZ χ) * (fourierGate i)⁻¹ =
      (fourierGate i * pauliX g * (fourierGate i)⁻¹) *
        (fourierGate i * pauliZ χ * (fourierGate i)⁻¹) := by group
  rw [h1, fourierGate_conj_pauliX, fourierGate_conj_pauliZ]
  exact pauliZ_mul_pauliX ψ (i χ)

/-! ### Section 7 Lemma `short-exact-mini`: Exactness of Dual → Quad → SymBil -/

/-- Inclusion $\widehat{G} \hookrightarrow \mathrm{Quad}(G)$ viewing characters as quadratic forms
with trivial polarization. -/
public def charToQuad (G : Type*) [CommGroup G] : Char G →* QuadraticFormG G where
  toFun χ := ⟨fun g ↦ χ g, fun g₁ g₂ h ↦ by simp [map_mul]⟩
  map_one' := QuadraticFormG.ext rfl
  map_mul' _ _ := QuadraticFormG.ext rfl

@[simp]
public theorem charToQuad_apply {G : Type*} [CommGroup G] (χ : Char G) (g : G) :
    charToQuad G χ g = χ g := by
  rfl

/-- Polarization homomorphism $\mathrm{Quad}(G) \to \mathrm{SymBil}(G)$ sending
$\xi \mapsto b_\xi$. -/
public def quadToSymBichar (G : Type*) [CommGroup G] : QuadraticFormG G →* SymBichar G where
  toFun ξ := ξ.bichar
  map_one' := SymBichar.ext (funext fun _ ↦ funext fun _ ↦ by simp)
  map_mul' ξ₁ ξ₂ := SymBichar.ext (funext fun g ↦ funext fun h ↦ by
    simp only [QuadraticFormG.bichar_apply, QuadraticFormG.mul_apply, SymBichar.mul_apply, mul_inv]
    ac_rfl)

@[simp]
public theorem quadToSymBichar_eq_bichar {G : Type*} [CommGroup G] (ξ : QuadraticFormG G) :
    quadToSymBichar G ξ = ξ.bichar := by
  rfl

/-- Pointwise formula for `quadToSymBichar`. -/
public theorem quadToSymBichar_apply {G : Type*} [CommGroup G]
    (ξ : QuadraticFormG G) (g h : G) :
    quadToSymBichar G ξ g h = ξ (g * h) * (ξ g * ξ h)⁻¹ := by
  simp [quadToSymBichar]

/-- Construction of a quadratic form lifting any symmetric bicharacter on a finite product of
cyclic groups $\prod_{j : \iota} \mathrm{Multiplicative}(\mathrm{ZMod}(n_j))$. -/
private theorem exists_quad_bichar_eq_pi_zmod {ι : Type*} [Finite ι] [LinearOrder ι]
    (n : ι → ℕ) (hn : ∀ j, 1 < n j)
    (b : SymBichar ((j : ι) → Multiplicative (ZMod (n j)))) :
    ∃ ξ : QuadraticFormG ((j : ι) → Multiplicative (ZMod (n j))), ξ.bichar = b := by
  let _ := Fintype.ofFinite ι
  have hne : ∀ j : ι, NeZero (n j) := fun j ↦ ⟨by have := hn j; omega⟩
  let e : (j : ι) → ((k : ι) → Multiplicative (ZMod (n k))) :=
    fun j ↦ Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (n j)))
  let ζ : ι → ℂˣ := fun j ↦
    Units.mk0 (Complex.exp (Complex.log (b (e j) (e j) : ℂ) / 2)) (Complex.exp_ne_zero _)
  have hζ_sq : ∀ j : ι, ζ j ^ 2 = b (e j) (e j) := by
    intro j
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, sq]
    change Complex.exp (Complex.log (b (e j) (e j) : ℂ) / 2) *
      Complex.exp (Complex.log (b (e j) (e j) : ℂ) / 2) = (b (e j) (e j) : ℂ)
    rw [← Complex.exp_add]
    have hhalf : Complex.log (b (e j) (e j) : ℂ) / 2 + Complex.log (b (e j) (e j) : ℂ) / 2 =
        Complex.log (b (e j) (e j) : ℂ) := by ring
    rw [hhalf, Complex.exp_log (Units.ne_zero _)]
  have hζ_pow : ∀ j : ι, ζ j ^ (2 * n j) = 1 := by
    intro j
    rw [pow_mul, hζ_sq j, ← b.map_pow_left]
    have hepow : e j ^ n j = 1 := by
      ext k
      by_cases hk : k = j
      · subst hk
        have : NeZero (n k) := hne k
        simp [e, ← ofAdd_nsmul]
      · simp [e, Pi.mulSingle_eq_of_ne hk]
    rw [hepow, b.map_one_left]
  let diagPart : (j : ι) → ZMod (n j) → ℂˣ :=
    fun j x ↦ ζ j ^ (x.val * (x.val + n j))
  have hdiag_bichar : ∀ (j : ι) (x y : ZMod (n j)),
      diagPart j (x + y) * (diagPart j x * diagPart j y)⁻¹ =
        b (e j) (e j) ^ (x.val * y.val) := by
    intro j x y
    have : NeZero (n j) := hne j
    have hxlt : x.val < n j := ZMod.val_lt x
    have hylt : y.val < n j := ZMod.val_lt y
    have hval_add : (x + y).val = (x.val + y.val) % n j := ZMod.val_add x y
    have hpow_eq : ζ j ^ ((x + y).val * ((x + y).val + n j)) =
        ζ j ^ ((x.val + y.val) * (x.val + y.val + n j)) := by
      by_cases hlt : x.val + y.val < n j
      · rw [hval_add, Nat.mod_eq_of_lt hlt]
      · set d := x.val + y.val - n j
        have hsum : x.val + y.val = d + n j := by omega
        have hmod : (x.val + y.val) % n j = d := by
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hval_add, hmod]
        have hexp : (d + n j) * (d + n j + n j) = d * (d + n j) + (2 * n j) * (d + n j) := by
          ring
        rw [hsum, hexp, pow_add, pow_mul (ζ j) (2 * n j), hζ_pow j, one_pow, mul_one]
    simp only [diagPart]
    rw [hpow_eq]
    have hring : (x.val + y.val) * (x.val + y.val + n j) =
        x.val * (x.val + n j) + y.val * (y.val + n j) + 2 * (x.val * y.val) := by ring
    rw [hring, pow_add, pow_add, pow_mul (ζ j) 2, hζ_sq j]
    simp only [mul_inv]
    have hcancel : (ζ j ^ (x.val * (x.val + n j)))⁻¹ * (ζ j ^ (y.val * (y.val + n j)))⁻¹ *
        ζ j ^ (x.val * (x.val + n j)) * ζ j ^ (y.val * (y.val + n j)) = 1 := by
      rw [mul_right_comm _ _ (ζ j ^ (x.val * (x.val + n j))), inv_mul_cancel, one_mul,
        inv_mul_cancel]
    calc (ζ j ^ (x.val * (x.val + n j)) * ζ j ^ (y.val * (y.val + n j)) *
            b (e j) (e j) ^ (x.val * y.val)) *
          ((ζ j ^ (x.val * (x.val + n j)))⁻¹ * (ζ j ^ (y.val * (y.val + n j)))⁻¹)
        = b (e j) (e j) ^ (x.val * y.val) *
            ((ζ j ^ (x.val * (x.val + n j)))⁻¹ * (ζ j ^ (y.val * (y.val + n j)))⁻¹ *
              ζ j ^ (x.val * (x.val + n j)) * ζ j ^ (y.val * (y.val + n j))) := by ac_rfl
      _ = b (e j) (e j) ^ (x.val * y.val) := by rw [hcancel, mul_one]
  have hsingle_pow : ∀ (j : ι) (x : Multiplicative (ZMod (n j))),
      Pi.mulSingle j x = e j ^ (Multiplicative.toAdd x).val := by
    intro j x
    ext k
    by_cases hk : k = j
    · subst hk
      have : NeZero (n k) := hne k
      simp [e, ← ofAdd_nsmul]
    · simp [e, Pi.mulSingle_eq_of_ne hk]
  have hdecomp : ∀ g : (j : ι) → Multiplicative (ZMod (n j)),
      g = ∏ j : ι, Pi.mulSingle j (g j) := by
    intro g
    ext k
    rw [Finset.prod_apply, Finset.prod_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.mulSingle_eq_of_ne (Ne.symm hjk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let f : ((j : ι) → Multiplicative (ZMod (n j))) → ℂˣ := fun g ↦
    (∏ j : ι, diagPart j (Multiplicative.toAdd (g j))) *
      (∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
        b (Pi.mulSingle j (g j)) (Pi.mulSingle k (g k)))
  have hf_bichar : ∀ g h : (j : ι) → Multiplicative (ZMod (n j)),
      f (g * h) * (f g * f h)⁻¹ = b g h := by
    intro g h
    have hdiag_prod :
        (∏ j : ι, diagPart j (Multiplicative.toAdd ((g * h) j))) *
          ((∏ j : ι, diagPart j (Multiplicative.toAdd (g j))) *
            (∏ j : ι, diagPart j (Multiplicative.toAdd (h j))))⁻¹ =
        ∏ j : ι, b (Pi.mulSingle j (g j)) (Pi.mulSingle j (h j)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change diagPart j (Multiplicative.toAdd (g j) + Multiplicative.toAdd (h j)) *
        (diagPart j (Multiplicative.toAdd (g j)) *
          diagPart j (Multiplicative.toAdd (h j)))⁻¹ = _
      rw [hdiag_bichar, hsingle_pow j (g j), hsingle_pow j (h j),
        b.map_pow_left, b.map_pow_right, ← pow_mul, mul_comm]
    have hoff_prod :
        (∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
          b (Pi.mulSingle j ((g * h) j)) (Pi.mulSingle k ((g * h) k))) *
        ((∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
            b (Pi.mulSingle j (g j)) (Pi.mulSingle k (g k))) *
          (∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
            b (Pi.mulSingle j (h j)) (Pi.mulSingle k (h k))))⁻¹ =
        ∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
          (b (Pi.mulSingle j (g j)) (Pi.mulSingle k (h k)) *
            b (Pi.mulSingle j (h j)) (Pi.mulSingle k (g k))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hgmul : Pi.mulSingle (M := fun m ↦ Multiplicative (ZMod (n m))) j ((g * h) j) =
          Pi.mulSingle j (g j) * Pi.mulSingle j (h j) := by
        simp [Pi.mulSingle_mul]
      have hhmul : Pi.mulSingle (M := fun m ↦ Multiplicative (ZMod (n m))) k ((g * h) k) =
          Pi.mulSingle k (g k) * Pi.mulSingle k (h k) := by
        simp [Pi.mulSingle_mul]
      rw [hgmul, hhmul, b.map_mul_left, b.map_mul_right, b.map_mul_right]
      simp only [mul_inv]
      set a1 := b (Pi.mulSingle j (g j)) (Pi.mulSingle k (g k))
      set a2 := b (Pi.mulSingle j (g j)) (Pi.mulSingle k (h k))
      set a3 := b (Pi.mulSingle j (h j)) (Pi.mulSingle k (g k))
      set a4 := b (Pi.mulSingle j (h j)) (Pi.mulSingle k (h k))
      calc a1 * a2 * (a3 * a4) * (a1⁻¹ * a4⁻¹)
          = (a2 * a3) * ((a1 * a1⁻¹) * (a4 * a4⁻¹)) := by ac_rfl
        _ = a2 * a3 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
    have hsplit_f : f (g * h) * (f g * f h)⁻¹ =
        ((∏ j : ι, diagPart j (Multiplicative.toAdd ((g * h) j))) *
          ((∏ j : ι, diagPart j (Multiplicative.toAdd (g j))) *
            (∏ j : ι, diagPart j (Multiplicative.toAdd (h j))))⁻¹) *
        ((∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
            b (Pi.mulSingle j ((g * h) j)) (Pi.mulSingle k ((g * h) k))) *
          ((∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
              b (Pi.mulSingle j (g j)) (Pi.mulSingle k (g k))) *
            (∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k),
              b (Pi.mulSingle j (h j)) (Pi.mulSingle k (h k))))⁻¹) := by
      simp only [f, mul_inv]
      ac_rfl
    rw [hsplit_f, hdiag_prod, hoff_prod]
    have hb_expand : b g h =
        ∏ j : ι, ∏ k : ι, b (Pi.mulSingle j (g j)) (Pi.mulSingle k (h k)) := by
      conv_lhs => rw [hdecomp g, hdecomp h]
      have hleft : ∀ (s : Finset ι)
          (u : ι → (j : ι) → Multiplicative (ZMod (n j)))
          (v : (j : ι) → Multiplicative (ZMod (n j))),
          b (∏ j ∈ s, u j) v = ∏ j ∈ s, b (u j) v := by
        intro s u v
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, b.map_mul_left, ih]
      have hright : ∀ (s : Finset ι)
          (u : (j : ι) → Multiplicative (ZMod (n j)))
          (v : ι → (j : ι) → Multiplicative (ZMod (n j))),
          b u (∏ k ∈ s, v k) = ∏ k ∈ s, b u (v k) := by
        intro s u v
        rw [b.symm, hleft]
        refine Finset.prod_congr rfl fun k _ ↦ b.symm _ _
      rw [hleft]
      refine Finset.prod_congr rfl fun j _ ↦ hright _ _ _
    rw [hb_expand]
    let c : ι → ι → ℂˣ := fun j k ↦ b (Pi.mulSingle j (g j)) (Pi.mulSingle k (h k))
    have hc_sym : ∀ j k : ι, b (Pi.mulSingle j (h j)) (Pi.mulSingle k (g k)) = c k j :=
      fun j k ↦ b.symm _ _
    simp_rw [hc_sym]
    change (∏ j : ι, c j j) *
        (∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k), (c j k * c k j)) =
      ∏ j : ι, ∏ k : ι, c j k
    have hsplit_jk : ∀ j : ι,
        ∏ k : ι, c j k =
          c j j * (∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k), c j k) *
            (∏ k ∈ Finset.univ.filter (fun k : ι ↦ k < j), c j k) := by
      intro j
      have hunion : (Finset.univ : Finset ι) =
          insert j (Finset.univ.filter (fun k : ι ↦ j < k) ∪
            Finset.univ.filter (fun k : ι ↦ k < j)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j k with hlt | heq | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr hgt)
      have hdisj : Disjoint (Finset.univ.filter (fun k : ι ↦ j < k))
          (Finset.univ.filter (fun k : ι ↦ k < j)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      have hnotmem : j ∉ Finset.univ.filter (fun k : ι ↦ j < k) ∪
          Finset.univ.filter (fun k : ι ↦ k < j) := by
        simp
      conv_lhs => rw [hunion]
      rw [Finset.prod_insert hnotmem, Finset.prod_union hdisj, mul_assoc]
    simp_rw [hsplit_jk, Finset.prod_mul_distrib]
    have hswap :
        ∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ j < k), c k j =
        ∏ j : ι, ∏ k ∈ Finset.univ.filter (fun k : ι ↦ k < j), c j k := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        rw [h.1, h.2]
      · intro q hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
        exact hq
      · intro p _; rfl
    rw [hswap]
    ac_rfl
  refine ⟨⟨f, fun g₁ g₂ h ↦ ?_⟩, ?_⟩
  · rw [hf_bichar (g₁ * g₂) h, hf_bichar g₁ h, hf_bichar g₂ h, b.map_mul_left]
  · apply SymBichar.ext
    funext g h
    exact (QuadraticFormG.bichar_apply _ g h).trans (hf_bichar g h)

/-- Lemma `short-exact-mini` (`main.tex:558-566`): for any finite abelian group $G$,
$0 \to \widehat{G} \to \mathrm{Quad}(G) \to \mathrm{SymBil}(G) \to 0$ is a short exact sequence. -/
public theorem short_exact_char_quad_symBichar (G : Type*) [CommGroup G] [Finite G] :
    Function.Injective (charToQuad G) ∧
      (quadToSymBichar G).ker = (charToQuad G).range ∧
      Function.Surjective (quadToSymBichar G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro χ₁ χ₂ h
    ext g
    have h1 := congrArg (fun ξ : QuadraticFormG G ↦ (ξ g : ℂ)) h
    simpa using h1
  · ext ξ
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hker
      have hmul : ∀ g h : G, ξ (g * h) = ξ g * ξ h := by
        intro g h
        have hb := congrArg (fun b : SymBichar G ↦ b g h) hker
        simp only [quadToSymBichar_apply, SymBichar.one_apply] at hb
        exact mul_inv_eq_one.mp hb
      let χ : Char G :=
        { toFun := fun g ↦ ξ g
          map_one' := ξ.map_one
          map_mul' := hmul }
      exact ⟨χ, QuadraticFormG.ext rfl⟩
    · rintro ⟨χ, rfl⟩
      ext g h
      simp [map_mul]
  · intro b
    obtain ⟨ι, hfin, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
    let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    let b' : SymBichar ((i : ι) → Multiplicative (ZMod (n i))) :=
      { toFun := fun x y ↦ b (e.symm x) (e.symm y)
        map_mul_left' := fun x₁ x₂ y ↦ by simp [map_mul]
        symm' := fun x y ↦ b.symm _ _ }
    obtain ⟨ξ', hξ'⟩ := exists_quad_bichar_eq_pi_zmod n hn b'
    let ξ : QuadraticFormG G :=
      { toFun := fun g ↦ ξ' (e g)
        bichar_mul_left' := fun g₁ g₂ h ↦ by
          have h1 := ξ'.bichar.map_mul_left (e g₁) (e g₂) (e h)
          simpa only [QuadraticFormG.bichar_apply, map_mul] using h1 }
    refine ⟨ξ, ?_⟩
    apply SymBichar.ext
    funext g h
    have hb := congrArg (fun B : SymBichar _ ↦ B (e g) (e h)) hξ'
    have hlhs : quadToSymBichar G ξ g h = ξ'.bichar (e g) (e h) := by
      rw [quadToSymBichar_apply, QuadraticFormG.bichar_apply]
      change ξ' (e (g * h)) * (ξ' (e g) * ξ' (e h))⁻¹ = _
      rw [map_mul]
    rw [hlhs, hb]
    simp [b']

end Papers.arxiv_2402_13994
