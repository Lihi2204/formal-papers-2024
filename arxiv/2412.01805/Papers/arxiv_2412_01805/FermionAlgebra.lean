module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.Sl2StarRep
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Fermionic Fock Space, Spin $\mathfrak{su}(2)$ Generators, and $U(d)$ Generators

Spin-`1/2` fermionic Hilbert space, CAR, total-spin `SU(2)` representation, Casimir sector
decomposition (`Eqs. (1)–(4)`), and orbital `U(d)` generators (`Eqs. (10)–(11)`) from
`w-spin-v5quantum.tex` (`arXiv:2412.01805v2`, §2.1), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace Papers.arxiv_2412_01805

open Finset

section HilbertSpaces

/-- Orbital one-particle Hilbert space `ℂ^d`. -/
abbrev OrbitalSpace (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Spin-`1/2` Hilbert space `ℂ^2` (`0 ↦ α`, `1 ↦ β`). -/
abbrev SpinSpace : Type := EuclideanSpace ℂ (Fin 2)

/-- Lexicographically ordered spin-orbital `(i, σ)` (`i : Fin d`, `σ : Fin 2`). -/
abbrev SpinOrbital (d : ℕ) : Type := Lex (Fin d × Fin 2)

/-- One-particle spin-orbital Hilbert space `ℂ^{2d}`. -/
abbrev OneParticleSpace (d : ℕ) : Type := EuclideanSpace ℂ (SpinOrbital d)

/-- Full fermionic Fock space over `d` spatial orbitals. -/
abbrev FermionFockSpace (d : ℕ) : Type := EuclideanSpace ℂ (Finset (SpinOrbital d))

/-- `N`-fermion Hilbert space spanned by Slater determinants of `N` spin-orbitals. -/
abbrev FermionHilbertSpace (N d : ℕ) : Type :=
  EuclideanSpace ℂ { s : Finset (SpinOrbital d) // s.card = N }

/-- Canonical unitary identification `OneParticleSpace d ≃ₗᵢ[ℂ] OrbitalSpace d ⊗[ℂ] SpinSpace`. -/
noncomputable def oneParticleEquivTensor (d : ℕ) :
    OneParticleSpace d ≃ₗᵢ[ℂ] OrbitalSpace d ⊗[ℂ] SpinSpace :=
  (EuclideanSpace.basisFun (SpinOrbital d) ℂ).equiv
    ((EuclideanSpace.basisFun (Fin d) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ)) ofLex

/-- Action of `oneParticleEquivTensor` on basis vectors. -/
theorem oneParticleEquivTensor_basisFun (d : ℕ) (i : Fin d) (σ : Fin 2) :
    oneParticleEquivTensor d (EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (i, σ))) =
      EuclideanSpace.basisFun (Fin d) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ σ := by
  rw [oneParticleEquivTensor, OrthonormalBasis.equiv_apply_basis, ofLex_toLex,
    OrthonormalBasis.tensorProduct_apply]

/-- Canonical linear isomorphism `FermionHilbertSpace N d ≃ₗ[ℂ] ⋀[ℂ]^N (OneParticleSpace d)`. -/
noncomputable def fermionHilbertEquivExteriorPower (N d : ℕ) :
    FermionHilbertSpace N d ≃ₗ[ℂ] ⋀[ℂ]^N (OneParticleSpace d) :=
  (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis.equiv
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.exteriorPower N)
    ⟨fun s ↦ ⟨s.1, Set.powersetCard.mem_iff.mpr s.2⟩,
     fun s ↦ ⟨s.1, Set.powersetCard.mem_iff.mp s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Action of `fermionHilbertEquivExteriorPower` on standard Slater basis vectors. -/
theorem fermionHilbertEquivExteriorPower_basisFun (N d : ℕ)
    (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    fermionHilbertEquivExteriorPower N d
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ s) =
      (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.exteriorPower N
        ⟨s.1, Set.powersetCard.mem_iff.mpr s.2⟩ := by
  rw [fermionHilbertEquivExteriorPower, ← OrthonormalBasis.coe_toBasis]
  exact Module.Basis.equiv_apply _ _ _ _

/-- Dimension of the `N`-fermion Hilbert space over `d` spatial orbitals is `(2 * d).choose N`. -/
theorem finrank_fermionHilbertSpace (N d : ℕ) :
    Module.finrank ℂ (FermionHilbertSpace N d) = (2 * d).choose N := by
  rw [(fermionHilbertEquivExteriorPower N d).finrank_eq, exteriorPower.finrank_eq,
    finrank_euclideanSpace, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm d 2]

end HilbertSpaces

section FockOperators

private noncomputable def fockEquivFun (d : ℕ) :
    FermionFockSpace d ≃ₗ[ℂ] (Finset (SpinOrbital d) → ℂ) :=
  WithLp.linearEquiv 2 ℂ (Finset (SpinOrbital d) → ℂ)

/-- Fermionic creation operator `f_{iσ}^†` on `FermionFockSpace d`. -/
noncomputable def fockCreation {d : ℕ} (i : Fin d) (σ : Fin 2) :
    FermionFockSpace d →ₗ[ℂ] FermionFockSpace d :=
  (fockEquivFun d).symm.conj
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.exteriorCreation (toLex (i, σ)))

/-- Fermionic annihilation operator `f_{iσ}` on `FermionFockSpace d`. -/
noncomputable def fockAnnihilation {d : ℕ} (i : Fin d) (σ : Fin 2) :
    FermionFockSpace d →ₗ[ℂ] FermionFockSpace d :=
  (fockEquivFun d).symm.conj
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.exteriorContraction (toLex (i, σ)))

private theorem finset_filter_lt_erase {d : ℕ} (s : Finset (SpinOrbital d)) (p : SpinOrbital d) :
    (s.erase p).filter (fun k ↦ k < p) = s.filter (fun k ↦ k < p) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hks⟩, hk⟩ ↦ ⟨hks, hk⟩, fun ⟨hks, hk⟩ ↦ ⟨⟨ne_of_lt hk, hks⟩, hk⟩⟩

private theorem basisFun_apply_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    EuclideanSpace.basisFun ι ℂ a b = if a = b then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.basisFun_apply]; simp [EuclideanSpace.single, eq_comm]

/-- Coordinatewise action of `fockCreation`. -/
@[simp] theorem fockCreation_apply {d : ℕ} (i : Fin d) (σ : Fin 2)
    (ψ : FermionFockSpace d) (s : Finset (SpinOrbital d)) :
    fockCreation i σ ψ s = if toLex (i, σ) ∈ s then
      (-1 : ℂ) ^ (s.filter (fun k ↦ k < toLex (i, σ))).card * ψ (s.erase (toLex (i, σ)))
    else 0 := by
  change (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.exteriorCreation
      (toLex (i, σ)) ψ.ofLp s = _
  rw [Module.Basis.exteriorCreation_apply]
  by_cases hs : toLex (i, σ) ∈ s
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hs hnot),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hs hnot),
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    simp [Units.smul_def, zsmul_eq_mul]
  · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hs),
      ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hs)]

/-- Coordinatewise action of `fockAnnihilation`. -/
@[simp] theorem fockAnnihilation_apply {d : ℕ} (i : Fin d) (σ : Fin 2)
    (ψ : FermionFockSpace d) (s : Finset (SpinOrbital d)) :
    fockAnnihilation i σ ψ s = if toLex (i, σ) ∈ s then 0
      else (-1 : ℂ) ^ (s.filter (fun k ↦ k < toLex (i, σ))).card *
        ψ (insert (toLex (i, σ)) s) := by
  change (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.exteriorContraction
      (toLex (i, σ)) ψ.ofLp s = _
  rw [Module.Basis.exteriorContraction_apply]
  by_cases hs : toLex (i, σ) ∈ s
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hs hnot),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hs hnot)]
  · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hs),
      ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hs),
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    simp [Finset.filter_insert, Units.smul_def, zsmul_eq_mul]

/-- Canonical anticommutation relation `{f_{iσ}^†, f_{jτ}} = δ_{ij} δ_{στ} I`. -/
theorem fockCreation_comp_fockAnnihilation_add {d : ℕ} (i j : Fin d) (σ τ : Fin 2) :
    fockCreation i σ ∘ₗ fockAnnihilation j τ + fockAnnihilation j τ ∘ₗ fockCreation i σ =
      if (i, σ) = (j, τ) then LinearMap.id else 0 := by
  have hc := congrArg (fockEquivFun d).symm.conj
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
      |>.exteriorCreation_mul_exteriorContraction_add_swap (toLex (i, σ)) (toLex (j, τ)))
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, map_add, LinearEquiv.conj_comp,
    LinearEquiv.conj_comp] at hc
  change fockCreation i σ ∘ₗ fockAnnihilation j τ +
    fockAnnihilation j τ ∘ₗ fockCreation i σ = _ at hc
  rw [hc]; by_cases hpair : (i, σ) = (j, τ)
  · simp only [hpair, ↓reduceIte]; ext; rfl
  · simp [hpair]

/-- Canonical anticommutation relation `{f_{iσ}^†, f_{jτ}^†} = 0`. -/
theorem fockCreation_comp_fockCreation_add {d : ℕ} (i j : Fin d) (σ τ : Fin 2) :
    fockCreation i σ ∘ₗ fockCreation j τ + fockCreation j τ ∘ₗ fockCreation i σ = 0 := by
  have hc := congrArg (fockEquivFun d).symm.conj
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
      |>.exteriorCreation_mul_exteriorCreation_add_swap (toLex (i, σ)) (toLex (j, τ)))
  rwa [Module.End.mul_eq_comp, Module.End.mul_eq_comp, map_add, LinearEquiv.conj_comp,
    LinearEquiv.conj_comp, map_zero] at hc

/-- Canonical anticommutation relation `{f_{iσ}, f_{jτ}} = 0`. -/
theorem fockAnnihilation_comp_fockAnnihilation_add {d : ℕ} (i j : Fin d) (σ τ : Fin 2) :
    fockAnnihilation i σ ∘ₗ fockAnnihilation j τ + fockAnnihilation j τ ∘ₗ fockAnnihilation i σ =
      0 := by
  have hc := congrArg (fockEquivFun d).symm.conj
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
      |>.exteriorContraction_mul_exteriorContraction_add_swap (toLex (i, σ)) (toLex (j, τ)))
  rwa [Module.End.mul_eq_comp, Module.End.mul_eq_comp, map_add, LinearEquiv.conj_comp,
    LinearEquiv.conj_comp, map_zero] at hc

/-- Exact Hilbert adjointness `⟪f_{iσ}^† ψ, φ⟫ = ⟪ψ, f_{iσ} φ⟫`. -/
theorem inner_fockCreation_eq {d : ℕ} (i : Fin d) (σ : Fin 2) (ψ φ : FermionFockSpace d) :
    ⟪fockCreation i σ ψ, φ⟫_ℂ = ⟪ψ, fockAnnihilation i σ φ⟫_ℂ := by
  let b := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  have hstar : ∀ s, star (fockCreation i σ ψ s) =
      b.exteriorCreation (toLex (i, σ)) (fun t ↦ star (ψ t)) s := fun s ↦ by
    rw [fockCreation_apply, Module.Basis.exteriorCreation_apply,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    split_ifs <;> simp [Units.smul_def, zsmul_eq_mul]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  calc ∑ s, φ s * conj (fockCreation i σ ψ s)
      = ∑ s, b.exteriorCreation (toLex (i, σ)) (fun t ↦ star (ψ t)) s * φ s :=
        Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm, ← hstar s]; rfl
    _ = ∑ s, star (ψ s) * b.exteriorContraction (toLex (i, σ)) φ.ofLp s :=
        b.sum_exteriorCreation_apply_mul (toLex (i, σ)) (fun t ↦ star (ψ t)) φ.ofLp
    _ = ∑ s, fockAnnihilation i σ φ s * conj (ψ s) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]; rfl

/-- Exact Hilbert adjointness `⟪f_{iσ} ψ, φ⟫ = ⟪ψ, f_{iσ}^† φ⟫`. -/
theorem inner_fockAnnihilation_eq {d : ℕ} (i : Fin d) (σ : Fin 2) (ψ φ : FermionFockSpace d) :
    ⟪fockAnnihilation i σ ψ, φ⟫_ℂ = ⟪ψ, fockCreation i σ φ⟫_ℂ := by
  rw [← inner_conj_symm (fockAnnihilation i σ ψ) φ, ← inner_fockCreation_eq, inner_conj_symm]

/-- Isometric embedding of the `N`-fermion Hilbert space into the full Fock space. -/
noncomputable def fockEmbed (N d : ℕ) : FermionHilbertSpace N d →ₗ[ℂ] FermionFockSpace d where
  toFun ψ := WithLp.toLp 2 fun s ↦ if h : s.card = N then ψ ⟨s, h⟩ else 0
  map_add' _ _ := by ext s; by_cases h : s.card = N <;> simp [h]
  map_smul' _ _ := by ext s; by_cases h : s.card = N <;> simp [h]

/-- Definitional unfolding of `fockEmbed`. -/
theorem fockEmbed_def (N d : ℕ) : (fockEmbed N d : FermionHilbertSpace N d → FermionFockSpace d) =
    fun ψ ↦ WithLp.toLp 2 fun s ↦ if h : s.card = N then ψ ⟨s, h⟩ else 0 := by rfl

/-- Coordinatewise action of `fockEmbed`. -/
@[simp] theorem fockEmbed_apply (N d : ℕ) (ψ : FermionHilbertSpace N d)
    (s : Finset (SpinOrbital d)) :
    fockEmbed N d ψ s = if h : s.card = N then ψ ⟨s, h⟩ else 0 := by rfl

/-- Orthogonal projection from the full Fock space onto the `N`-fermion sector. -/
noncomputable def fockProject (N d : ℕ) : FermionFockSpace d →ₗ[ℂ] FermionHilbertSpace N d where
  toFun Φ := WithLp.toLp 2 fun s ↦ Φ s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `fockProject`. -/
theorem fockProject_def (N d : ℕ) :
    (fockProject N d : FermionFockSpace d → FermionHilbertSpace N d) =
      fun Φ ↦ WithLp.toLp 2 fun s ↦ Φ s.1 := by rfl

/-- Coordinatewise action of `fockProject`. -/
@[simp] theorem fockProject_apply (N d : ℕ) (Φ : FermionFockSpace d)
    (s : { s : Finset (SpinOrbital d) // s.card = N }) : fockProject N d Φ s = Φ s.1 := by rfl

/-- `fockProject` is a left inverse to `fockEmbed`. -/
theorem fockProject_comp_fockEmbed (N d : ℕ) :
    fockProject N d ∘ₗ fockEmbed N d = LinearMap.id := by ext ψ s; simp [s.2]

/-- `fockEmbed` is adjoint to `fockProject`. -/
theorem inner_fockEmbed_eq (N d : ℕ) (ψ : FermionHilbertSpace N d) (Φ : FermionFockSpace d) :
    ⟪fockEmbed N d ψ, Φ⟫_ℂ = ⟪ψ, fockProject N d Φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, fockEmbed_apply, fockProject_apply]
  rw [← Finset.sum_filter_of_ne (p := fun s : Finset (SpinOrbital d) ↦ s.card = N)
    fun s _ hne ↦ by_contra fun hc ↦ hne (by
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hc, map_zero, mul_zero])]
  symm; refine Finset.sum_nbij (fun s ↦ s.1)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
    fun s _ ↦ by simp [s.2]

/-- `fockEmbed` is an isometry. -/
theorem inner_fockEmbed_fockEmbed (N d : ℕ) (ψ φ : FermionHilbertSpace N d) :
    ⟪fockEmbed N d ψ, fockEmbed N d φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [inner_fockEmbed_eq]
  simp only [← LinearMap.comp_apply, fockProject_comp_fockEmbed, LinearMap.id_apply]

/-- Number-conserving bilinear one-body operator `f_p^† f_q` on `FermionHilbertSpace N d`. -/
noncomputable def oneBodyFermionOp (N d : ℕ) (p q : SpinOrbital d) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  fockProject N d ∘ₗ fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ
    fockAnnihilation (ofLex q).1 (ofLex q).2 ∘ₗ fockEmbed N d

/-- Definitional unfolding of `oneBodyFermionOp`. -/
theorem oneBodyFermionOp_def (N d : ℕ) (p q : SpinOrbital d) :
    oneBodyFermionOp N d p q = fockProject N d ∘ₗ fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ
      fockAnnihilation (ofLex q).1 (ofLex q).2 ∘ₗ fockEmbed N d := by rfl

private theorem fockEmbed_oneBodyFermionOp (N d : ℕ) (p q : SpinOrbital d) :
    fockEmbed N d ∘ₗ oneBodyFermionOp N d p q = fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ
      fockAnnihilation (ofLex q).1 (ofLex q).2 ∘ₗ fockEmbed N d := by
  ext ψ s; simp only [LinearMap.comp_apply, fockEmbed_apply]
  by_cases hs : s.card = N
  · simp [hs, oneBodyFermionOp_def]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hs, fockCreation_apply, toLex_ofLex]
    split_ifs with hp
    · rw [fockAnnihilation_apply, toLex_ofLex]; split_ifs with hq
      exacts [by simp, by simp [show (insert q (s.erase p)).card ≠ N by
        rw [Finset.card_insert_of_notMem hq, Finset.card_erase_add_one hp]; exact hs]]
    · rfl

/-- Coordinatewise action of `oneBodyFermionOp N d p q`. -/
@[simp] theorem oneBodyFermionOp_apply (N d : ℕ) (p q : SpinOrbital d)
    (ψ : FermionHilbertSpace N d) (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    oneBodyFermionOp N d p q ψ s =
      if hp : p ∈ s.1 then if hq : q ∈ s.1.erase p then 0
        else (-1 : ℂ) ^ (s.1.filter (fun k ↦ k < p)).card *
          (-1 : ℂ) ^ ((s.1.erase p).filter (fun k ↦ k < q)).card *
          ψ ⟨insert q (s.1.erase p), by
            rw [Finset.card_insert_of_notMem hq, Finset.card_erase_add_one hp, s.2]⟩
      else 0 := by
  rw [oneBodyFermionOp_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    fockProject_apply, fockCreation_apply, toLex_ofLex]
  by_cases hp : p ∈ s.1
  · simp only [hp, ↓reduceIte, ↓reduceDIte, fockAnnihilation_apply]
    by_cases hq : q ∈ s.1.erase p
    · simp [hq]
    · simp [hq, mul_assoc, show (insert q (s.1.erase p)).card = N by
        rw [Finset.card_insert_of_notMem hq, Finset.card_erase_add_one hp, s.2]]
  · simp [hp]

/-- Diagonal one-body number operator `f_p^† f_p` on `FermionHilbertSpace N d`. -/
theorem oneBodyFermionOp_self_apply (N d : ℕ) (p : SpinOrbital d)
    (ψ : FermionHilbertSpace N d) (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    oneBodyFermionOp N d p p ψ s = if p ∈ s.1 then ψ s else 0 := by
  rw [oneBodyFermionOp_apply]; by_cases hp : p ∈ s.1
  · have hnot : p ∉ s.1.erase p := Finset.notMem_erase p s.1
    have hsub : (⟨insert p (s.1.erase p), by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hp, s.2]⟩ :
        { s : Finset (SpinOrbital d) // s.card = N }) = s := Subtype.ext (Finset.insert_erase hp)
    simp only [hp, ↓reduceDIte, hnot, ↓reduceIte, finset_filter_lt_erase, hsub]
    rw [← sq, pow_right_comm, neg_one_sq, one_pow, one_mul]
  · simp [hp]

private theorem oneBody_mem_iff {d : ℕ} (p q : SpinOrbital d) (s t : Finset (SpinOrbital d)) :
    (p ∈ s ∧ q ∉ s.erase p ∧ insert q (s.erase p) = t) ↔
      (q ∈ t ∧ p ∉ t.erase q ∧ insert p (t.erase q) = s) :=
  ⟨fun ⟨hps, hqs, heq⟩ ↦ ⟨heq ▸ Finset.mem_insert_self _ _,
      by rw [← heq, Finset.erase_insert hqs]; exact Finset.notMem_erase p s,
      by rw [← heq, Finset.erase_insert hqs, Finset.insert_erase hps]⟩,
   fun ⟨hqt, hpt, heq⟩ ↦ ⟨heq ▸ Finset.mem_insert_self _ _,
      by rw [← heq, Finset.erase_insert hpt]; exact Finset.notMem_erase q t,
      by rw [← heq, Finset.erase_insert hpt, Finset.insert_erase hqt]⟩⟩

/-- Action of `oneBodyFermionOp N d p q` on a standard Slater basis state. -/
theorem oneBodyFermionOp_basisFun (N d : ℕ) (p q : SpinOrbital d)
    (t : { s : Finset (SpinOrbital d) // s.card = N }) :
    oneBodyFermionOp N d p q (EuclideanSpace.basisFun _ ℂ t) =
      if hq : q ∈ t.1 then if hp : p ∈ t.1.erase q then 0
        else ((-1 : ℂ) ^ ((t.1.erase q).filter (fun k ↦ k < p)).card *
            (-1 : ℂ) ^ ((t.1.erase q).filter (fun k ↦ k < q)).card) •
          EuclideanSpace.basisFun _ ℂ ⟨insert p (t.1.erase q), by
            rw [Finset.card_insert_of_notMem hp, Finset.card_erase_add_one hq, t.2]⟩
      else 0 := by
  ext s
  by_cases h : p ∈ s.1 ∧ q ∉ s.1.erase p ∧ insert q (s.1.erase p) = t.1
  · obtain ⟨hps, hqs, heq⟩ := h
    obtain ⟨hqt, hpt, heq'⟩ := (oneBody_mem_iff p q s.1 t.1).mp ⟨hps, hqs, heq⟩
    have hteq : (if t = ⟨insert q (s.1.erase p), by
        rw [Finset.card_insert_of_notMem hqs, Finset.card_erase_add_one hps, s.2]⟩
        then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hne ↦ absurd (Subtype.ext heq.symm) hne
    have hs' : ⟨insert p (t.1.erase q), by
        rw [Finset.card_insert_of_notMem hpt, Finset.card_erase_add_one hqt, t.2]⟩ = s :=
      Subtype.ext heq'
    rw [oneBodyFermionOp_apply]
    simp only [hps, ↓reduceDIte, hqs, hqt, hpt, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
      basisFun_apply_ite, hteq, hs', mul_one]
    rw [← finset_filter_lt_erase s.1 p, ← heq, Finset.erase_insert hqs]
  · have h' := mt (oneBody_mem_iff p q s.1 t.1).mpr h
    have hL : oneBodyFermionOp N d p q (EuclideanSpace.basisFun _ ℂ t) s = 0 := by
      rw [oneBodyFermionOp_apply]; split_ifs with hp hq
      exacts [rfl, by rw [basisFun_apply_ite, ite_eq_right_iff.mpr fun e ↦
        absurd ⟨hp, hq, (congrArg Subtype.val e).symm⟩ h, mul_zero], rfl]
    rw [hL]; symm; split_ifs with hqt hpt
    exacts [rfl, by simp only [PiLp.smul_apply, smul_eq_mul, basisFun_apply_ite]
                    rw [ite_eq_right_iff.mpr fun e ↦
                      absurd ⟨hqt, hpt, congrArg Subtype.val e⟩ h', mul_zero], rfl]

/-- Exact Hilbert adjoint of `oneBodyFermionOp N d p q` is `oneBodyFermionOp N d q p`. -/
theorem inner_oneBodyFermionOp_eq (N d : ℕ) (p q : SpinOrbital d)
    (ψ φ : FermionHilbertSpace N d) :
    ⟪oneBodyFermionOp N d p q ψ, φ⟫_ℂ = ⟪ψ, oneBodyFermionOp N d q p φ⟫_ℂ := by
  have h1 := LinearMap.congr_fun (fockEmbed_oneBodyFermionOp N d p q) ψ
  have h2 := LinearMap.congr_fun (fockEmbed_oneBodyFermionOp N d q p) φ
  simp only [LinearMap.comp_apply] at h1 h2
  rw [← inner_fockEmbed_fockEmbed N d (oneBodyFermionOp N d p q ψ) φ, h1,
    inner_fockCreation_eq, inner_fockAnnihilation_eq, ← h2, inner_fockEmbed_fockEmbed]

private theorem fockCreateAnnihil_comp_sub_comm (d : ℕ) (p q r s : SpinOrbital d) :
    (fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ fockAnnihilation (ofLex q).1 (ofLex q).2) ∘ₗ
        (fockCreation (ofLex r).1 (ofLex r).2 ∘ₗ fockAnnihilation (ofLex s).1 (ofLex s).2) -
      (fockCreation (ofLex r).1 (ofLex r).2 ∘ₗ fockAnnihilation (ofLex s).1 (ofLex s).2) ∘ₗ
        (fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ fockAnnihilation (ofLex q).1 (ofLex q).2) =
      (if q = r then fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ
          fockAnnihilation (ofLex s).1 (ofLex s).2 else 0) -
        (if s = p then fockCreation (ofLex r).1 (ofLex r).2 ∘ₗ
          fockAnnihilation (ofLex q).1 (ofLex q).2 else 0) := by
  have hca : ∀ x y : SpinOrbital d,
      fockCreation (ofLex x).1 (ofLex x).2 ∘ₗ fockAnnihilation (ofLex y).1 (ofLex y).2 +
        fockAnnihilation (ofLex y).1 (ofLex y).2 ∘ₗ fockCreation (ofLex x).1 (ofLex x).2 =
          if x = y then LinearMap.id else 0 := fun x y ↦ by
    rw [fockCreation_comp_fockAnnihilation_add]; by_cases h : x = y <;> simp [h]
  let cp := fockCreation (ofLex p).1 (ofLex p).2
  let aq := fockAnnihilation (ofLex q).1 (ofLex q).2
  let cr := fockCreation (ofLex r).1 (ofLex r).2
  let as' := fockAnnihilation (ofLex s).1 (ofLex s).2
  have h1 : aq ∘ₗ cr = (if q = r then LinearMap.id else 0) - cr ∘ₗ aq := by
    simpa [cp, aq, cr, eq_comm] using eq_sub_of_add_eq' (hca r q)
  have h2 : cp ∘ₗ cr = -(cr ∘ₗ cp) :=
    eq_neg_of_add_eq_zero_left (fockCreation_comp_fockCreation_add _ _ _ _)
  have h3 : aq ∘ₗ as' = -(as' ∘ₗ aq) :=
    eq_neg_of_add_eq_zero_left (fockAnnihilation_comp_fockAnnihilation_add _ _ _ _)
  have h4 : cp ∘ₗ as' = (if s = p then LinearMap.id else 0) - as' ∘ₗ cp := by
    simpa [cp, as', eq_comm] using eq_sub_of_add_eq (hca p s)
  refine sub_eq_of_eq_add ?_
  calc (cp ∘ₗ aq) ∘ₗ (cr ∘ₗ as')
      = cp ∘ₗ (aq ∘ₗ cr) ∘ₗ as' := by simp only [LinearMap.comp_assoc]
    _ = cp ∘ₗ ((if q = r then LinearMap.id else 0) - cr ∘ₗ aq) ∘ₗ as' := by rw [h1]
    _ = (if q = r then cp ∘ₗ as' else 0) - (cp ∘ₗ cr) ∘ₗ (aq ∘ₗ as') := by
        rw [LinearMap.sub_comp, LinearMap.comp_sub]
        by_cases hqr : q = r <;> simp [hqr, LinearMap.comp_assoc]
    _ = (if q = r then cp ∘ₗ as' else 0) - cr ∘ₗ (cp ∘ₗ as') ∘ₗ aq := by
        rw [h2, h3]; simp only [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg,
          LinearMap.comp_assoc]
    _ = (if q = r then cp ∘ₗ as' else 0) -
          cr ∘ₗ ((if s = p then LinearMap.id else 0) - as' ∘ₗ cp) ∘ₗ aq := by rw [h4]
    _ = (if q = r then cp ∘ₗ as' else 0) - (if s = p then cr ∘ₗ aq else 0) +
          (cr ∘ₗ as') ∘ₗ (cp ∘ₗ aq) := by
        rw [LinearMap.sub_comp, LinearMap.comp_sub]
        by_cases hsp : s = p <;> simp [hsp, LinearMap.comp_assoc]; abel

/-- Fundamental one-body fermionic Lie bracket:
`[f_p^† f_q, f_r^† f_s] = δ_{qr} f_p^† f_s - δ_{sp} f_r^† f_q`. -/
theorem oneBodyFermionOp_comp_sub_comm (N d : ℕ) (p q r s : SpinOrbital d) :
    oneBodyFermionOp N d p q ∘ₗ oneBodyFermionOp N d r s -
        oneBodyFermionOp N d r s ∘ₗ oneBodyFermionOp N d p q =
      (if q = r then oneBodyFermionOp N d p s else 0) -
        (if s = p then oneBodyFermionOp N d r q else 0) := by
  ext ψ
  have hf := congrArg (fockProject N d)
    (LinearMap.congr_fun (fockCreateAnnihil_comp_sub_comm d p q r s) (fockEmbed N d ψ))
  have hcomp : ∀ u v x y : SpinOrbital d, fockProject N d
      (fockCreation (ofLex u).1 (ofLex u).2 (fockAnnihilation (ofLex v).1 (ofLex v).2
        (fockCreation (ofLex x).1 (ofLex x).2
          (fockAnnihilation (ofLex y).1 (ofLex y).2 (fockEmbed N d ψ))))) =
      oneBodyFermionOp N d u v (oneBodyFermionOp N d x y ψ) := fun u v x y ↦ by
    have hxy := LinearMap.congr_fun (fockEmbed_oneBodyFermionOp N d x y) ψ
    simp only [LinearMap.comp_apply] at hxy; rw [← hxy]; rfl
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hf ⊢
  rw [hcomp p q r s, hcomp r s p q] at hf; rw [hf]
  by_cases hqr : q = r <;> by_cases hsp : s = p <;>
    simp [hqr, hsp, oneBodyFermionOp_def, LinearMap.comp_apply]

end FockOperators

section SpinGenerators

private theorem sum_comp_sub_sum_comp {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (s : Finset ι) (f g : ι → V →ₗ[ℂ] V) :
    (∑ i ∈ s, f i) ∘ₗ (∑ j ∈ s, g j) - (∑ j ∈ s, g j) ∘ₗ (∑ i ∈ s, f i) =
      ∑ i ∈ s, ∑ j ∈ s, (f i ∘ₗ g j - g j ∘ₗ f i) := by
  simp only [← Module.End.mul_eq_comp]
  rw [Finset.sum_mul s f]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private theorem comp_sum_sub_sum_comp {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (f : V →ₗ[ℂ] V) (s : Finset ι) (g : ι → V →ₗ[ℂ] V) :
    f ∘ₗ (∑ i ∈ s, g i) - (∑ i ∈ s, g i) ∘ₗ f = ∑ i ∈ s, (f ∘ₗ g i - g i ∘ₗ f) := by
  simp only [← Module.End.mul_eq_comp]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- Single-orbital spin-`z` operator `S_i^z = (1 / 2)(f_{iα}^† f_{iα} - f_{iβ}^† f_{iβ})`. -/
noncomputable def orbitalSpinSz (N d : ℕ) (i : Fin d) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  (1 / 2 : ℂ) • (oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 0)) -
    oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 1)))

/-- Definitional unfolding of `orbitalSpinSz`. -/
theorem orbitalSpinSz_def (N d : ℕ) (i : Fin d) : orbitalSpinSz N d i =
    (1 / 2 : ℂ) • (oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 0)) -
      oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 1))) := by rfl

/-- Single-orbital spin raising operator `S_i^+ = f_{iα}^† f_{iβ}`. -/
noncomputable def orbitalSpinSp (N d : ℕ) (i : Fin d) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 1))

/-- Definitional unfolding of `orbitalSpinSp`. -/
theorem orbitalSpinSp_def (N d : ℕ) (i : Fin d) :
    orbitalSpinSp N d i = oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 1)) := by rfl

/-- Single-orbital spin lowering operator `S_i^- = f_{iβ}^† f_{iα}`. -/
noncomputable def orbitalSpinSm (N d : ℕ) (i : Fin d) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 0))

/-- Definitional unfolding of `orbitalSpinSm`. -/
theorem orbitalSpinSm_def (N d : ℕ) (i : Fin d) :
    orbitalSpinSm N d i = oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 0)) := by rfl

/-- Total spin-`z` generator `S_z = (1 / 2) ∑_i (n_{iα} - n_{iβ})` (`Eq. (2)`). -/
noncomputable def spinSzOp (N d : ℕ) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  (1 / 2 : ℂ) • ∑ i : Fin d, (oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 0)) -
    oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 1)))

/-- Definitional unfolding of `spinSzOp`. -/
theorem spinSzOp_def (N d : ℕ) : spinSzOp N d = (1 / 2 : ℂ) • ∑ i : Fin d,
    (oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 0)) -
      oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 1))) := by rfl

/-- `spinSzOp` as the sum of single-orbital spin-`z` operators `∑ i, S_i^z`. -/
theorem spinSzOp_eq_sum_orbitalSpinSz (N d : ℕ) :
    spinSzOp N d = ∑ i : Fin d, orbitalSpinSz N d i := by
  rw [spinSzOp_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (orbitalSpinSz_def N d i).symm

/-- Total spin raising generator `S_+ = ∑_i f_{iα}^† f_{iβ}`. -/
noncomputable def spinSpOp (N d : ℕ) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  ∑ i : Fin d, oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 1))

/-- Definitional unfolding of `spinSpOp`. -/
theorem spinSpOp_def (N d : ℕ) :
    spinSpOp N d = ∑ i : Fin d, oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 1)) := by rfl

/-- Total spin lowering generator `S_- = ∑_i f_{iβ}^† f_{iα}`. -/
noncomputable def spinSmOp (N d : ℕ) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  ∑ i : Fin d, oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 0))

/-- Definitional unfolding of `spinSmOp`. -/
theorem spinSmOp_def (N d : ℕ) :
    spinSmOp N d = ∑ i : Fin d, oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 0)) := by rfl

/-- Total spin quadratic Casimir operator `S² = S_z² + (1 / 2)(S_+ S_- + S_- S_+)`. -/
noncomputable def spinCasimirOp (N d : ℕ) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  Sl2StarRep.casimirOp (spinSzOp N d) (spinSpOp N d) (spinSmOp N d)

/-- Definitional unfolding of `spinCasimirOp`. -/
theorem spinCasimirOp_def (N d : ℕ) : spinCasimirOp N d =
    Sl2StarRep.casimirOp (spinSzOp N d) (spinSpOp N d) (spinSmOp N d) := by rfl

/-- `Eq. (3)`: `S² = ∑ i j, (S_i^z S_j^z + (1 / 2)(S_i^+ S_j^- + S_i^- S_j^+))`. -/
theorem spinCasimirOp_eq_sum (N d : ℕ) :
    spinCasimirOp N d = ∑ i : Fin d, ∑ j : Fin d,
      (orbitalSpinSz N d i ∘ₗ orbitalSpinSz N d j +
        (1 / 2 : ℂ) • (orbitalSpinSp N d i ∘ₗ orbitalSpinSm N d j +
          orbitalSpinSm N d i ∘ₗ orbitalSpinSp N d j)) := by
  rw [spinCasimirOp_def, Sl2StarRep.casimirOp_def, spinSzOp_eq_sum_orbitalSpinSz, spinSpOp_def,
    spinSmOp_def, sq, Module.End.mul_eq_comp]
  simp_rw [← orbitalSpinSp_def, ← orbitalSpinSm_def, ← Module.End.mul_eq_comp, Finset.sum_mul,
    Finset.mul_sum]
  simp only [smul_add, Finset.smul_sum, ← Finset.sum_add_distrib]

private theorem spinSzDiff_comm_oneBody (N d : ℕ) (i j : Fin d) (σ τ : Fin 2) (hne : σ ≠ τ) :
    (oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 0)) -
        oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 1))) ∘ₗ
      oneBodyFermionOp N d (toLex (j, σ)) (toLex (j, τ)) -
    oneBodyFermionOp N d (toLex (j, σ)) (toLex (j, τ)) ∘ₗ
      (oneBodyFermionOp N d (toLex (i, 0)) (toLex (i, 0)) -
        oneBodyFermionOp N d (toLex (i, 1)) (toLex (i, 1))) =
    if i = j then (if σ = 0 then (2 : ℂ) else -2) •
      oneBodyFermionOp N d (toLex (i, σ)) (toLex (i, τ)) else 0 := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_sub_sub_comm,
    oneBodyFermionOp_comp_sub_comm, oneBodyFermionOp_comp_sub_comm]
  rcases fin2_eq_zero_or_one σ with rfl | rfl <;> rcases fin2_eq_zero_or_one τ with rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | by_cases hij : i = j <;> simp [hij, Ne.symm, two_smul]
  abel

/-- Total-spin operators `(spinSzOp, spinSpOp, spinSmOp)` form a `Sl2StarRep.IsSl2StarRep`. -/
theorem isSl2StarRep_fermionSpin (N d : ℕ) :
    Sl2StarRep.IsSl2StarRep (spinSzOp N d) (spinSpOp N d) (spinSmOp N d) where
  sz_isSymmetric x y := by
    simp only [spinSzOp_def, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      inner_smul_left, inner_smul_right, inner_sum, sum_inner, inner_sub_left, inner_sub_right,
      inner_oneBodyFermionOp_eq, map_div₀, map_one, map_ofNat]
  sp_adjoint_sm x y := by
    simp only [spinSpOp_def, spinSmOp_def, LinearMap.sum_apply, inner_sum, sum_inner,
      inner_oneBodyFermionOp_eq]
  comm_sp_sm := by
    rw [spinSpOp_def, spinSmOp_def, spinSzOp_def, sum_comp_sub_sum_comp]
    simp_rw [oneBodyFermionOp_comp_sub_comm, toLex_inj, Prod.mk.injEq, and_true]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, smul_smul]; norm_num
  comm_sz_sp := by
    rw [spinSzOp_def, spinSpOp_def, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub,
      sum_comp_sub_sum_comp]
    simp_rw [spinSzDiff_comm_oneBody N d _ _ 0 1 (by decide)]
    simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ, ← Finset.smul_sum,
      smul_smul]; norm_num
  comm_sz_sm := by
    rw [spinSzOp_def, spinSmOp_def, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub,
      sum_comp_sub_sum_comp]
    simp_rw [spinSzDiff_comm_oneBody N d _ _ 1 0 (by decide)]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.smul_sum, smul_smul]; norm_num

/-- Total-spin and magnetization symmetry sector `\mathcal{H}_N^{(S, M)}` (`2S`, `2M`). -/
@[expose] noncomputable def symmSector (N twoS : ℕ) (twoM : ℤ) (d : ℕ) :
    Submodule ℂ (FermionHilbertSpace N d) :=
  Sl2StarRep.sector (spinSzOp N d) (spinSpOp N d) (spinSmOp N d) twoS twoM

/-- Definitional unfolding of `symmSector`. -/
theorem symmSector_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ) : symmSector N twoS twoM d =
    Sl2StarRep.sector (spinSzOp N d) (spinSpOp N d) (spinSmOp N d) twoS twoM := by rfl

/-- Membership characterization for `symmSector`. -/
@[simp, grind =] theorem mem_symmSector_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {v : FermionHilbertSpace N d} :
    v ∈ symmSector N twoS twoM d ↔
      spinCasimirOp N d v = Sl2StarRep.casimirEigenvalue twoS • v ∧
        spinSzOp N d v = Sl2StarRep.szEigenvalue twoM • v := by
  rw [symmSector_def, Sl2StarRep.mem_sector_iff, spinCasimirOp_def]

/-- Distinct `(twoS, twoM)` symmetry sectors are pairwise orthogonal. -/
theorem orthogonalFamily_symmSector (N d : ℕ) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ symmSector N p.1 p.2 d)
      (fun p ↦ (symmSector N p.1 p.2 d).subtypeₗᵢ) :=
  (isSl2StarRep_fermionSpin N d).orthogonalFamily_sector

/-- Peter–Weyl exhaustion (`Eq. (4)`): `FermionHilbertSpace N d` is the orthogonal direct sum
of all `(twoS, twoM)` spin symmetry sectors. -/
theorem iSup_symmSector_eq_top (N d : ℕ) : ⨆ p : ℕ × ℤ, symmSector N p.1 p.2 d = ⊤ :=
  (isSl2StarRep_fermionSpin N d).iSup_sector_eq_top

/-- Invalid `(twoS, twoM)` pairs vanish unless `-2S ≤ 2M ≤ 2S` with `2S - 2M` even. -/
theorem symmSector_eq_bot_of_not_valid (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hbad : ¬ (-(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM))) :
    symmSector N twoS twoM d = ⊥ :=
  (isSl2StarRep_fermionSpin N d).sector_eq_bot_of_not_valid hbad

private noncomputable def spinCount {d : ℕ} (σ : Fin 2) (s : Finset (SpinOrbital d)) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ toLex (i, σ) ∈ s).card

private theorem spinCount_zero_add_one {d : ℕ} (s : Finset (SpinOrbital d)) :
    spinCount 0 s + spinCount 1 s = s.card := by
  have hcard : s.card = ∑ p : SpinOrbital d, if p ∈ s then 1 else 0 := by
    rw [← Finset.card_filter]; simp
  rw [hcard, Fintype.sum_equiv ofLex _ (fun q : Fin d × Fin 2 ↦ if toLex q ∈ s then 1 else 0)
    (fun _ ↦ by rw [toLex_ofLex]), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, spinCount, Finset.card_filter]

private theorem spinSzOp_apply_coord (N d : ℕ) (ψ : FermionHilbertSpace N d)
    (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    spinSzOp N d ψ s =
      (((spinCount 0 s.1 : ℤ) - (spinCount 1 s.1 : ℤ) : ℤ) : ℂ) / 2 * ψ s := by
  rw [spinSzOp_def, LinearMap.smul_apply, PiLp.smul_apply, LinearMap.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  simp only [LinearMap.sub_apply, PiLp.sub_apply, oneBodyFermionOp_self_apply]
  have hsplit (σ : Fin 2) : ∑ i : Fin d, (if toLex (i, σ) ∈ s.1 then ψ s else 0) =
      (spinCount σ s.1 : ℂ) * ψ s := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [Finset.sum_sub_distrib, hsplit 0, hsplit 1, smul_eq_mul]; push_cast; ring

/-- Symmetry sector `symmSector N twoS twoM d` vanishes if `N < twoS` or `N - twoS` is odd. -/
theorem symmSector_eq_bot_of_gt_or_odd (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hbad : N < twoS ∨ ¬ Even (N - twoS)) : symmSector N twoS twoM d = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv; by_contra hv0
  obtain ⟨hlo, hhi, hpar⟩ :
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) :=
    by_contra fun hnv ↦ hv0 ((Submodule.eq_bot_iff _).mp
      (symmSector_eq_bot_of_not_valid N twoS twoM d hnv) v hv)
  let Φ := (isSl2StarRep_fermionSpin N d).raiseToTopIsometry twoS twoM hlo hhi hpar
  obtain ⟨s, hs0⟩ : ∃ s, (Φ ⟨v, hv⟩).1 s ≠ 0 := by
    by_contra! hzero; exact hv0 (congrArg Subtype.val
      ((LinearIsometryEquiv.map_eq_zero_iff Φ).mp (Subtype.ext (PiLp.ext hzero))))
  have hcoord := congrArg (fun x : FermionHilbertSpace N d ↦ x s)
    (mem_symmSector_iff.mp (Φ ⟨v, hv⟩).2).2
  rw [spinSzOp_apply_coord, PiLp.smul_apply, smul_eq_mul, Sl2StarRep.szEigenvalue_def] at hcoord
  have heq_z : (spinCount 0 s.1 : ℤ) - (spinCount 1 s.1 : ℤ) = (twoS : ℤ) := by
    exact_mod_cast (by linear_combination 2 * mul_right_cancel₀ hs0 hcoord :
      (((spinCount 0 s.1 : ℤ) - (spinCount 1 s.1 : ℤ) : ℤ) : ℂ) = (twoS : ℂ))
  have hcard : spinCount 0 s.1 + spinCount 1 s.1 = N := by rw [spinCount_zero_add_one, s.2]
  rcases hbad with hgt | hodd <;> [omega; exact hodd ⟨spinCount 1 s.1, by omega⟩]

end SpinGenerators

section UnitaryGenerators

/-- Orbital `U(d)` generator `E_{ij} = f_{jα}^† f_{iα} + f_{jβ}^† f_{iβ}` (`Eq. (11)`). -/
noncomputable def uGenOp (N d : ℕ) (i j : Fin d) :
    FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d :=
  oneBodyFermionOp N d (toLex (j, 0)) (toLex (i, 0)) +
    oneBodyFermionOp N d (toLex (j, 1)) (toLex (i, 1))

/-- Definitional unfolding of `uGenOp`. -/
theorem uGenOp_def (N d : ℕ) (i j : Fin d) : uGenOp N d i j =
    oneBodyFermionOp N d (toLex (j, 0)) (toLex (i, 0)) +
      oneBodyFermionOp N d (toLex (j, 1)) (toLex (i, 1)) := by rfl

/-- Exact Hilbert adjoint of `uGenOp N d i j` is `uGenOp N d j i`. -/
theorem inner_uGenOp_eq (N d : ℕ) (i j : Fin d) (ψ φ : FermionHilbertSpace N d) :
    ⟪uGenOp N d i j ψ, φ⟫_ℂ = ⟪ψ, uGenOp N d j i φ⟫_ℂ := by
  simp only [uGenOp_def, LinearMap.add_apply, inner_add_left, inner_add_right,
    inner_oneBodyFermionOp_eq]

private theorem uGenOp_comm_oneBodySpin (N d : ℕ) (i j k : Fin d) (σ τ : Fin 2) :
    uGenOp N d i j ∘ₗ oneBodyFermionOp N d (toLex (k, σ)) (toLex (k, τ)) -
        oneBodyFermionOp N d (toLex (k, σ)) (toLex (k, τ)) ∘ₗ uGenOp N d i j =
      (if i = k then oneBodyFermionOp N d (toLex (j, σ)) (toLex (k, τ)) else 0) -
        (if k = j then oneBodyFermionOp N d (toLex (k, σ)) (toLex (i, τ)) else 0) := by
  rw [uGenOp_def, LinearMap.add_comp, LinearMap.comp_add, add_sub_add_comm,
    oneBodyFermionOp_comp_sub_comm, oneBodyFermionOp_comp_sub_comm]
  rcases fin2_eq_zero_or_one σ with rfl | rfl <;> rcases fin2_eq_zero_or_one τ with rfl | rfl <;>
    by_cases hik : i = k <;> by_cases hjk : k = j <;> simp [hik, hjk]
  all_goals abel

/-- `uGenOp N d i j` commutes with `spinSzOp N d`. -/
theorem uGenOp_comm_spinSz (N d : ℕ) (i j : Fin d) :
    uGenOp N d i j ∘ₗ spinSzOp N d = spinSzOp N d ∘ₗ uGenOp N d i j := by
  apply sub_eq_zero.mp
  rw [spinSzOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub,
    Finset.sum_sub_distrib, LinearMap.comp_sub, LinearMap.sub_comp, sub_sub_sub_comm,
    comp_sum_sub_sum_comp, comp_sum_sub_sum_comp]
  simp_rw [uGenOp_comm_oneBodySpin, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, smul_zero]

/-- `uGenOp N d i j` commutes with `spinSpOp N d`. -/
theorem uGenOp_comm_spinSp (N d : ℕ) (i j : Fin d) :
    uGenOp N d i j ∘ₗ spinSpOp N d = spinSpOp N d ∘ₗ uGenOp N d i j := by
  apply sub_eq_zero.mp; rw [spinSpOp_def, comp_sum_sub_sum_comp]
  simp_rw [uGenOp_comm_oneBodySpin, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

/-- `uGenOp N d i j` commutes with `spinSmOp N d`. -/
theorem uGenOp_comm_spinSm (N d : ℕ) (i j : Fin d) :
    uGenOp N d i j ∘ₗ spinSmOp N d = spinSmOp N d ∘ₗ uGenOp N d i j := by
  apply sub_eq_zero.mp; rw [spinSmOp_def, comp_sum_sub_sum_comp]
  simp_rw [uGenOp_comm_oneBodySpin, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

/-- `uGenOp N d i j` commutes with `spinCasimirOp N d`. -/
theorem uGenOp_comm_spinCasimir (N d : ℕ) (i j : Fin d) :
    uGenOp N d i j ∘ₗ spinCasimirOp N d = spinCasimirOp N d ∘ₗ uGenOp N d i j :=
  Sl2StarRep.IsSl2StarRep.comm_casimirOp_of_comm (uGenOp_comm_spinSz N d i j)
    (uGenOp_comm_spinSp N d i j) (uGenOp_comm_spinSm N d i j)

/-- `uGenOp N d i j` preserves every `(twoS, twoM)` spin symmetry sector. -/
theorem uGenOp_mem_symmSector {N twoS : ℕ} {twoM : ℤ} {d : ℕ} (i j : Fin d)
    {v : FermionHilbertSpace N d} (hv : v ∈ symmSector N twoS twoM d) :
    uGenOp N d i j v ∈ symmSector N twoS twoM d :=
  Sl2StarRep.IsSl2StarRep.mem_sector_map_of_comm (uGenOp_comm_spinSz N d i j)
    (uGenOp_comm_spinSp N d i j) (uGenOp_comm_spinSm N d i j) hv

/-- `gl_d` Lie bracket `[E_{ij}, E_{kl}] = δ_{il} E_{kj} - δ_{kj} E_{il}`. -/
theorem uGenOp_comp_sub_comm (N d : ℕ) (i j k l : Fin d) :
    uGenOp N d i j ∘ₗ uGenOp N d k l - uGenOp N d k l ∘ₗ uGenOp N d i j =
      (if i = l then uGenOp N d k j else 0) - (if k = j then uGenOp N d i l else 0) := by
  rw [uGenOp_def, uGenOp_def]; simp only [LinearMap.add_comp, LinearMap.comp_add]
  rw [show ∀ a b c e : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d,
      (a ∘ₗ c + b ∘ₗ c + (a ∘ₗ e + b ∘ₗ e)) - (c ∘ₗ a + e ∘ₗ a + (c ∘ₗ b + e ∘ₗ b)) =
        (a ∘ₗ c - c ∘ₗ a) + (a ∘ₗ e - e ∘ₗ a) + (b ∘ₗ c - c ∘ₗ b) + (b ∘ₗ e - e ∘ₗ b)
      from fun _ _ _ _ ↦ by abel]
  simp only [oneBodyFermionOp_comp_sub_comm, toLex_inj, Prod.mk.injEq, and_true]
  by_cases hil : i = l <;> by_cases hkj : k = j <;> simp [hil, hkj, uGenOp_def] <;> abel

/-- Spatial orbital occupation number `n_i(s) ∈ {0, 1, 2}` of a Slater index set `s`. -/
def orbitalCount {d : ℕ} (i : Fin d) (s : Finset (SpinOrbital d)) : ℕ :=
  (s.filter fun p ↦ (ofLex p).1 = i).card

/-- Definitional unfolding of `orbitalCount`. -/
theorem orbitalCount_def {d : ℕ} (i : Fin d) (s : Finset (SpinOrbital d)) :
    orbitalCount i s = (s.filter fun p ↦ (ofLex p).1 = i).card := by rfl

/-- Explicit spin-sum formula for `orbitalCount`. -/
theorem orbitalCount_eq_ite {d : ℕ} (i : Fin d) (s : Finset (SpinOrbital d)) :
    orbitalCount i s = (if toLex (i, 0) ∈ s then 1 else 0) +
      (if toLex (i, 1) ∈ s then 1 else 0) := by
  have hcard : orbitalCount i s =
      ∑ p : SpinOrbital d, if p ∈ s ∧ (ofLex p).1 = i then 1 else 0 := by
    rw [orbitalCount_def, ← Finset.card_filter]; congr 1; ext; simp
  rw [hcard, Fintype.sum_equiv ofLex _ (fun q : Fin d × Fin 2 ↦
      if toLex q ∈ s ∧ q.1 = i then 1 else 0) (fun _ ↦ by rw [toLex_ofLex]),
    Fintype.sum_prod_type, Finset.sum_comm]
  have hrow (σ : Fin 2) : ∑ j : Fin d, (if toLex (j, σ) ∈ s ∧ j = i then 1 else 0) =
      if toLex (i, σ) ∈ s then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj]]; simp
  simp only [hrow, Fin.sum_univ_two]

/-- Pauli bound on spatial orbital occupation numbers: `orbitalCount i s ≤ 2`. -/
theorem orbitalCount_le_two {d : ℕ} (i : Fin d) (s : Finset (SpinOrbital d)) :
    orbitalCount i s ≤ 2 := by rw [orbitalCount_eq_ite]; split_ifs <;> omega

/-- Total particle number from spatial orbital counts: `∑ i, orbitalCount i s = s.card`. -/
theorem sum_orbitalCount_eq_card {d : ℕ} (s : Finset (SpinOrbital d)) :
    ∑ i : Fin d, orbitalCount i s = s.card := by
  simp_rw [orbitalCount_eq_ite, Finset.sum_add_distrib]
  have h01 (σ : Fin 2) : ∑ i : Fin d, (if toLex (i, σ) ∈ s then 1 else 0) = spinCount σ s := by
    simp [spinCount]
  rw [h01 0, h01 1, spinCount_zero_add_one]

/-- `E_{ii}` acts diagonally on Slater basis vectors with eigenvalue `orbitalCount i s.1`. -/
theorem uGenOp_diag_basis_apply (N d : ℕ) (i : Fin d)
    (s : { s : Finset (SpinOrbital d) // s.card = N }) :
    uGenOp N d i i (EuclideanSpace.basisFun _ ℂ s) =
      (orbitalCount i s.1 : ℂ) • EuclideanSpace.basisFun _ ℂ s := by
  ext t
  rw [uGenOp_def, LinearMap.add_apply, PiLp.add_apply, oneBodyFermionOp_self_apply,
    oneBodyFermionOp_self_apply, PiLp.smul_apply, smul_eq_mul, orbitalCount_eq_ite,
    basisFun_apply_ite s t]
  by_cases hst : s = t <;> simp [hst]

/-- Total number operator identity: `∑ i, E_{ii} = N • id`. -/
theorem sum_uGenOp_diag (N d : ℕ) :
    ∑ i : Fin d, uGenOp N d i i = (N : ℂ) • LinearMap.id := by
  ext ψ s
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, LinearMap.smul_apply,
    PiLp.smul_apply, LinearMap.id_apply, smul_eq_mul, uGenOp_def, LinearMap.add_apply,
    PiLp.add_apply, oneBodyFermionOp_self_apply]
  have h : ∀ i : Fin d, (if toLex (i, (0 : Fin 2)) ∈ s.1 then ψ s else 0) +
      (if toLex (i, (1 : Fin 2)) ∈ s.1 then ψ s else 0) = (orbitalCount i s.1 : ℂ) * ψ s :=
    fun i ↦ by rw [orbitalCount_eq_ite]; push_cast; split_ifs <;> ring
  simp_rw [h, ← Finset.sum_mul, ← Nat.cast_sum, sum_orbitalCount_eq_card, s.2]

/-- Trace normalization of the orbital 1RDM (`Eqs. (10)–(11)`): `∑ i, Tr[E_{ii} Γ] = N Tr[Γ]`. -/
theorem sum_trace_uGenOp_diag_comp (N d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    ∑ i : Fin d, LinearMap.trace ℂ (FermionHilbertSpace N d) (uGenOp N d i i ∘ₗ Γ) =
      (N : ℂ) * LinearMap.trace ℂ (FermionHilbertSpace N d) Γ := by
  simp_rw [← Module.End.mul_eq_comp]
  rw [← map_sum, ← Finset.sum_mul, Module.End.mul_eq_comp, sum_uGenOp_diag,
    LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]

/-- `M`-independence of `E_{ij}` matrix elements between spin-ladder states. -/
theorem inner_uGenOp_ladderIsometry_eq {N twoS : ℕ} {twoM twoM' : ℤ} {d : ℕ} (i j : Fin d)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ))
    (hpar' : Even ((twoS : ℤ) - twoM')) (x y : symmSector N twoS twoM d) :
    ⟪((isSl2StarRep_fermionSpin N d).ladderIsometry
          twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' x : FermionHilbertSpace N d),
        uGenOp N d i j ((isSl2StarRep_fermionSpin N d).ladderIsometry
          twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' y : FermionHilbertSpace N d)⟫_ℂ =
      ⟪(x : FermionHilbertSpace N d), uGenOp N d i j (y : FermionHilbertSpace N d)⟫_ℂ :=
  (isSl2StarRep_fermionSpin N d).inner_ladderIsometry_of_comm (uGenOp_comm_spinSz N d i j)
    (uGenOp_comm_spinSp N d i j) (uGenOp_comm_spinSm N d i j) hlo hhi hpar hlo' hhi' hpar' x y

/-- `M`-independence of the restricted trace of `E_{ij}` on `symmSector N twoS twoM d`. -/
theorem trace_uGenOp_restrict_symmSector_eq {N twoS : ℕ} {twoM twoM' : ℤ} {d : ℕ} (i j : Fin d)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ))
    (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (symmSector N twoS twoM d)
        ((uGenOp N d i j).restrict fun _ hv ↦ uGenOp_mem_symmSector i j hv) =
      LinearMap.trace ℂ (symmSector N twoS twoM' d)
        ((uGenOp N d i j).restrict fun _ hv ↦ uGenOp_mem_symmSector i j hv) :=
  (isSl2StarRep_fermionSpin N d).trace_restrict_sector_eq_of_comm (uGenOp_comm_spinSz N d i j)
    (uGenOp_comm_spinSp N d i j) (uGenOp_comm_spinSm N d i j) hlo hhi hpar hlo' hhi' hpar'

end UnitaryGenerators

end Papers.arxiv_2412_01805
