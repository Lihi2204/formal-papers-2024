module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Shestakov, Zerui Zhang, "An Anick type
   wild automorphism of free Poisson algebras", arXiv:2407.04919,
   https://arxiv.org/abs/2407.04919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.EnvelopingAlgebra
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Matrix.Basic

/-!
# Fox Derivatives, Jacobian Matrices, and the Chain Rule for Free Poisson Algebras

This module formalizes Section 3 of Shestakov and Zhang (`arXiv:2407.04919`):

- The universal enveloping algebras `FreePoissonEnv k n` (`P_n^e`) and `PolyEnv k n` (`C_n^e`), the
  commutativity of `PolyEnv k n`, the isomorphism `PolyEnv k 1 ≃ₐ[k] MvPolynomial (Fin 2) k`
  (`Corollary 3.2`), functorial lifts `envMapOfPoissonHom` (`φ^e`) and `polyEnvMapOfAlgHom`
  (`overline(φ)^e`), and the intertwining identity `overline(φ)^e ∘ π_n^e = π_n^e ∘ φ^e`.
- Fox derivatives `foxDeriv k i : FreePoissonAlgebra k (Fin n) →ₗ[k] FreePoissonEnv k n` constructed
  via a square-zero semi-direct product Poisson algebra, together with their Leibniz rules on
  products and Poisson brackets.
- The iterated-bracket Fox derivative expansion (`Lemma 3.3`).
- The Jacobian matrix `jacobianMatrix φ` (`J(φ) ∈ M_{n × n}(C_n^e)`), the chain rule
  `J(φ ∘ ψ) = overline(φ)^e(J(ψ)) * J(φ)` (`Lemma 3.4`), and conjugation
  invariance of the Jacobian determinant (`Lemma 3.5`).
- The reduction homomorphism `etaHom : C_3 →ₐ[k] FreePoissonOne k` (`η`), its enveloping lift
  `etaEnv` (`η^e`), vanishing of `η^e(π_3^e(∂f/∂x_3))` on `ker(π_3)` (`Lemma 3.6`), and the
  block structure and `2 × 2` minor determinant of
  `η^e(J(ψ φ ψ⁻¹))` (`Lemma 3.7`).

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_04919

open Poisson EnvelopingAlgebra

section EnvelopingAlgebras

/-- The universal enveloping algebra `P_n^e` of the `n`-generated free Poisson algebra `P_n`. -/
abbrev FreePoissonEnv (k : Type*) [Field k] (n : ℕ) : Type _ :=
  EnvelopingAlgebra k (FreePoissonAlgebra.bracket k (Fin n))

/-- The universal enveloping algebra `C_n^e` of the `n`-variable polynomial algebra `C_n`
endowed with the trivial Poisson bracket. -/
abbrev PolyEnv (k : Type*) [Field k] (n : ℕ) : Type _ :=
  EnvelopingAlgebra k
    (0 : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k)

/-- The multiplication generator `M_p ∈ C_n^e` for `p ∈ C_n`. -/
noncomputable def polyMulMap (k : Type*) [Field k] {n : ℕ} (p : MvPolynomial (Fin n) k) :
    PolyEnv k n :=
  mulMap k 0 p

/-- The Hamiltonian generator `H_p ∈ C_n^e` for `p ∈ C_n`. -/
noncomputable def polyHamMap (k : Type*) [Field k] {n : ℕ} (p : MvPolynomial (Fin n) k) :
    PolyEnv k n :=
  hamMap k 0 p

/-- Since `C_n` has trivial Poisson bracket, its universal enveloping algebra `C_n^e` is
commutative. -/
@[instance_reducible]
noncomputable scoped instance instCommRingPolyEnv (k : Type*) [Field k] (n : ℕ) :
    CommRing (PolyEnv k n) :=
  { (inferInstance : Ring (PolyEnv k n)) with
    mul_comm := fun a b ↦ @mul_comm (PolyEnv k n) commRingOfZero.toCommMagma a b }

private lemma polyEnv_hom_ext {k A : Type*} [Field k] [Ring A] [Algebra k A] {n : ℕ}
    {f g : PolyEnv k n →ₐ[k] A}
    (hmul : ∀ p : MvPolynomial (Fin n) k, f (polyMulMap k p) = g (polyMulMap k p))
    (hham : ∀ p : MvPolynomial (Fin n) k, f (polyHamMap k p) = g (polyHamMap k p)) :
    f = g :=
  EnvelopingAlgebra.hom_ext hmul hham

/-- The canonical enveloping algebra homomorphism `π_n^e : P_n^e →ₐ[k] C_n^e` induced by
abelianization `π_n : P_n →ₐ[k] C_n`. -/
noncomputable def abelianizeEnv (k : Type*) [Field k] (n : ℕ) :
    FreePoissonEnv k n →ₐ[k] PolyEnv k n :=
  EnvelopingAlgebra.map FreePoissonAlgebra.isPoissonAlgHom_abelianize

@[simp]
theorem abelianizeEnv_mulMap (k : Type*) [Field k] (n : ℕ) (a : FreePoissonAlgebra k (Fin n)) :
    abelianizeEnv k n (mulMap k (FreePoissonAlgebra.bracket k (Fin n)) a) =
      polyMulMap k (FreePoissonAlgebra.abelianize a) :=
  map_mulMap FreePoissonAlgebra.isPoissonAlgHom_abelianize a

@[simp]
theorem abelianizeEnv_hamMap (k : Type*) [Field k] (n : ℕ) (a : FreePoissonAlgebra k (Fin n)) :
    abelianizeEnv k n (hamMap k (FreePoissonAlgebra.bracket k (Fin n)) a) =
      polyHamMap k (FreePoissonAlgebra.abelianize a) :=
  map_hamMap FreePoissonAlgebra.isPoissonAlgHom_abelianize a

/-- The single-generator free Poisson enveloping algebra `P_1^e` is isomorphic to the polynomial
algebra `k[X_0, X_1]`. -/
noncomputable def freePoissonEnvOneEquiv (k : Type*) [Field k] :
    FreePoissonEnv k 1 ≃ₐ[k] MvPolynomial (Fin 2) k :=
  let toUnit := EnvelopingAlgebra.map
    (FreePoissonAlgebra.isPoissonAlgHom_map (R := k) (fun _ : Fin 1 ↦ ()))
  let fromUnit := EnvelopingAlgebra.map
    (FreePoissonAlgebra.isPoissonAlgHom_map (R := k) (fun _ : Unit ↦ (0 : Fin 1)))
  let hcomp₁ :
      (FreePoissonAlgebra.map (R := k) (fun _ : Fin 1 ↦ ())).comp
        (FreePoissonAlgebra.map (R := k) (fun _ : Unit ↦ (0 : Fin 1))) =
      AlgHom.id k (FreePoissonAlgebra k Unit) := by
    rw [← FreePoissonAlgebra.map_comp]
    exact FreePoissonAlgebra.map_id
  let hcomp₂ :
      (FreePoissonAlgebra.map (R := k) (fun _ : Unit ↦ (0 : Fin 1))).comp
        (FreePoissonAlgebra.map (R := k) (fun _ : Fin 1 ↦ ())) =
      AlgHom.id k (FreePoissonAlgebra k (Fin 1)) := by
    rw [← FreePoissonAlgebra.map_comp]
    have hfun : (fun _ : Unit ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ ()) = id := by
      ext i; fin_cases i; rfl
    rw [hfun, FreePoissonAlgebra.map_id]
  let e1 : FreePoissonEnv k 1 ≃ₐ[k]
      EnvelopingAlgebra k (FreePoissonAlgebra.bracket k Unit) :=
    AlgEquiv.ofAlgHom toUnit fromUnit
      (EnvelopingAlgebra.hom_ext
        (fun a ↦ by
          simp only [toUnit, fromUnit, AlgHom.comp_apply, map_mulMap, AlgHom.id_apply]
          rw [← AlgHom.comp_apply, hcomp₁, AlgHom.id_apply])
        (fun a ↦ by
          simp only [toUnit, fromUnit, AlgHom.comp_apply, map_hamMap, AlgHom.id_apply]
          rw [← AlgHom.comp_apply, hcomp₁, AlgHom.id_apply]))
      (EnvelopingAlgebra.hom_ext
        (fun a ↦ by
          simp only [toUnit, fromUnit, AlgHom.comp_apply, map_mulMap, AlgHom.id_apply]
          rw [← AlgHom.comp_apply, hcomp₂, AlgHom.id_apply])
        (fun a ↦ by
          simp only [toUnit, fromUnit, AlgHom.comp_apply, map_hamMap, AlgHom.id_apply]
          rw [← AlgHom.comp_apply, hcomp₂, AlgHom.id_apply]))
  e1.trans (freePoissonOneEquiv k)

/-- **Corollary 3.2**: `C_1^e` is isomorphic to `P_1^e` and hence to the
bivariate polynomial algebra `k[M_{x_1}, H_{x_1}]`. -/
noncomputable def polyEnvOneEquiv (k : Type*) [Field k] :
    PolyEnv k 1 ≃ₐ[k] MvPolynomial (Fin 2) k :=
  have hpolyPois : LinearMap.IsPoissonAlgHom
      (0 : MvPolynomial (Fin 1) k →ₗ[k] MvPolynomial (Fin 1) k →ₗ[k] MvPolynomial (Fin 1) k)
      (FreePoissonAlgebra.bracket k (Fin 1))
      (FreePoissonAlgebra.polySection (R := k) (X := Fin 1)) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun a b ↦ by
      simp [FreePoissonAlgebra.bracket_eq_zero_of_subsingleton k (Fin 1)]
  let hsec :
      (FreePoissonAlgebra.polySection (R := k) (X := Fin 1)).comp
        (FreePoissonAlgebra.abelianize (R := k) (X := Fin 1)) =
      AlgHom.id k (FreePoissonAlgebra k (Fin 1)) := by
    refine FreePoissonAlgebra.poissonAlgHom_ext (FreePoissonAlgebra.isPoissonBracket_bracket k _)
      (hpolyPois.comp FreePoissonAlgebra.isPoissonAlgHom_abelianize)
      (LinearMap.isPoissonAlgHom_id _)
      fun i ↦ by simp
  let invAb : PolyEnv k 1 →ₐ[k] FreePoissonEnv k 1 :=
    EnvelopingAlgebra.map hpolyPois
  let eAb : PolyEnv k 1 ≃ₐ[k] FreePoissonEnv k 1 :=
    AlgEquiv.ofAlgHom invAb (abelianizeEnv k 1)
      (EnvelopingAlgebra.hom_ext
        (fun a ↦ by
          rw [AlgHom.comp_apply, abelianizeEnv_mulMap, AlgHom.id_apply]
          dsimp only [invAb, polyMulMap]
          rw [map_mulMap hpolyPois, ← AlgHom.comp_apply, hsec, AlgHom.id_apply])
        (fun a ↦ by
          rw [AlgHom.comp_apply, abelianizeEnv_hamMap, AlgHom.id_apply]
          dsimp only [invAb, polyHamMap]
          rw [map_hamMap hpolyPois, ← AlgHom.comp_apply, hsec, AlgHom.id_apply]))
      (polyEnv_hom_ext
        (fun p ↦ by
          rw [AlgHom.comp_apply, AlgHom.id_apply]
          dsimp only [invAb, polyMulMap]
          rw [map_mulMap hpolyPois, abelianizeEnv_mulMap, FreePoissonAlgebra.abelianize_polySection]
          rfl)
        (fun p ↦ by
          rw [AlgHom.comp_apply, AlgHom.id_apply]
          dsimp only [invAb, polyHamMap]
          rw [map_hamMap hpolyPois, abelianizeEnv_hamMap, FreePoissonAlgebra.abelianize_polySection]
          rfl))
  eAb.trans (freePoissonEnvOneEquiv k)

/-- The polynomial algebra endomorphism `overline(φ) : C_n →ₐ[k] C_n` induced by an
endomorphism `φ : P_n →ₐ[k] P_n` via `x_i ↦ π_n(φ(x_i))`. -/
noncomputable def inducedPolyAlgHom {k : Type*} [Field k] {n : ℕ}
    (φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun i ↦ FreePoissonAlgebra.abelianize (φ (FreePoissonAlgebra.of k i))

@[simp]
theorem inducedPolyAlgHom_X {k : Type*} [Field k] {n : ℕ}
    (φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)) (i : Fin n) :
    inducedPolyAlgHom φ (MvPolynomial.X i) =
      FreePoissonAlgebra.abelianize (φ (FreePoissonAlgebra.of k i)) :=
  MvPolynomial.aeval_X _ i

/-- For any Poisson endomorphism `φ` of `P_n`, `overline(φ) ∘ π_n = π_n ∘ φ`. -/
theorem inducedPolyAlgHom_comp_abelianize {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ) :
    (inducedPolyAlgHom φ).comp FreePoissonAlgebra.abelianize =
      FreePoissonAlgebra.abelianize.comp φ := by
  refine FreePoissonAlgebra.poissonAlgHom_ext LinearMap.isPoissonBracket_zero
    ((LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun a b ↦ by
      have hab := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
        (FreePoissonAlgebra.isPoissonAlgHom_abelianize (R := k) (X := Fin n))
      simp only [AlgHom.comp_apply, hab a b, LinearMap.zero_apply, map_zero])
    (FreePoissonAlgebra.isPoissonAlgHom_abelianize.comp hφ)
    fun i ↦ by simp

/-- Pointwise form of `inducedPolyAlgHom_comp_abelianize`:
`overline(φ)(π_n(a)) = π_n(φ(a))`. -/
theorem inducedPolyAlgHom_abelianize {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (a : FreePoissonAlgebra k (Fin n)) :
    inducedPolyAlgHom φ (FreePoissonAlgebra.abelianize a) =
      FreePoissonAlgebra.abelianize (φ a) :=
  AlgHom.congr_fun (inducedPolyAlgHom_comp_abelianize hφ) a

theorem inducedPolyAlgHom_id (k : Type*) [Field k] (n : ℕ) :
    inducedPolyAlgHom (AlgHom.id k (FreePoissonAlgebra k (Fin n))) =
      AlgHom.id k (MvPolynomial (Fin n) k) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem inducedPolyAlgHom_comp {k : Type*} [Field k] {n : ℕ}
    {φ ψ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ) :
    inducedPolyAlgHom (φ.comp ψ) =
      (inducedPolyAlgHom φ).comp (inducedPolyAlgHom ψ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [inducedPolyAlgHom_abelianize hφ]

/-- The associative algebra endomorphism `φ^e : P_n^e →ₐ[k] P_n^e` induced by a Poisson
endomorphism `φ : P_n →ₐ[k] P_n`. -/
noncomputable def envMapOfPoissonHom {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ) :
    FreePoissonEnv k n →ₐ[k] FreePoissonEnv k n :=
  EnvelopingAlgebra.map hφ

@[simp]
theorem envMapOfPoissonHom_mulMap {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (a : FreePoissonAlgebra k (Fin n)) :
    envMapOfPoissonHom hφ (mulMap k (FreePoissonAlgebra.bracket k (Fin n)) a) =
      mulMap k (FreePoissonAlgebra.bracket k (Fin n)) (φ a) :=
  map_mulMap hφ a

@[simp]
theorem envMapOfPoissonHom_hamMap {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (a : FreePoissonAlgebra k (Fin n)) :
    envMapOfPoissonHom hφ (hamMap k (FreePoissonAlgebra.bracket k (Fin n)) a) =
      hamMap k (FreePoissonAlgebra.bracket k (Fin n)) (φ a) :=
  map_hamMap hφ a

private lemma isPoissonAlgHom_polyZero {k : Type*} [Field k] {n : ℕ}
    (ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    LinearMap.IsPoissonAlgHom
      (0 : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k)
      (0 : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k)
      ψ :=
  (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ by simp

/-- The associative algebra endomorphism `ψ^e : C_n^e →ₐ[k] C_n^e` induced by any algebra
endomorphism `ψ : C_n →ₐ[k] C_n`. -/
noncomputable def polyEnvMapOfAlgHom {k : Type*} [Field k] {n : ℕ}
    (ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    PolyEnv k n →ₐ[k] PolyEnv k n :=
  EnvelopingAlgebra.map (isPoissonAlgHom_polyZero ψ)

@[simp]
theorem polyEnvMapOfAlgHom_mulMap {k : Type*} [Field k] {n : ℕ}
    (ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (p : MvPolynomial (Fin n) k) :
    polyEnvMapOfAlgHom ψ (polyMulMap k p) = polyMulMap k (ψ p) :=
  map_mulMap (isPoissonAlgHom_polyZero ψ) p

@[simp]
theorem polyEnvMapOfAlgHom_hamMap {k : Type*} [Field k] {n : ℕ}
    (ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (p : MvPolynomial (Fin n) k) :
    polyEnvMapOfAlgHom ψ (polyHamMap k p) = polyHamMap k (ψ p) :=
  map_hamMap (isPoissonAlgHom_polyZero ψ) p

theorem polyEnvMapOfAlgHom_id (k : Type*) [Field k] (n : ℕ) :
    polyEnvMapOfAlgHom (AlgHom.id k (MvPolynomial (Fin n) k)) =
      AlgHom.id k (PolyEnv k n) :=
  polyEnv_hom_ext (fun p ↦ by simp) (fun p ↦ by simp)

theorem polyEnvMapOfAlgHom_comp {k : Type*} [Field k] {n : ℕ}
    (ψ₁ ψ₂ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    polyEnvMapOfAlgHom (ψ₁.comp ψ₂) =
      (polyEnvMapOfAlgHom ψ₁).comp (polyEnvMapOfAlgHom ψ₂) :=
  polyEnv_hom_ext (fun p ↦ by simp) (fun p ↦ by simp)

/-- Equation `\eqref{indu-e}`: `overline(φ)^e ∘ π_n^e = π_n^e ∘ φ^e`. -/
theorem polyEnvMapOfAlgHom_comp_abelianizeEnv {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ) :
    (polyEnvMapOfAlgHom (inducedPolyAlgHom φ)).comp (abelianizeEnv k n) =
      (abelianizeEnv k n).comp (envMapOfPoissonHom hφ) :=
  EnvelopingAlgebra.hom_ext
    (fun a ↦ by simp [inducedPolyAlgHom_abelianize hφ])
    (fun a ↦ by simp [inducedPolyAlgHom_abelianize hφ])

/-- Pointwise form of `\eqref{indu-e}`: `overline(φ)^e(π_n^e(u)) = π_n^e(φ^e(u))`. -/
theorem polyEnvMapOfAlgHom_abelianizeEnv {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (u : FreePoissonEnv k n) :
    polyEnvMapOfAlgHom (inducedPolyAlgHom φ) (abelianizeEnv k n u) =
      abelianizeEnv k n (envMapOfPoissonHom hφ u) :=
  AlgHom.congr_fun (polyEnvMapOfAlgHom_comp_abelianizeEnv hφ) u

end EnvelopingAlgebras

section FoxDerivatives

@[ext]
private structure FoxSemiDirect (k : Type*) [Field k] (n : ℕ) where
  fst : FreePoissonAlgebra k (Fin n)
  snd : FreePoissonEnv k n

private noncomputable instance instAddCommGroupFoxSemiDirect (k : Type*) [Field k] (n : ℕ) :
    AddCommGroup (FoxSemiDirect k n) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero := ⟨0, 0⟩
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul m x := ⟨m • x.fst, m • x.snd⟩
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ m x := by ext <;> exact succ_nsmul _ _
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  zsmul m x := ⟨m • x.fst, m • x.snd⟩
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' m x := by ext <;> exact SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m x := by ext <;> exact SubNegMonoid.zsmul_neg' m _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _

@[simp] private lemma foxSemiDirect_fst_zero (k : Type*) [Field k] (n : ℕ) :
    (0 : FoxSemiDirect k n).fst = 0 := rfl
@[simp] private lemma foxSemiDirect_snd_zero (k : Type*) [Field k] (n : ℕ) :
    (0 : FoxSemiDirect k n).snd = 0 := rfl
@[simp] private lemma foxSemiDirect_fst_add {k : Type*} [Field k] {n : ℕ}
    (x y : FoxSemiDirect k n) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma foxSemiDirect_snd_add {k : Type*} [Field k] {n : ℕ}
    (x y : FoxSemiDirect k n) : (x + y).snd = x.snd + y.snd := rfl

private noncomputable instance instModuleFoxSemiDirect (k : Type*) [Field k] (n : ℕ) :
    Module k (FoxSemiDirect k n) where
  smul r x := ⟨r • x.fst, r • x.snd⟩
  one_smul x := by ext <;> exact one_smul _ _
  mul_smul r s x := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r x y := by ext <;> exact smul_add _ _ _
  add_smul r s x := by ext <;> exact add_smul _ _ _
  zero_smul x := by ext <;> exact zero_smul k _

@[simp] private lemma foxSemiDirect_fst_smul {k : Type*} [Field k] {n : ℕ}
    (r : k) (x : FoxSemiDirect k n) : (r • x).fst = r • x.fst := rfl
@[simp] private lemma foxSemiDirect_snd_smul {k : Type*} [Field k] {n : ℕ}
    (r : k) (x : FoxSemiDirect k n) : (r • x).snd = r • x.snd := rfl

private noncomputable instance instCommRingFoxSemiDirect (k : Type*) [Field k] (n : ℕ) :
    CommRing (FoxSemiDirect k n) where
  mul x y :=
    ⟨x.fst * y.fst,
      mulMap k (FreePoissonAlgebra.bracket k (Fin n)) x.fst * y.snd +
        mulMap k (FreePoissonAlgebra.bracket k (Fin n)) y.fst * x.snd⟩
  left_distrib x y z := by
    ext
    · exact mul_add _ _ _
    · change mulMap k _ x.fst * (y.snd + z.snd) + mulMap k _ (y.fst + z.fst) * x.snd =
        (mulMap k _ x.fst * y.snd + mulMap k _ y.fst * x.snd) +
          (mulMap k _ x.fst * z.snd + mulMap k _ z.fst * x.snd)
      simp only [map_add, mul_add, add_mul]
      abel
  right_distrib x y z := by
    ext
    · exact add_mul _ _ _
    · change mulMap k _ (x.fst + y.fst) * z.snd + mulMap k _ z.fst * (x.snd + y.snd) =
        (mulMap k _ x.fst * z.snd + mulMap k _ z.fst * x.snd) +
          (mulMap k _ y.fst * z.snd + mulMap k _ z.fst * y.snd)
      simp only [map_add, mul_add, add_mul]
      abel
  zero_mul x := by
    ext
    · exact zero_mul _
    · change mulMap k _ 0 * x.snd + mulMap k _ x.fst * 0 = 0
      simp
  mul_zero x := by
    ext
    · exact mul_zero _
    · change mulMap k _ x.fst * 0 + mulMap k _ 0 * x.snd = 0
      simp
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · change mulMap k _ (x.fst * y.fst) * z.snd +
          mulMap k _ z.fst * (mulMap k _ x.fst * y.snd + mulMap k _ y.fst * x.snd) =
        mulMap k _ x.fst * (mulMap k _ y.fst * z.snd + mulMap k _ z.fst * y.snd) +
          mulMap k _ (y.fst * z.fst) * x.snd
      rw [← mulMap_mul, ← mulMap_mul]
      have hca : mulMap k (FreePoissonAlgebra.bracket k (Fin n)) z.fst *
          mulMap k (FreePoissonAlgebra.bracket k (Fin n)) x.fst =
        mulMap k (FreePoissonAlgebra.bracket k (Fin n)) x.fst *
          mulMap k (FreePoissonAlgebra.bracket k (Fin n)) z.fst := by
        rw [mulMap_mul, mul_comm z.fst x.fst, ← mulMap_mul]
      have hyz : mulMap k (FreePoissonAlgebra.bracket k (Fin n)) z.fst *
          mulMap k (FreePoissonAlgebra.bracket k (Fin n)) y.fst =
        mulMap k (FreePoissonAlgebra.bracket k (Fin n)) y.fst *
          mulMap k (FreePoissonAlgebra.bracket k (Fin n)) z.fst := by
        rw [mulMap_mul, mul_comm z.fst y.fst, ← mulMap_mul]
      simp only [mul_add, ← mul_assoc]
      rw [hca, hyz]
      abel
  one := ⟨1, 0⟩
  one_mul x := by
    ext
    · exact one_mul _
    · change mulMap k _ 1 * x.snd + mulMap k _ x.fst * 0 = x.snd
      simp
  mul_one x := by
    ext
    · exact mul_one _
    · change mulMap k _ x.fst * 0 + mulMap k _ 1 * x.snd = x.snd
      simp
  mul_comm x y := by
    ext
    · exact mul_comm _ _
    · exact add_comm _ _

private noncomputable instance instAlgebraFoxSemiDirect (k : Type*) [Field k] (n : ℕ) :
    Algebra k (FoxSemiDirect k n) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap k (FreePoissonAlgebra k (Fin n)) r, 0⟩
      map_one' := rfl
      map_mul' := fun r s ↦ by
        ext
        · exact map_mul _ r s
        · change (0 : FreePoissonEnv k n) =
            mulMap k _ (algebraMap k _ r) * 0 + mulMap k _ (algebraMap k _ s) * 0
          simp
      map_zero' := rfl
      map_add' := fun r s ↦ by
        ext
        · exact map_add _ r s
        · exact (add_zero 0).symm }
  commutes' r x := mul_comm _ _
  smul_def' r x := by
    ext
    · exact Algebra.smul_def r x.fst
    · change r • x.snd = mulMap k _ (algebraMap k _ r) * x.snd + mulMap k _ x.fst * 0
      simp only [mul_zero, add_zero, Algebra.algebraMap_eq_smul_one, map_smul, mulMap_one,
        smul_one_mul]

private noncomputable def foxSemiDirectBracket (k : Type*) [Field k] (n : ℕ) :
    FoxSemiDirect k n →ₗ[k] FoxSemiDirect k n →ₗ[k] FoxSemiDirect k n where
  toFun x :=
    { toFun := fun y ↦
        ⟨FreePoissonAlgebra.bracket k (Fin n) x.fst y.fst,
          hamMap k (FreePoissonAlgebra.bracket k (Fin n)) x.fst * y.snd -
            hamMap k (FreePoissonAlgebra.bracket k (Fin n)) y.fst * x.snd⟩
      map_add' := fun y₁ y₂ ↦ by
        ext
        · exact map_add _ _ _
        · change hamMap k _ x.fst * (y₁.snd + y₂.snd) - hamMap k _ (y₁.fst + y₂.fst) * x.snd =
            (hamMap k _ x.fst * y₁.snd - hamMap k _ y₁.fst * x.snd) +
              (hamMap k _ x.fst * y₂.snd - hamMap k _ y₂.fst * x.snd)
          simp only [map_add, mul_add, add_mul]
          abel
      map_smul' := fun r y ↦ by
        ext
        · exact map_smul _ r _
        · change hamMap k _ x.fst * (r • y.snd) - hamMap k _ (r • y.fst) * x.snd =
            r • (hamMap k _ x.fst * y.snd - hamMap k _ y.fst * x.snd)
          simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
  map_add' x₁ x₂ := by
    ext y
    · change FreePoissonAlgebra.bracket k (Fin n) (x₁.fst + x₂.fst) y.fst =
        FreePoissonAlgebra.bracket k (Fin n) x₁.fst y.fst +
          FreePoissonAlgebra.bracket k (Fin n) x₂.fst y.fst
      rw [map_add, LinearMap.add_apply]
    · change hamMap k _ (x₁.fst + x₂.fst) * y.snd - hamMap k _ y.fst * (x₁.snd + x₂.snd) =
        (hamMap k _ x₁.fst * y.snd - hamMap k _ y.fst * x₁.snd) +
          (hamMap k _ x₂.fst * y.snd - hamMap k _ y.fst * x₂.snd)
      simp only [map_add, add_mul, mul_add]
      abel
  map_smul' r x := by
    ext y
    · change FreePoissonAlgebra.bracket k (Fin n) (r • x.fst) y.fst =
        r • FreePoissonAlgebra.bracket k (Fin n) x.fst y.fst
      rw [map_smul, LinearMap.smul_apply]
    · change hamMap k _ (r • x.fst) * y.snd - hamMap k _ y.fst * (r • x.snd) =
        r • (hamMap k _ x.fst * y.snd - hamMap k _ y.fst * x.snd)
      simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma isPoissonBracket_foxSemiDirectBracket (k : Type*) [Field k] (n : ℕ) :
    (foxSemiDirectBracket k n).IsPoissonBracket := by
  let B := FreePoissonAlgebra.bracket k (Fin n)
  have hB := FreePoissonAlgebra.isPoissonBracket_bracket k (Fin n)
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · ext
    · exact hB.apply_self x.fst
    · change hamMap k B x.fst * x.snd - hamMap k B x.fst * x.snd = 0
      exact sub_self _
  · ext
    · exact hB.jacobi x.fst y.fst z.fst
    · change
        (hamMap k B x.fst * (hamMap k B y.fst * z.snd - hamMap k B z.fst * y.snd) -
          hamMap k B (B y.fst z.fst) * x.snd) +
        (hamMap k B y.fst * (hamMap k B z.fst * x.snd - hamMap k B x.fst * z.snd) -
          hamMap k B (B z.fst x.fst) * y.snd) +
        (hamMap k B z.fst * (hamMap k B x.fst * y.snd - hamMap k B y.fst * x.snd) -
          hamMap k B (B x.fst y.fst) * z.snd) = 0
      simp only [hamMap_bracket, mul_sub, sub_mul, ← mul_assoc]
      abel
  · ext
    · exact hB.leibniz_right x.fst y.fst z.fst
    · change
        hamMap k B x.fst * (mulMap k B y.fst * z.snd + mulMap k B z.fst * y.snd) -
          hamMap k B (y.fst * z.fst) * x.snd =
        (mulMap k B (B x.fst y.fst) * z.snd +
          mulMap k B z.fst * (hamMap k B x.fst * y.snd - hamMap k B y.fst * x.snd)) +
        (mulMap k B y.fst * (hamMap k B x.fst * z.snd - hamMap k B z.fst * x.snd) +
          mulMap k B (B x.fst z.fst) * y.snd)
      simp only [mul_add, add_mul, mul_sub, ← mul_assoc, hamMap_mulMap, hamMap_mul]
      abel

private noncomputable def foxLiftAlgHom (k : Type*) [Field k] {n : ℕ} (i : Fin n) :
    FreePoissonAlgebra k (Fin n) →ₐ[k] FoxSemiDirect k n :=
  FreePoissonAlgebra.lift (isPoissonBracket_foxSemiDirectBracket k n)
    fun j ↦ ⟨FreePoissonAlgebra.of k j, if j = i then 1 else 0⟩

private noncomputable def foxSemiDirectFstAlgHom (k : Type*) [Field k] (n : ℕ) :
    FoxSemiDirect k n →ₐ[k] FreePoissonAlgebra k (Fin n) where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma foxLiftAlgHom_fst (k : Type*) [Field k] {n : ℕ} (i : Fin n)
    (a : FreePoissonAlgebra k (Fin n)) :
    (foxLiftAlgHom k i a).fst = a := by
  have hcomp : (foxSemiDirectFstAlgHom k n).comp (foxLiftAlgHom k i) =
      AlgHom.id k (FreePoissonAlgebra k (Fin n)) := by
    refine FreePoissonAlgebra.poissonAlgHom_ext (FreePoissonAlgebra.isPoissonBracket_bracket k _)
      (LinearMap.IsPoissonAlgHom.comp
        ((LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ rfl)
        (FreePoissonAlgebra.isPoissonAlgHom_lift _ _))
      (LinearMap.isPoissonAlgHom_id _)
      fun j ↦ by
        simp [foxLiftAlgHom, foxSemiDirectFstAlgHom]
  exact AlgHom.congr_fun hcomp a

/-- The `i`-th Fox derivative `∂(-)/∂x_i : P_n →ₗ[k] P_n^e`, uniquely characterized by
`∂x_j/∂x_i = δ_{i,j}`, `∂(ab)/∂x_i = M_a ∂b/∂x_i + M_b ∂a/∂x_i`, and
`∂[a,b]/∂x_i = H_a ∂b/∂x_i - H_b ∂a/∂x_i`. -/
noncomputable def foxDeriv (k : Type*) [Field k] {n : ℕ} (i : Fin n) :
    FreePoissonAlgebra k (Fin n) →ₗ[k] FreePoissonEnv k n where
  toFun a := (foxLiftAlgHom k i a).snd
  map_add' a b := by
    rw [map_add]
    rfl
  map_smul' r a := by
    rw [map_smul]
    rfl

@[simp]
theorem foxDeriv_of (k : Type*) [Field k] {n : ℕ} (i j : Fin n) :
    foxDeriv k i (FreePoissonAlgebra.of k j) = if j = i then 1 else 0 := by
  change (foxLiftAlgHom k i (FreePoissonAlgebra.of k j)).snd = _
  simp [foxLiftAlgHom]

@[simp]
theorem foxDeriv_algebraMap (k : Type*) [Field k] {n : ℕ} (i : Fin n) (r : k) :
    foxDeriv k i (algebraMap k (FreePoissonAlgebra k (Fin n)) r) = 0 := by
  change (foxLiftAlgHom k i (algebraMap k _ r)).snd = 0
  rw [AlgHom.commutes]
  rfl

theorem foxDeriv_mul (k : Type*) [Field k] {n : ℕ} (i : Fin n)
    (a b : FreePoissonAlgebra k (Fin n)) :
    foxDeriv k i (a * b) =
      mulMap k (FreePoissonAlgebra.bracket k (Fin n)) a * foxDeriv k i b +
        mulMap k (FreePoissonAlgebra.bracket k (Fin n)) b * foxDeriv k i a := by
  change (foxLiftAlgHom k i (a * b)).snd = _
  rw [map_mul]
  change mulMap k _ (foxLiftAlgHom k i a).fst * (foxLiftAlgHom k i b).snd +
    mulMap k _ (foxLiftAlgHom k i b).fst * (foxLiftAlgHom k i a).snd = _
  rw [foxLiftAlgHom_fst, foxLiftAlgHom_fst]
  rfl

theorem foxDeriv_bracket (k : Type*) [Field k] {n : ℕ} (i : Fin n)
    (a b : FreePoissonAlgebra k (Fin n)) :
    foxDeriv k i (FreePoissonAlgebra.bracket k (Fin n) a b) =
      hamMap k (FreePoissonAlgebra.bracket k (Fin n)) a * foxDeriv k i b -
        hamMap k (FreePoissonAlgebra.bracket k (Fin n)) b * foxDeriv k i a := by
  have hhom := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (FreePoissonAlgebra.isPoissonAlgHom_lift (isPoissonBracket_foxSemiDirectBracket k n)
      (fun j ↦ (⟨FreePoissonAlgebra.of k j, if j = i then 1 else 0⟩ : FoxSemiDirect k n)))
  change (FreePoissonAlgebra.lift (isPoissonBracket_foxSemiDirectBracket k n)
    (fun j ↦ (⟨FreePoissonAlgebra.of k j, if j = i then 1 else 0⟩ : FoxSemiDirect k n))
    (FreePoissonAlgebra.bracket k (Fin n) a b)).snd = _
  rw [hhom a b]
  change hamMap k _ (foxLiftAlgHom k i a).fst * (foxLiftAlgHom k i b).snd -
    hamMap k _ (foxLiftAlgHom k i b).fst * (foxLiftAlgHom k i a).snd = _
  rw [foxLiftAlgHom_fst, foxLiftAlgHom_fst]
  rfl

/-- Any element generated by variables other than `x_i` has zero `i`-th Fox derivative. -/
theorem foxDeriv_eq_zero_of_mem_range_map {k : Type*} [Field k] {n : ℕ} (i : Fin n)
    {f : FreePoissonAlgebra k (Fin n)}
    (hf : f ∈ Set.range (FreePoissonAlgebra.map (R := k)
      (Subtype.val : {j : Fin n // j ≠ i} → Fin n))) :
    foxDeriv k i f = 0 := by
  rcases hf with ⟨g, rfl⟩
  induction g using FreePoissonAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, foxDeriv_algebraMap]
  | of j =>
    rw [FreePoissonAlgebra.map_of, foxDeriv_of, ite_eq_right_iff.mpr (fun h ↦ absurd h j.2)]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, add_zero]
  | mul g₁ g₂ ih₁ ih₂ =>
    rw [map_mul, foxDeriv_mul, ih₁, ih₂, mul_zero, mul_zero, add_zero]
  | bracket g₁ g₂ ih₁ ih₂ =>
    have hmap := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (FreePoissonAlgebra.isPoissonAlgHom_map (R := k)
        (Subtype.val : {j : Fin n // j ≠ i} → Fin n))
    rw [hmap, foxDeriv_bracket, ih₁, ih₂, mul_zero, mul_zero, sub_self]

end FoxDerivatives

section IteratedBracketFormula

/-- Left-normed iterated Poisson bracket `[a_1, ..., a_t] = [...[[a_1, a_2], a_3], ..., a_t]` of a
list of elements in `P_n`, equal to `0` on `[]` and `a_1` on `[a_1]`. -/
@[expose] noncomputable def leftBracket (k : Type*) [Field k] {n : ℕ} :
    List (FreePoissonAlgebra k (Fin n)) → FreePoissonAlgebra k (Fin n)
  | [] => 0
  | a :: as => as.foldl (fun u v ↦ FreePoissonAlgebra.bracket k (Fin n) u v) a

@[simp]
theorem leftBracket_nil (k : Type*) [Field k] {n : ℕ} :
    leftBracket k ([] : List (FreePoissonAlgebra k (Fin n))) = 0 := rfl

@[simp]
theorem leftBracket_singleton (k : Type*) [Field k] {n : ℕ}
    (a : FreePoissonAlgebra k (Fin n)) :
    leftBracket k [a] = a := rfl

@[simp]
theorem leftBracket_pair (k : Type*) [Field k] {n : ℕ}
    (a₁ a₂ : FreePoissonAlgebra k (Fin n)) :
    leftBracket k [a₁, a₂] = FreePoissonAlgebra.bracket k (Fin n) a₁ a₂ := rfl

theorem leftBracket_cons_append_singleton (k : Type*) [Field k] {n : ℕ}
    (a : FreePoissonAlgebra k (Fin n)) (as : List (FreePoissonAlgebra k (Fin n)))
    (b : FreePoissonAlgebra k (Fin n)) :
    leftBracket k ((a :: as) ++ [b]) =
      FreePoissonAlgebra.bracket k (Fin n) (leftBracket k (a :: as)) b := by
  simp [leftBracket, List.foldl_append]

theorem leftBracket_map_of (k : Type*) [Field k] {n : ℕ} (xs : List (Fin n)) :
    leftBracket k (xs.map (FreePoissonAlgebra.of k)) = FreePoissonAlgebra.iterBracket xs := by
  cases xs with
  | nil =>
    rw [List.map_nil, leftBracket_nil, FreePoissonAlgebra.iterBracket_nil]
  | cons x xs =>
    induction xs using List.reverseRecOn with
    | nil =>
      rw [List.map_singleton, leftBracket_singleton, FreePoissonAlgebra.iterBracket_singleton]
    | append_singleton ys y ih =>
      have hcons : x :: (ys ++ [y]) = (x :: ys) ++ [y] := rfl
      have hstep :
          leftBracket k (List.map (FreePoissonAlgebra.of k) (x :: ys) ++
            [FreePoissonAlgebra.of k y]) =
          FreePoissonAlgebra.bracket k (Fin n)
            (leftBracket k (List.map (FreePoissonAlgebra.of k) (x :: ys)))
            (FreePoissonAlgebra.of k y) :=
        leftBracket_cons_append_singleton k (FreePoissonAlgebra.of k x)
          (ys.map (FreePoissonAlgebra.of k)) (FreePoissonAlgebra.of k y)
      rw [hcons, List.map_append, List.map_singleton, hstep,
        FreePoissonAlgebra.iterBracket_cons_append_singleton, ih]

/-- The `j`-th summand `(-H_{a_t}) ... (-H_{a_{j+1}}) H_{[a_1, ..., a_{j-1}]} (∂a_j/∂x_r)` in
Lemma 3.3. -/
noncomputable def foxDerivLeftBracketTerm (k : Type*) [Field k] {n : ℕ} (r : Fin n)
    (l : List (FreePoissonAlgebra k (Fin n))) (j : Fin l.length) : FreePoissonEnv k n :=
  let suffixProd := ((l.drop (j + 1)).reverse.map
    fun b ↦ -hamMap k (FreePoissonAlgebra.bracket k (Fin n)) b).prod
  let prefixHam := if (j : ℕ) = 0 then 1
    else hamMap k (FreePoissonAlgebra.bracket k (Fin n)) (leftBracket k (l.take j))
  suffixProd * prefixHam * foxDeriv k r l[j]

/-- The full right-hand sum in Lemma 3.3 for a list `l` of length at least
`2`. -/
noncomputable def foxDerivLeftBracketSum (k : Type*) [Field k] {n : ℕ} (r : Fin n)
    (l : List (FreePoissonAlgebra k (Fin n))) : FreePoissonEnv k n :=
  ∑ j : Fin l.length, foxDerivLeftBracketTerm k r l j

/-- **Lemma 3.3**: for all `a_1, ..., a_t ∈ P_n` with `t ≥ 2`,
`∂[a_1, ..., a_t]/∂x_r = ∑_{1 ≤ j ≤ t} (-H_{a_t}) ... (-H_{a_{j+1}}) H_{[a_1, ..., a_{j-1}]}
(∂a_j/∂x_r)`. -/
theorem foxDeriv_leftBracket (k : Type*) [Field k] {n : ℕ} (r : Fin n)
    (a₁ a₂ : FreePoissonAlgebra k (Fin n)) (as : List (FreePoissonAlgebra k (Fin n))) :
    foxDeriv k r (leftBracket k (a₁ :: a₂ :: as)) =
      foxDerivLeftBracketSum k r (a₁ :: a₂ :: as) := by
  induction as using List.reverseRecOn with
  | nil =>
    rw [leftBracket_pair, foxDeriv_bracket]
    simp [foxDerivLeftBracketSum, foxDerivLeftBracketTerm, Fin.sum_univ_two, sub_eq_add_neg,
      add_comm]
  | append_singleton bs b ih =>
    have hcons : a₁ :: a₂ :: (bs ++ [b]) = (a₁ :: a₂ :: bs) ++ [b] := rfl
    set l := a₁ :: a₂ :: bs
    rw [hcons, leftBracket_cons_append_singleton, foxDeriv_bracket, ih]
    have hlen : (l ++ [b]).length = l.length + 1 := by simp
    have hsum : foxDerivLeftBracketSum k r (l ++ [b]) =
        ∑ j : Fin (l.length + 1), foxDerivLeftBracketTerm k r (l ++ [b]) (j.cast hlen.symm) := by
      unfold foxDerivLeftBracketSum
      refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hsum, Fin.sum_univ_castSucc, foxDerivLeftBracketSum, Finset.mul_sum]
    have hcast : ∀ j : Fin l.length,
        foxDerivLeftBracketTerm k r (l ++ [b]) ((j.castSucc).cast hlen.symm) =
          -hamMap k (FreePoissonAlgebra.bracket k (Fin n)) b *
            foxDerivLeftBracketTerm k r l j := by
      intro j
      dsimp only [foxDerivLeftBracketTerm]
      have hdrop : (l ++ [b]).drop ((j : ℕ) + 1) = l.drop ((j : ℕ) + 1) ++ [b] :=
        List.drop_append_of_le_length (by omega)
      have htake : (l ++ [b]).take (j : ℕ) = l.take (j : ℕ) :=
        List.take_append_of_le_length (by omega)
      simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_castSucc, hdrop, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons, htake,
        List.getElem_append_left j.isLt, mul_assoc]
    have hlast : foxDerivLeftBracketTerm k r (l ++ [b]) ((Fin.last l.length).cast hlen.symm) =
        hamMap k (FreePoissonAlgebra.bracket k (Fin n)) (leftBracket k l) *
          foxDeriv k r b := by
      dsimp only [foxDerivLeftBracketTerm]
      have hne : l.length ≠ 0 := by simp [l]
      have hdrop : (l ++ [b]).drop (l.length + 1) = [] :=
        List.drop_eq_nil_of_le (by simp)
      have htake : (l ++ [b]).take l.length = l :=
        List.take_left
      simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_last, hdrop, List.reverse_nil,
        List.map_nil, List.prod_nil, hne, ↓reduceIte, htake,
        List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton, one_mul]
    simp_rw [hcast]
    rw [hlast, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
    rfl

/-- Specialization of Lemma 3.3 to left-normed iterated generator brackets `iterBracket`. -/
theorem foxDeriv_iterBracket (k : Type*) [Field k] {n : ℕ} (r x y : Fin n) (xs : List (Fin n)) :
    foxDeriv k r (FreePoissonAlgebra.iterBracket (x :: y :: xs)) =
      foxDerivLeftBracketSum k r ((x :: y :: xs).map (FreePoissonAlgebra.of k)) := by
  rw [← leftBracket_map_of]
  exact foxDeriv_leftBracket k r (FreePoissonAlgebra.of k x) (FreePoissonAlgebra.of k y)
    (xs.map (FreePoissonAlgebra.of k))

end IteratedBracketFormula

section JacobianAndChainRule

private lemma matrix_map_algHom_mul {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {m n p : Type*} [Fintype n]
    (f : R →ₐ[k] S) (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma det_matrix_map_ringHom {R S : Type*} [CommRing R] [CommRing S]
    {n : Type*} [DecidableEq n] [Fintype n] (f : R →+* S) (M : Matrix n n R) :
    (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

private lemma det_matrix_map_algHom {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {n : Type*} [DecidableEq n] [Fintype n]
    (f : R →ₐ[k] S) (M : Matrix n n R) :
    (M.map f).det = f M.det :=
  (RingHom.map_det f.toRingHom M).symm

/-- The Jacobian matrix `J(φ) = (π_n^e(∂φ(x_i)/∂x_j))_{n × n} ∈ M_{n × n}(C_n^e)` of an
endomorphism `φ : P_n →ₐ[k] P_n`. -/
@[expose] noncomputable def jacobianMatrix {k : Type*} [Field k] {n : ℕ}
    (φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)) :
    Matrix (Fin n) (Fin n) (PolyEnv k n) :=
  Matrix.of fun i j ↦
    abelianizeEnv k n (foxDeriv k j (φ (FreePoissonAlgebra.of k i)))

theorem jacobianMatrix_apply {k : Type*} [Field k] {n : ℕ}
    (φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)) (i j : Fin n) :
    jacobianMatrix φ i j =
      abelianizeEnv k n (foxDeriv k j (φ (FreePoissonAlgebra.of k i))) := rfl

theorem jacobianMatrix_id (k : Type*) [Field k] (n : ℕ) :
    jacobianMatrix (AlgHom.id k (FreePoissonAlgebra k (Fin n))) = 1 := by
  ext i j
  simp only [jacobianMatrix_apply, AlgHom.id_apply, foxDeriv_of, Matrix.one_apply]
  split_ifs with hij <;> simp

/-- Chain rule for Fox derivatives: for any Poisson endomorphism `φ` of `P_n` and `f ∈ P_n`,
`∂φ(f)/∂x_j = ∑_t φ^e(∂f/∂x_t) * ∂φ(x_t)/∂x_j`. -/
theorem foxDeriv_comp {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (j : Fin n) (f : FreePoissonAlgebra k (Fin n)) :
    foxDeriv k j (φ f) =
      ∑ t : Fin n, envMapOfPoissonHom hφ (foxDeriv k t f) *
        foxDeriv k j (φ (FreePoissonAlgebra.of k t)) := by
  induction f using FreePoissonAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, foxDeriv_algebraMap]
    simp
  | of i =>
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | mul f₁ f₂ ih₁ ih₂ =>
    rw [map_mul, foxDeriv_mul, ih₁, ih₂]
    simp only [foxDeriv_mul, map_add, map_mul, envMapOfPoissonHom_mulMap, add_mul, mul_assoc,
      Finset.mul_sum, Finset.sum_add_distrib]
  | bracket f₁ f₂ ih₁ ih₂ =>
    have hφ' := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hφ
    rw [hφ' f₁ f₂, foxDeriv_bracket, ih₁, ih₂]
    simp only [foxDeriv_bracket, map_sub, map_mul, envMapOfPoissonHom_hamMap, sub_mul, mul_assoc,
      Finset.mul_sum, Finset.sum_sub_distrib]

/-- **Lemma 3.4** (`\label{chain-rule}`, composition): for Poisson endomorphisms `φ, ψ` of `P_n`,
`J(φ ∘ ψ) = overline(φ)^e(J(ψ)) * J(φ)`. -/
theorem jacobianMatrix_comp {k : Type*} [Field k] {n : ℕ}
    {φ ψ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ) :
    jacobianMatrix (φ.comp ψ) =
      (jacobianMatrix ψ).map (polyEnvMapOfAlgHom (inducedPolyAlgHom φ)) *
        jacobianMatrix φ := by
  ext i j
  simp only [jacobianMatrix_apply, AlgHom.comp_apply, foxDeriv_comp hφ j (ψ _), map_sum, map_mul,
    Matrix.mul_apply, Matrix.map_apply, polyEnvMapOfAlgHom_abelianizeEnv hφ]

private lemma isPoissonAlgHom_algEquiv_symm {k : Type*} [Field k] {n : ℕ}
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.symm.toAlgHom := by
  have hψ' := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hψ
  rw [LinearMap.isPoissonAlgHom_iff]
  intro a b
  apply ψ.injective
  have h1 := hψ' (ψ.symm a) (ψ.symm b)
  simp only [AlgEquiv.coe_toAlgHom, ψ.apply_symm_apply] at h1 ⊢
  exact h1.symm

/-- **Lemma 3.4** (`\label{chain-rule}`, right inverse): for any Poisson automorphism `ψ` of `P_n`,
`J(ψ) * overline(ψ)^e(J(ψ⁻¹)) = 1`. -/
theorem jacobianMatrix_mul_map_symm {k : Type*} [Field k] {n : ℕ}
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    jacobianMatrix ψ.toAlgHom *
      (jacobianMatrix ψ.symm.toAlgHom).map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) =
      1 := by
  have hcomp1 : ψ.symm.toAlgHom.comp ψ.toAlgHom =
      AlgHom.id k (FreePoissonAlgebra k (Fin n)) := by
    ext a; simp
  have h1 := jacobianMatrix_comp (ψ := ψ.toAlgHom) (isPoissonAlgHom_algEquiv_symm hψ)
  rw [hcomp1, jacobianMatrix_id] at h1
  have h2 := congrArg
    (fun M : Matrix (Fin n) (Fin n) (PolyEnv k n) ↦
      M.map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom))) h1
  have hmap_id : (1 : Matrix (Fin n) (Fin n) (PolyEnv k n)).map
      (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  have hcomp2 : (inducedPolyAlgHom ψ.toAlgHom).comp (inducedPolyAlgHom ψ.symm.toAlgHom) =
      AlgHom.id k (MvPolynomial (Fin n) k) := by
    rw [← inducedPolyAlgHom_comp hψ]
    have halg : ψ.toAlgHom.comp ψ.symm.toAlgHom =
        AlgHom.id k (FreePoissonAlgebra k (Fin n)) := by
      ext a; simp
    rw [halg, inducedPolyAlgHom_id]
  rw [hmap_id, matrix_map_algHom_mul (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)),
    Matrix.map_map] at h2
  have hmap_simp : (jacobianMatrix ψ.toAlgHom).map
      ((polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) ∘
        (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.symm.toAlgHom))) =
      jacobianMatrix ψ.toAlgHom := by
    have hfun : (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom) : PolyEnv k n → PolyEnv k n) ∘
        polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.symm.toAlgHom) = id := by
      funext u
      change ((polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)).comp
        (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.symm.toAlgHom))) u = u
      rw [← polyEnvMapOfAlgHom_comp, hcomp2, polyEnvMapOfAlgHom_id, AlgHom.id_apply]
    rw [hfun]
    ext i j; simp
  rw [hmap_simp] at h2
  exact h2.symm

/-- **Lemma 3.4** (`\label{chain-rule}`, left inverse): for any Poisson automorphism `ψ` of `P_n`,
`overline(ψ)^e(J(ψ⁻¹)) * J(ψ) = 1`. -/
theorem map_symm_mul_jacobianMatrix {k : Type*} [Field k] {n : ℕ}
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    (jacobianMatrix ψ.symm.toAlgHom).map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) *
      jacobianMatrix ψ.toAlgHom = 1 := by
  have hcomp : ψ.toAlgHom.comp ψ.symm.toAlgHom =
      AlgHom.id k (FreePoissonAlgebra k (Fin n)) := by
    ext a; simp
  have h := jacobianMatrix_comp (ψ := ψ.symm.toAlgHom) hψ
  rw [hcomp, jacobianMatrix_id] at h
  exact h.symm

/-- For every Poisson automorphism `ψ` of `P_n`, its Jacobian matrix `J(ψ)` is invertible in
`M_{n × n}(C_n^e)`. -/
theorem isUnit_jacobianMatrix {k : Type*} [Field k] {n : ℕ}
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    IsUnit (jacobianMatrix ψ.toAlgHom) :=
  ⟨⟨jacobianMatrix ψ.toAlgHom,
      (jacobianMatrix ψ.symm.toAlgHom).map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)),
      jacobianMatrix_mul_map_symm hψ,
      map_symm_mul_jacobianMatrix hψ⟩, rfl⟩

/-- **Lemma 3.5** (`\label{app-chain-rule}`, matrix conjugation): if `φ` is a Poisson
endomorphism of `P_n` with `overline(φ) = id`, then for every Poisson automorphism `ψ` of `P_n`,
`J(ψ φ ψ⁻¹) = overline(ψ)^e(J(ψ⁻¹)) * overline(ψ)^e(J(φ)) * J(ψ)`. -/
theorem jacobianMatrix_conj_eq {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (hbar : inducedPolyAlgHom φ = AlgHom.id k (MvPolynomial (Fin n) k))
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    jacobianMatrix (ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom)) =
      (jacobianMatrix ψ.symm.toAlgHom).map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) *
        (jacobianMatrix φ).map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) *
        jacobianMatrix ψ.toAlgHom := by
  rw [jacobianMatrix_comp (ψ := φ.comp ψ.symm.toAlgHom) hψ,
    jacobianMatrix_comp (ψ := ψ.symm.toAlgHom) hφ, hbar, polyEnvMapOfAlgHom_id]
  have hmap_id : (jacobianMatrix ψ.symm.toAlgHom).map (AlgHom.id k (PolyEnv k n)) =
      jacobianMatrix ψ.symm.toAlgHom := by
    ext i j; simp
  rw [hmap_id, matrix_map_algHom_mul (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom))]

/-- Left-multiplied form of Lemma 3.5:
`J(ψ) * J(ψ φ ψ⁻¹) = overline(ψ)^e(J(φ)) * J(ψ)`. -/
theorem jacobianMatrix_mul_conj {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (hbar : inducedPolyAlgHom φ = AlgHom.id k (MvPolynomial (Fin n) k))
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    jacobianMatrix ψ.toAlgHom * jacobianMatrix (ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom)) =
      (jacobianMatrix φ).map (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)) *
        jacobianMatrix ψ.toAlgHom := by
  rw [jacobianMatrix_conj_eq hφ hbar hψ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    jacobianMatrix_mul_map_symm hψ, Matrix.one_mul]

/-- **Lemma 3.5** (`\label{app-chain-rule}`, determinant): if `φ` is a Poisson endomorphism of
`P_n` with `overline(φ) = id`, then for every Poisson automorphism `ψ` of `P_n`,
`|J(ψ φ ψ⁻¹)| = overline(ψ)^e(|J(φ)|)`. -/
theorem det_jacobianMatrix_conj {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (hbar : inducedPolyAlgHom φ = AlgHom.id k (MvPolynomial (Fin n) k))
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    (jacobianMatrix (ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom))).det =
      polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom) (jacobianMatrix φ).det := by
  let f : PolyEnv k n →+* PolyEnv k n :=
    (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom)).toRingHom
  have hdet_inv :
      ((jacobianMatrix ψ.symm.toAlgHom).map f).det * (jacobianMatrix ψ.toAlgHom).det = 1 := by
    rw [← Matrix.det_mul]
    have hmul : (jacobianMatrix ψ.symm.toAlgHom).map f * jacobianMatrix ψ.toAlgHom = 1 :=
      map_symm_mul_jacobianMatrix hψ
    rw [hmul, Matrix.det_one]
  calc (jacobianMatrix (ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom))).det
      = ((jacobianMatrix ψ.symm.toAlgHom).map f * (jacobianMatrix φ).map f *
          jacobianMatrix ψ.toAlgHom).det := by
        rw [jacobianMatrix_conj_eq hφ hbar hψ]
        rfl
    _ = ((jacobianMatrix ψ.symm.toAlgHom).map f).det * ((jacobianMatrix φ).map f).det *
          (jacobianMatrix ψ.toAlgHom).det := by
        rw [Matrix.det_mul ((jacobianMatrix ψ.symm.toAlgHom).map f * (jacobianMatrix φ).map f)
            (jacobianMatrix ψ.toAlgHom),
          Matrix.det_mul ((jacobianMatrix ψ.symm.toAlgHom).map f) ((jacobianMatrix φ).map f)]
    _ = (((jacobianMatrix ψ.symm.toAlgHom).map f).det * (jacobianMatrix ψ.toAlgHom).det) *
          ((jacobianMatrix φ).map f).det := by
        ring
    _ = polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom) (jacobianMatrix φ).det := by
        rw [hdet_inv, one_mul, det_matrix_map_ringHom f (jacobianMatrix φ)]
        rfl

end JacobianAndChainRule

section ReductionEtaAndThreeVariables

/-- The single-generator free Poisson algebra `P{x_3}` generated by `x_3`. -/
abbrev FreePoissonOne (k : Type*) [Field k] : Type _ :=
  FreePoissonAlgebra k Unit

/-- The universal enveloping algebra `P{x_3}^e` of `P{x_3}`. -/
abbrev FreePoissonOneEnv (k : Type*) [Field k] : Type _ :=
  EnvelopingAlgebra k (FreePoissonAlgebra.bracket k Unit)

/-- Since `P{x_3}` has trivial Poisson bracket, `P{x_3}^e` is commutative. -/
@[instance_reducible]
noncomputable scoped instance instCommRingFreePoissonOneEnv (k : Type*) [Field k] :
    CommRing (FreePoissonOneEnv k) :=
  { (inferInstance : Ring (FreePoissonOneEnv k)) with
    mul_comm := fun a b ↦
      (freePoissonOneEquiv k).injective (by rw [map_mul, map_mul, mul_comm]) }

/-- The Poisson algebra homomorphism `η : C_3 →ₐ[k] P{x_3}` sending `x_1 ↦ 0`, `x_2 ↦ 0`,
and `x_3 ↦ x_3`. -/
noncomputable def etaHom (k : Type*) [Field k] :
    MvPolynomial (Fin 3) k →ₐ[k] FreePoissonOne k :=
  MvPolynomial.aeval ![0, 0, FreePoissonAlgebra.of k ()]

@[simp]
theorem etaHom_X_zero (k : Type*) [Field k] : etaHom k (MvPolynomial.X 0) = 0 := by simp [etaHom]

@[simp]
theorem etaHom_X_one (k : Type*) [Field k] : etaHom k (MvPolynomial.X 1) = 0 := by simp [etaHom]

@[simp]
theorem etaHom_X_two (k : Type*) [Field k] :
    etaHom k (MvPolynomial.X 2) = FreePoissonAlgebra.of k () := by simp [etaHom]

theorem isPoissonAlgHom_etaHom (k : Type*) [Field k] :
    LinearMap.IsPoissonAlgHom
      (0 : MvPolynomial (Fin 3) k →ₗ[k] MvPolynomial (Fin 3) k →ₗ[k] MvPolynomial (Fin 3) k)
      (FreePoissonAlgebra.bracket k Unit)
      (etaHom k) :=
  (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun a b ↦ by
    rw [FreePoissonAlgebra.bracket_eq_zero_of_subsingleton k Unit]; simp

/-- The induced enveloping algebra homomorphism `η^e : C_3^e →ₐ[k] P{x_3}^e`. -/
noncomputable def etaEnv (k : Type*) [Field k] :
    PolyEnv k 3 →ₐ[k] FreePoissonOneEnv k :=
  EnvelopingAlgebra.map (isPoissonAlgHom_etaHom k)

@[simp]
theorem etaEnv_mulMap (k : Type*) [Field k] (p : MvPolynomial (Fin 3) k) :
    etaEnv k (polyMulMap k p) =
      mulMap k (FreePoissonAlgebra.bracket k Unit) (etaHom k p) :=
  map_mulMap (isPoissonAlgHom_etaHom k) p

@[simp]
theorem etaEnv_hamMap (k : Type*) [Field k] (p : MvPolynomial (Fin 3) k) :
    etaEnv k (polyHamMap k p) =
      hamMap k (FreePoissonAlgebra.bracket k Unit) (etaHom k p) :=
  map_hamMap (isPoissonAlgHom_etaHom k) p

private lemma etaEnv_abelianizeEnv_foxDeriv_two_iterBracket (k : Type*) [Field k]
    (x y : Fin 3) (xs : List (Fin 3)) :
    etaEnv k (abelianizeEnv k 3 (foxDeriv k 2 (FreePoissonAlgebra.iterBracket (x :: y :: xs)))) =
      0 := by
  by_cases hxy : x = y
  · subst hxy
    have hzero : FreePoissonAlgebra.iterBracket (R := k) (x :: x :: xs) = 0 := by
      induction xs using List.reverseRecOn with
      | nil =>
        rw [FreePoissonAlgebra.iterBracket_pair,
          (FreePoissonAlgebra.isPoissonBracket_bracket k (Fin 3)).apply_self]
      | append_singleton ys z ih =>
        have hcons : x :: x :: (ys ++ [z]) = (x :: x :: ys) ++ [z] := rfl
        rw [hcons, FreePoissonAlgebra.iterBracket_cons_append_singleton, ih, map_zero,
          LinearMap.zero_apply]
    rw [hzero, map_zero, map_zero, map_zero]
  · rw [foxDeriv_iterBracket]
    simp only [foxDerivLeftBracketSum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rcases j with ⟨_ | _ | m, hj⟩
    · simp only [foxDerivLeftBracketTerm, Fin.getElem_fin, List.map_cons, List.drop_succ_cons,
        List.drop_zero, List.getElem_cons_zero]
      rw [map_mul, map_mul, map_mul, map_mul]
      by_cases hy2 : y = 2
      · have hx2 : x ≠ 2 := fun h ↦ hxy (h.trans hy2.symm)
        have hdx : foxDeriv k 2 (FreePoissonAlgebra.of k x) = 0 := by
          rw [foxDeriv_of, ite_eq_right_iff.mpr (fun h ↦ absurd h hx2)]
        rw [hdx, map_zero, map_zero, mul_zero]
      · have hy0 : etaHom k (FreePoissonAlgebra.abelianize (FreePoissonAlgebra.of k y)) = 0 := by
          rw [FreePoissonAlgebra.abelianize_of]
          fin_cases y
          · exact etaHom_X_zero k
          · exact etaHom_X_one k
          · exact absurd rfl hy2
        have hsuf : etaEnv k (abelianizeEnv k 3
            ((((FreePoissonAlgebra.of k y :: xs.map (FreePoissonAlgebra.of k)).reverse.map
              (fun b ↦ -hamMap k (FreePoissonAlgebra.bracket k (Fin 3)) b)).prod))) =
            0 := by
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
            List.prod_singleton, map_mul, map_mul, map_neg, map_neg, abelianizeEnv_hamMap,
            etaEnv_hamMap, hy0, map_zero, neg_zero, mul_zero]
        rw [hsuf, zero_mul, zero_mul]
    · simp only [foxDerivLeftBracketTerm, Fin.getElem_fin, List.map_cons, List.take_succ_cons,
        List.take_zero, List.getElem_cons_succ, List.getElem_cons_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.add_one_ne_zero 0))]
      rw [map_mul, map_mul, map_mul, map_mul]
      by_cases hx2 : x = 2
      · have hy2 : y ≠ 2 := fun h ↦ hxy (hx2.trans h.symm)
        have hdy : foxDeriv k 2 (FreePoissonAlgebra.of k y) = 0 := by
          rw [foxDeriv_of, ite_eq_right_iff.mpr (fun h ↦ absurd h hy2)]
        rw [hdy, map_zero, map_zero, mul_zero]
      · have hx0 : etaHom k (FreePoissonAlgebra.abelianize (FreePoissonAlgebra.of k x)) = 0 := by
          rw [FreePoissonAlgebra.abelianize_of]
          fin_cases x
          · exact etaHom_X_zero k
          · exact etaHom_X_one k
          · exact absurd rfl hx2
        rw [leftBracket_singleton, abelianizeEnv_hamMap, etaEnv_hamMap, hx0, map_zero,
          mul_zero, zero_mul]
    · dsimp only [foxDerivLeftBracketTerm]
      rw [map_mul, map_mul, map_mul, map_mul]
      have htake_eq : ((x :: y :: xs).map (FreePoissonAlgebra.of k)).take (m + 2) =
          ((x :: y :: xs).take (m + 2)).map (FreePoissonAlgebra.of k) := List.map_take.symm
      have hab0 : FreePoissonAlgebra.abelianize
          (leftBracket k (((x :: y :: xs).map (FreePoissonAlgebra.of k)).take (m + 2))) = 0 := by
        rw [htake_eq, List.take_succ_cons, List.take_succ_cons, leftBracket_map_of]
        exact FreePoissonAlgebra.abelianize_iterBracket_cons_cons x y (xs.take m)
      have hne : m + 1 + 1 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), abelianizeEnv_hamMap, etaEnv_hamMap, hab0,
        map_zero, map_zero, mul_zero, zero_mul]

/-- **Lemma 3.6**: for every `f ∈ ker(π_3)`,
`η^e(π_3^e(∂f/∂x_3)) = 0`. -/
theorem etaEnv_abelianizeEnv_foxDeriv_two_eq_zero (k : Type*) [Field k]
    {f : FreePoissonAlgebra k (Fin 3)}
    (hf : f ∈ RingHom.ker (FreePoissonAlgebra.abelianize (R := k) (X := Fin 3))) :
    etaEnv k (abelianizeEnv k 3 (foxDeriv k 2 f)) = 0 := by
  rw [FreePoissonAlgebra.ker_abelianize_eq_span_iterBracket] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨x, y, xs, rfl⟩
    exact etaEnv_abelianizeEnv_foxDeriv_two_iterBracket k x y xs
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  | smul c f hf_mem ih =>
    rw [smul_eq_mul, foxDeriv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, ih,
      mul_zero, zero_add]
    have hf_ker : f ∈ RingHom.ker (FreePoissonAlgebra.abelianize (R := k) (X := Fin 3)) := by
      rw [FreePoissonAlgebra.ker_abelianize_eq_span_iterBracket]; exact hf_mem
    rw [RingHom.mem_ker] at hf_ker; simp [hf_ker]

/-- The elementary Poisson endomorphism `σ(i, α, f)` of `P_n` sending `x_i ↦ α x_i + f` and
fixing `x_j` for `j ≠ i`. -/
noncomputable def elemPoissonHom {k : Type*} [Field k] {n : ℕ}
    (i : Fin n) (α : k) (f : FreePoissonAlgebra k (Fin n)) :
    FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n) :=
  FreePoissonAlgebra.lift (FreePoissonAlgebra.isPoissonBracket_bracket k (Fin n))
    fun j ↦ if j = i then α • FreePoissonAlgebra.of k i + f else FreePoissonAlgebra.of k j

@[simp]
theorem elemPoissonHom_of {k : Type*} [Field k] {n : ℕ}
    (i : Fin n) (α : k) (f : FreePoissonAlgebra k (Fin n)) (j : Fin n) :
    elemPoissonHom i α f (FreePoissonAlgebra.of k j) =
      if j = i then α • FreePoissonAlgebra.of k i + f else FreePoissonAlgebra.of k j :=
  FreePoissonAlgebra.lift_of _ _ j

theorem isPoissonAlgHom_elemPoissonHom {k : Type*} [Field k] {n : ℕ}
    (i : Fin n) (α : k) (f : FreePoissonAlgebra k (Fin n)) :
    LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n))
      (elemPoissonHom i α f) :=
  FreePoissonAlgebra.isPoissonAlgHom_lift _ _

theorem inducedPolyAlgHom_elemPoissonHom_one_of_mem_ker {k : Type*} [Field k] {n : ℕ}
    (i : Fin n) {f : FreePoissonAlgebra k (Fin n)}
    (hf : f ∈ RingHom.ker (FreePoissonAlgebra.abelianize (R := k) (X := Fin n))) :
    inducedPolyAlgHom (elemPoissonHom i 1 f) = AlgHom.id k (MvPolynomial (Fin n) k) := by
  rw [RingHom.mem_ker] at hf
  apply MvPolynomial.algHom_ext
  intro j
  simp only [inducedPolyAlgHom_X, elemPoissonHom, FreePoissonAlgebra.lift_of, AlgHom.id_apply]
  split_ifs with hji
  · subst hji; simp [hf]
  · simp

/-- For `φ = σ(i, 1, f)` on `P_3` where `f` does not involve `x_i`, the Jacobian determinant
`|J(φ)|` equals `1`. -/
theorem det_jacobianMatrix_elemPoissonHom_one {k : Type*} [Field k]
    (i : Fin 3) {f : FreePoissonAlgebra k (Fin 3)}
    (hf : f ∈ Set.range (FreePoissonAlgebra.map (R := k)
      (Subtype.val : {j : Fin 3 // j ≠ i} → Fin 3))) :
    (jacobianMatrix (elemPoissonHom i 1 f)).det = 1 := by
  have hfi : foxDeriv k i f = 0 := foxDeriv_eq_zero_of_mem_range_map i hf
  have hentry : ∀ p q : Fin 3,
      jacobianMatrix (elemPoissonHom i 1 f) p q =
        if p = i then (if q = i then 1 else abelianizeEnv k 3 (foxDeriv k q f))
        else (if p = q then 1 else 0) := by
    intro p q
    simp only [jacobianMatrix_apply, elemPoissonHom, FreePoissonAlgebra.lift_of]
    split_ifs with hpi hqi hpq
    · subst hpi; subst hqi; simp [hfi]
    · subst hpi; simp [Ne.symm hqi]
    · subst hpq; simp
    · simp [hpq]
  simp only [Matrix.det_fin_three, hentry]
  fin_cases i <;> simp

/-- The top-left `2 × 2` Jacobian submatrix `J_2(φ)` for an endomorphism `φ` of `P_3`. -/
@[expose] noncomputable def jacobianMatrix2 {k : Type*} [Field k]
    (φ : FreePoissonAlgebra k (Fin 3) →ₐ[k] FreePoissonAlgebra k (Fin 3)) :
    Matrix (Fin 2) (Fin 2) (PolyEnv k 3) :=
  Matrix.of fun i j ↦
    abelianizeEnv k 3 (foxDeriv k j.castSucc (φ (FreePoissonAlgebra.of k i.castSucc)))

private lemma inducedPolyAlgHom_conj_eq_id {k : Type*} [Field k] {n : ℕ}
    {φ : FreePoissonAlgebra k (Fin n) →ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) φ)
    (hbar : inducedPolyAlgHom φ = AlgHom.id k (MvPolynomial (Fin n) k))
    {ψ : FreePoissonAlgebra k (Fin n) ≃ₐ[k] FreePoissonAlgebra k (Fin n)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) ψ.toAlgHom) :
    inducedPolyAlgHom (ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom)) =
      AlgHom.id k (MvPolynomial (Fin n) k) := by
  have hψinv : (inducedPolyAlgHom ψ.toAlgHom).comp (inducedPolyAlgHom ψ.symm.toAlgHom) =
      AlgHom.id k (MvPolynomial (Fin n) k) := by
    rw [← inducedPolyAlgHom_comp hψ]
    have hid : ψ.toAlgHom.comp ψ.symm.toAlgHom = AlgHom.id k (FreePoissonAlgebra k (Fin n)) := by
      ext a; simp
    rw [hid, inducedPolyAlgHom_id]
  have hψ_ab : ∀ a : FreePoissonAlgebra k (Fin n),
      FreePoissonAlgebra.abelianize (ψ.toAlgHom a) =
        inducedPolyAlgHom ψ.toAlgHom (FreePoissonAlgebra.abelianize a) :=
    fun a ↦ (inducedPolyAlgHom_abelianize hψ a).symm
  apply MvPolynomial.algHom_ext
  intro i
  simp only [inducedPolyAlgHom_X, AlgHom.comp_apply, AlgHom.id_apply]
  rw [hψ_ab, ← inducedPolyAlgHom_abelianize hφ, hbar, AlgHom.id_apply, ← inducedPolyAlgHom_X]
  exact AlgHom.congr_fun hψinv (MvPolynomial.X i)

/-- For any endomorphism `γ` of `P_3` with `overline(γ) = id`, the third column of
`η^e(J(γ))` is `(0, 0, 1)ᵀ`. -/
theorem etaEnv_jacobianMatrix_col_two {k : Type*} [Field k]
    {γ : FreePoissonAlgebra k (Fin 3) →ₐ[k] FreePoissonAlgebra k (Fin 3)}
    (hbar : inducedPolyAlgHom γ = AlgHom.id k (MvPolynomial (Fin 3) k)) (p : Fin 3) :
    ((jacobianMatrix γ).map (etaEnv k)) p 2 = if p = 2 then 1 else 0 := by
  have hker : γ (FreePoissonAlgebra.of k p) - FreePoissonAlgebra.of k p ∈
      RingHom.ker (FreePoissonAlgebra.abelianize (R := k) (X := Fin 3)) := by
    rw [RingHom.mem_ker, map_sub, ← inducedPolyAlgHom_X, hbar]; simp
  have hzero := etaEnv_abelianizeEnv_foxDeriv_two_eq_zero k hker
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at hzero
  simp only [Matrix.map_apply, jacobianMatrix_apply, hzero, foxDeriv_of]
  split_ifs with hp2 <;> simp

/-- **Lemma 3.7** (`\label{etajvar-rough}`, block structure): for all `φ, ψ ∈ Aut(P_3)`
satisfying `overline(φ) = id`, the matrix `η^e(J(ψ φ ψ⁻¹))` has third column `(0, 0, 1)ᵀ` and
top-left `2 × 2` block `(jacobianMatrix2 (ψ φ ψ⁻¹)).map (etaEnv k)`. -/
theorem etaEnv_jacobianMatrix_conj_eq_block {k : Type*} [Field k]
    {φ : FreePoissonAlgebra k (Fin 3) →ₐ[k] FreePoissonAlgebra k (Fin 3)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin 3))
      (FreePoissonAlgebra.bracket k (Fin 3)) φ)
    (hbar : inducedPolyAlgHom φ = AlgHom.id k (MvPolynomial (Fin 3) k))
    (ψ : FreePoissonAlgebra k (Fin 3) ≃ₐ[k] FreePoissonAlgebra k (Fin 3))
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin 3))
      (FreePoissonAlgebra.bracket k (Fin 3)) ψ.toAlgHom) :
    let γ := ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom)
    let A := (jacobianMatrix2 γ).map (etaEnv k)
    let c0 := ((jacobianMatrix γ).map (etaEnv k)) 2 0
    let c1 := ((jacobianMatrix γ).map (etaEnv k)) 2 1
    (jacobianMatrix γ).map (etaEnv k) =
      Matrix.of fun p q ↦ match p, q with
        | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 0, 2 => 0
        | 1, 0 => A 1 0 | 1, 1 => A 1 1 | 1, 2 => 0
        | 2, 0 => c0    | 2, 1 => c1    | 2, 2 => 1 := by
  intro γ A c0 c1
  have hcol := etaEnv_jacobianMatrix_col_two (inducedPolyAlgHom_conj_eq_id hφ hbar hψ)
  ext p q
  fin_cases p <;> fin_cases q <;> first | rfl | simpa using hcol 0 | simpa using hcol 1 |
    simpa using hcol 2

/-- **Lemma 3.7** (`\label{etajvar-rough}`, `2 × 2` determinant): for all `φ, ψ ∈ Aut(P_3)`
satisfying `overline(φ) = id`, the top-left `2 × 2` determinant of `η^e(J(ψ φ ψ⁻¹))` equals
`η^e(overline(ψ)^e(|J(φ)|))`. -/
theorem det_etaEnv_jacobianMatrix2_conj {k : Type*} [Field k]
    {φ : FreePoissonAlgebra k (Fin 3) →ₐ[k] FreePoissonAlgebra k (Fin 3)}
    (hφ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin 3))
      (FreePoissonAlgebra.bracket k (Fin 3)) φ)
    (hbar : inducedPolyAlgHom φ = AlgHom.id k (MvPolynomial (Fin 3) k))
    {ψ : FreePoissonAlgebra k (Fin 3) ≃ₐ[k] FreePoissonAlgebra k (Fin 3)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin 3))
      (FreePoissonAlgebra.bracket k (Fin 3)) ψ.toAlgHom) :
    ((jacobianMatrix2 (ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom))).map (etaEnv k)).det =
      etaEnv k (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgHom) (jacobianMatrix φ).det) := by
  set γ := ψ.toAlgHom.comp (φ.comp ψ.symm.toAlgHom)
  have hcol := etaEnv_jacobianMatrix_col_two (inducedPolyAlgHom_conj_eq_id hφ hbar hψ)
  have h02 : ((jacobianMatrix γ).map (etaEnv k)) 0 2 = 0 := by simpa using hcol 0
  have h12 : ((jacobianMatrix γ).map (etaEnv k)) 1 2 = 0 := by simpa using hcol 1
  have h22 : ((jacobianMatrix γ).map (etaEnv k)) 2 2 = 1 := by simpa using hcol 2
  have hdet32 : ((jacobianMatrix γ).map (etaEnv k)).det =
      ((jacobianMatrix2 γ).map (etaEnv k)).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two, h02, h12, h22]
    simp only [Matrix.map_apply, jacobianMatrix2, jacobianMatrix_apply, Matrix.of_apply,
      Fin.castSucc_zero, Fin.castSucc_one]
    ring
  rw [← hdet32, det_matrix_map_algHom (etaEnv k) (jacobianMatrix γ),
    det_jacobianMatrix_conj hφ hbar hψ]

/-- **Lemma 3.7** (`\label{etajvar-rough}`, elementary consequence): if `φ = σ(i, 1, f)` with
`f ∈ ker(π_3)` not involving `x_i`, then the top-left `2 × 2` determinant of
`η^e(J(ψ φ ψ⁻¹))` equals `1`. -/
theorem det_etaEnv_jacobianMatrix2_conj_elem {k : Type*} [Field k]
    (i : Fin 3) {f : FreePoissonAlgebra k (Fin 3)}
    (hf_ker : f ∈ RingHom.ker (FreePoissonAlgebra.abelianize (R := k) (X := Fin 3)))
    (hf_indep : f ∈ Set.range (FreePoissonAlgebra.map (R := k)
      (Subtype.val : {j : Fin 3 // j ≠ i} → Fin 3)))
    {ψ : FreePoissonAlgebra k (Fin 3) ≃ₐ[k] FreePoissonAlgebra k (Fin 3)}
    (hψ : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k (Fin 3))
      (FreePoissonAlgebra.bracket k (Fin 3)) ψ.toAlgHom) :
    ((jacobianMatrix2 (ψ.toAlgHom.comp ((elemPoissonHom i 1 f).comp ψ.symm.toAlgHom))).map
        (etaEnv k)).det = 1 := by
  have hdet := det_etaEnv_jacobianMatrix2_conj
    (isPoissonAlgHom_elemPoissonHom i 1 f)
    (inducedPolyAlgHom_elemPoissonHom_one_of_mem_ker i hf_ker)
    hψ
  rw [hdet, det_jacobianMatrix_elemPoissonHom_one i hf_indep, map_one, map_one]

end ReductionEtaAndThreeVariables

end Papers.arxiv_2407_04919
