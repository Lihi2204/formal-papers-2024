module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.Models
public import Papers.arxiv_2410_07957.LieClassification3Full
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Poisson $2$-Cocycles and Automorphism Orbits over $\mathcal{A}_{27}$–$\mathcal{A}_{29}$

This module formalizes the non-nilpotent commutative associative branches $\mathcal{A}_{27}$,
$\mathcal{A}_{28}$, and $\mathcal{A}_{29}$ (`baseIndex ∈ {26, 27, 28}`, covering all models
$\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,70}$) of the classification of four-dimensional
complex Poisson algebras from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a27_iff`,
  `Papers.«arxiv-2410.07957».exists_autA27_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a27`,
  `Papers.«arxiv-2410.07957».p4_62_equiv_iff`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a27`: cocycles, automorphisms,
  three-dimensional Lie subalgebra bridge, parameter criterion
  $(\alpha - \beta)(\alpha \beta - 1) = 0$ for $\mathcal{P}_{4,62}^\alpha$, and classification
  ($\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,66}$) over $\mathcal{A}_{27}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a28_iff`,
  `Papers.«arxiv-2410.07957».exists_autA28_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a28`,
  `Papers.«arxiv-2410.07957».p4_67_equiv_iff`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a28`: cocycles, automorphisms,
  parameter criterion $\alpha^2 = \beta^2$ for $\mathcal{P}_{4,67}^\alpha$, and classification
  over $\mathcal{A}_{28}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a29_iff`,
  `Papers.«arxiv-2410.07957».exists_autA29_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a29`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a29`: cocycles, automorphisms, and
  three-orbit classification ($\mathcal{P}_{4,68}$–$\mathcal{P}_{4,70}$) over $\mathcal{A}_{29}$.

## Source correspondence

* Section 4, cases $(\mathcal{P}, \cdot) = \mathcal{A}_{27}, \mathcal{A}_{28}, \mathcal{A}_{29}$
  (lines 2538–2656 of `Poisson_algebras.tex`), proving the $\mathcal{A}_{27}$–$\mathcal{A}_{29}$
  part of Theorem 3.2 (`\label{main}`, lines 740–793, 827–831).

## Formalization notes

None in the $\mathcal{A}_{27}$–$\mathcal{A}_{29}$ branches.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### 0. Idempotent & $3 \times 3$ matrix inverse helpers -/

private lemma cocycle_idempotent_left {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [SMulCommClass ℂ P P] [IsScalarTower ℂ P P] {θ : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hθ : IsPoissonCocycle ℂ θ) {u : P} (hu : u * u = u) (z : P) : θ u z = 0 := by
  have hl := hθ.leibniz_eq u u z
  rw [hu, mul_comm (θ u z) u] at hl
  have h2 : u * θ u z + u * θ u z = u * θ u z := by
    calc u * θ u z + u * θ u z = (u * u) * θ u z + (u * u) * θ u z := by rw [hu]
      _ = u * (u * θ u z + u * θ u z) := by rw [mul_add, ← mul_assoc u u (θ u z)]
      _ = u * θ u z := by rw [← hl]
  have huθ : u * θ u z = 0 := add_right_cancel (h2.trans (zero_add _).symm)
  rw [hl, huθ, add_zero]

private lemma cocycle_idempotent_right {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [SMulCommClass ℂ P P] [IsScalarTower ℂ P P] {θ : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hθ : IsPoissonCocycle ℂ θ) {u : P} (hu : u * u = u) (z : P) : θ z u = 0 := by
  rw [hθ.skew z u, cocycle_idempotent_left hθ hu z, neg_zero]

private lemma cocycle_idempotent_mul {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [SMulCommClass ℂ P P] [IsScalarTower ℂ P P] {θ : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hθ : IsPoissonCocycle ℂ θ) {u : P} (hu : u * u = u) (x y : P) :
    u * θ x y = θ (u * x) y := by
  have hl := hθ.leibniz_eq u x y
  rw [cocycle_idempotent_left hθ hu y, zero_mul, zero_add] at hl; exact hl.symm

private lemma cocycle_mul_self_right {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [SMulCommClass ℂ P P] [IsScalarTower ℂ P P] {θ : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hθ : IsPoissonCocycle ℂ θ) (x y : P) (hxy : x * x = y) : θ x y = 0 := by
  have hl := hθ.leibniz_eq x x x
  rw [hxy, hθ.map_self x, zero_mul, mul_zero, add_zero] at hl
  rw [hθ.skew x y, hl, neg_zero]

private lemma mat3_inv_coord {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hPQ : P * Q = 1)
    (v₂ v₃ v₄ : ℂ) (i : Fin 3) :
    P i 0 * (Q 0 0 * v₂ + Q 0 1 * v₃ + Q 0 2 * v₄) +
    P i 1 * (Q 1 0 * v₂ + Q 1 1 * v₃ + Q 1 2 * v₄) +
    P i 2 * (Q 2 0 * v₂ + Q 2 1 * v₃ + Q 2 2 * v₄) =
      (if i = 0 then v₂ else if i = 1 then v₃ else v₄) := by
  have entry (j : Fin 3) : P i 0 * Q 0 j + P i 1 * Q 1 j + P i 2 * Q 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, add_assoc] using congrFun (congrFun hPQ i) j
  have e0 := entry 0; have e1 := entry 1; have e2 := entry 2
  simp only [Matrix.one_apply] at e0 e1 e2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceEq, ↓reduceIte] at e0 e1 e2 ⊢
  · linear_combination v₂ * e0 + v₃ * e1 + v₄ * e2
  · linear_combination v₂ * e0 + v₃ * e1 + v₄ * e2
  · linear_combination v₂ * e0 + v₃ * e1 + v₄ * e2

private lemma aut_x₁_eq_one {t : CommAssoc4Tag} (φ : CommAssoc4Vec t ≃ₙₐ[ℂ] CommAssoc4Vec t)
    (hsq : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₁).x₁ = (φ CommAssoc4Vec.e₁).x₁)
    (hne0 : (φ CommAssoc4Vec.e₁).x₁ = 0 → φ CommAssoc4Vec.e₁ = 0) :
    (φ CommAssoc4Vec.e₁).x₁ = 1 := by
  have hx1_sq : (φ CommAssoc4Vec.e₁).x₁ * ((φ CommAssoc4Vec.e₁).x₁ - 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hx1_sq with h0 | h1
  · exact False.elim (one_ne_zero
      (congrArg CommAssoc4Vec.x₁ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp (hne0 h0))))
  · exact sub_eq_zero.mp h1

/-! ### 1. Branch $\mathcal{A}_{27}$ ($e_1^2 = e_1$):
$\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,66}$ via 3D Lie classification -/

/-- Nine-parameter skew-symmetric bilinear map on $\mathcal{A}_{27}$ supported on
$\mathrm{span}(e_2, e_3, e_4)$. -/
def a27Cocycle (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) : A27 →ₗ[ℂ] A27 →ₗ[ℂ] A27 :=
  vec4SkewBilin .a27 0 0 0 ⟨0, α₁, α₄, α₇⟩ ⟨0, α₂, α₅, α₈⟩ ⟨0, α₃, α₆, α₉⟩

private lemma a27_cocycle_vanish {θ : A27 →ₗ[ℂ] A27 →ₗ[ℂ] A27} (hθ : IsPoissonCocycle ℂ θ) :
    (∀ z : A27, θ CommAssoc4Vec.e₁ z = 0) ∧
    (∀ z : A27, θ z CommAssoc4Vec.e₁ = 0) ∧
    (∀ x y : A27, (θ x y).x₁ = 0) := by
  have h1 : (CommAssoc4Vec.e₁ : A27) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have he1L := cocycle_idempotent_left hθ h1; have he1R := cocycle_idempotent_right hθ h1
  have hx1_all : ∀ x y : A27, (θ x y).x₁ = 0 := fun x y ↦ by
    have hm := cocycle_idempotent_mul hθ h1 x y
    have he1x : (CommAssoc4Vec.e₁ : A27) * x = x.x₁ • CommAssoc4Vec.e₁ := by ext <;> simp
    rw [he1x, map_smul, LinearMap.smul_apply, he1L y, smul_zero] at hm
    simpa using congrArg CommAssoc4Vec.x₁ hm
  exact ⟨he1L, he1R, hx1_all⟩

/-- Complete characterization of $Z^2(\mathcal{A}_{27}, \mathcal{A}_{27})$ in terms of the nine
structure constants $\alpha_1, \dots, \alpha_9$ and the three Jacobi equations. -/
theorem mem_poissonTwoCocycles_a27_iff (θ : A27 →ₗ[ℂ] A27 →ₗ[ℂ] A27) :
    θ ∈ poissonTwoCocycles ℂ A27 ↔
      ∃ α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ,
        α₁ * α₈ - α₂ * α₇ + α₄ * α₉ - α₆ * α₇ = 0 ∧
        α₁ * α₆ + α₂ * α₉ - α₃ * α₄ - α₃ * α₈ = 0 ∧
        α₁ * α₅ - α₂ * α₄ - α₅ * α₉ + α₆ * α₈ = 0 ∧
        θ = a27Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    obtain ⟨he1L, _, hx1⟩ := a27_cocycle_vanish hθ
    let b₂₃ := θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃
    let b₂₄ := θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    let b₃₄ := θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    have hθ_eq : θ = a27Cocycle b₂₃.x₂ b₂₄.x₂ b₃₄.x₂ b₂₃.x₃ b₂₄.x₃ b₃₄.x₃
        b₂₃.x₄ b₂₄.x₄ b₃₄.x₄ := by
      conv_lhs => rw [hθ.eq_vec4SkewBilin]; rw [he1L, he1L, he1L]
      have hb23 : b₂₃ = ⟨0, b₂₃.x₂, b₂₃.x₃, b₂₃.x₄⟩ := by ext <;> simp [b₂₃, hx1]
      have hb24 : b₂₄ = ⟨0, b₂₄.x₂, b₂₄.x₃, b₂₄.x₄⟩ := by ext <;> simp [b₂₄, hx1]
      have hb34 : b₃₄ = ⟨0, b₃₄.x₂, b₃₄.x₃, b₃₄.x₄⟩ := by ext <;> simp [b₃₄, hx1]
      change vec4SkewBilin .a27 0 0 0 b₂₃ b₂₄ b₃₄ = _; rw [hb23, hb24, hb34]; rfl
    have hj := hθ.jacobi CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    rw [hθ_eq] at hj
    have hj2 := congrArg CommAssoc4Vec.x₂ hj; have hj3 := congrArg CommAssoc4Vec.x₃ hj
    have hj4 := congrArg CommAssoc4Vec.x₄ hj
    simp only [a27Cocycle, CommAssoc4Vec.add_x₂, CommAssoc4Vec.add_x₃, CommAssoc4Vec.add_x₄,
      CommAssoc4Vec.zero_x₂, CommAssoc4Vec.zero_x₃, CommAssoc4Vec.zero_x₄,
      vec4SkewBilin_e₂_e₃, vec4SkewBilin_e₃_e₄, vec4SkewBilin_x₂, vec4SkewBilin_x₃,
      vec4SkewBilin_x₄, CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃,
      CommAssoc4Vec.e₂_x₄, CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃,
      CommAssoc4Vec.e₃_x₄, CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₃,
      CommAssoc4Vec.e₄_x₄] at hj2 hj3 hj4
    exact ⟨b₂₃.x₂, b₂₄.x₂, b₃₄.x₂, b₂₃.x₃, b₂₄.x₃, b₃₄.x₃, b₂₃.x₄, b₂₄.x₄, b₃₄.x₄,
      by linear_combination hj4, by linear_combination -hj2, by linear_combination hj3, hθ_eq⟩
  · rintro ⟨α₁, α₂, α₃, α₄, α₅, α₆, α₇, α₈, α₉, h1, h2, h3, rfl⟩
    change IsPoissonCocycle ℂ (vec4SkewBilin .a27 0 0 0 _ _ _)
    refine isPoissonCocycle_vec4SkewBilin
      (by ext <;> simp [vec4SkewBilin_right_e₁]) (by ext <;> simp [vec4SkewBilin_right_e₁])
      (by ext <;> simp [vec4SkewBilin_right_e₁])
      (by ext; · simp
          · simp; linear_combination -h2
          · simp; linear_combination h3
          · simp; linear_combination h1)
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{27}$ given by fixing $e_1$
and acting by $A \in \mathrm{GL}_3(\mathbb{C})$ on $\mathrm{span}(e_2, e_3, e_4)$. -/
noncomputable def autA27 (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) : A27 ≃ₙₐ[ℂ] A27 :=
  let M := A.1; let N := (A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℂ).1
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, M 0 0 * x.x₂ + M 0 1 * x.x₃ + M 0 2 * x.x₄,
      M 1 0 * x.x₂ + M 1 1 * x.x₃ + M 1 2 * x.x₄, M 2 0 * x.x₂ + M 2 1 * x.x₃ + M 2 2 * x.x₄⟩)
    (fun y ↦ ⟨y.x₁, N 0 0 * y.x₂ + N 0 1 * y.x₃ + N 0 2 * y.x₄,
      N 1 0 * y.x₂ + N 1 1 * y.x₃ + N 1 2 * y.x₄, N 2 0 * y.x₂ + N 2 1 * y.x₃ + N 2 2 * y.x₄⟩)
    (fun x ↦ CommAssoc4Vec.ext rfl
      (mat3_inv_coord A.inv_mul x.x₂ x.x₃ x.x₄ 0)
      (mat3_inv_coord A.inv_mul x.x₂ x.x₃ x.x₄ 1)
      (mat3_inv_coord A.inv_mul x.x₂ x.x₃ x.x₄ 2))
    (fun y ↦ CommAssoc4Vec.ext rfl
      (mat3_inv_coord A.mul_inv y.x₂ y.x₃ y.x₄ 0)
      (mat3_inv_coord A.mul_inv y.x₂ y.x₃ y.x₄ 1)
      (mat3_inv_coord A.mul_inv y.x₂ y.x₃ y.x₄ 2))
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp)

@[simp] theorem autA27_apply (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (x : A27) :
    autA27 A x = ⟨x.x₁,
      A.1 0 0 * x.x₂ + A.1 0 1 * x.x₃ + A.1 0 2 * x.x₄,
      A.1 1 0 * x.x₂ + A.1 1 1 * x.x₃ + A.1 1 2 * x.x₄,
      A.1 2 0 * x.x₂ + A.1 2 1 * x.x₃ + A.1 2 2 * x.x₄⟩ := by
  simp [autA27, mkNonUnitalAlgEquivOfLinear_apply]

private lemma a27_aut_struct (φ : A27 ≃ₙₐ[ℂ] A27) :
    φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ ∧ (φ CommAssoc4Vec.e₂).x₁ = 0 ∧
    (φ CommAssoc4Vec.e₃).x₁ = 0 ∧ (φ CommAssoc4Vec.e₄).x₁ = 0 := by
  have he1_id : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₁ = φ CommAssoc4Vec.e₁ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he1_1 : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₁).x₁ = (φ CommAssoc4Vec.e₁).x₁ := by
    simpa using congrArg CommAssoc4Vec.x₁ he1_id
  have hx1_one : (φ CommAssoc4Vec.e₁).x₁ = 1 :=
    aut_x₁_eq_one φ he1_1 (fun h0 ↦ by rw [← he1_id]; ext <;> simp [h0])
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by rw [← he1_id]; ext <;> simp [hx1_one]
  have hsq : ∀ u : A27, u * u = 0 → (φ u).x₁ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    exact mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0)
  exact ⟨he1, hsq _ (by ext <;> simp), hsq _ (by ext <;> simp), hsq _ (by ext <;> simp)⟩

/-- Matrix characterization of $\mathrm{Aut}(\mathcal{A}_{27}) \cong \mathrm{GL}_3(\mathbb{C})$. -/
theorem exists_autA27_eq (φ : A27 ≃ₙₐ[ℂ] A27) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) ℂ, φ = autA27 A := by
  obtain ⟨he1, h2, h3, h4⟩ := a27_aut_struct φ
  obtain ⟨he1', h2', h3', h4'⟩ := a27_aut_struct φ.symm
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![(φ CommAssoc4Vec.e₂).x₂, (φ CommAssoc4Vec.e₃).x₂, (φ CommAssoc4Vec.e₄).x₂],
      ![(φ CommAssoc4Vec.e₂).x₃, (φ CommAssoc4Vec.e₃).x₃, (φ CommAssoc4Vec.e₄).x₃],
      ![(φ CommAssoc4Vec.e₂).x₄, (φ CommAssoc4Vec.e₃).x₄, (φ CommAssoc4Vec.e₄).x₄]]
  let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![(φ.symm CommAssoc4Vec.e₂).x₂, (φ.symm CommAssoc4Vec.e₃).x₂, (φ.symm CommAssoc4Vec.e₄).x₂],
      ![(φ.symm CommAssoc4Vec.e₂).x₃, (φ.symm CommAssoc4Vec.e₃).x₃, (φ.symm CommAssoc4Vec.e₄).x₃],
      ![(φ.symm CommAssoc4Vec.e₂).x₄, (φ.symm CommAssoc4Vec.e₃).x₄, (φ.symm CommAssoc4Vec.e₄).x₄]]
  have hφ_eq : ∀ x : A27, φ x = ⟨x.x₁, M 0 0 * x.x₂ + M 0 1 * x.x₃ + M 0 2 * x.x₄,
      M 1 0 * x.x₂ + M 1 1 * x.x₃ + M 1 2 * x.x₄, M 2 0 * x.x₂ + M 2 1 * x.x₃ + M 2 2 * x.x₄⟩ :=
    fun x ↦ by
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1]
      ext <;> simp [M, h2, h3, h4] <;> ring
  have hφs_eq : ∀ x : A27, φ.symm x = ⟨x.x₁, N 0 0 * x.x₂ + N 0 1 * x.x₃ + N 0 2 * x.x₄,
      N 1 0 * x.x₂ + N 1 1 * x.x₃ + N 1 2 * x.x₄, N 2 0 * x.x₂ + N 2 1 * x.x₃ + N 2 2 * x.x₄⟩ :=
    fun x ↦ by
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1']
      ext <;> simp [N, h2', h3', h4'] <;> ring
  have c2 := hφ_eq (φ.symm CommAssoc4Vec.e₂); rw [φ.apply_symm_apply, hφs_eq] at c2
  have c3 := hφ_eq (φ.symm CommAssoc4Vec.e₃); rw [φ.apply_symm_apply, hφs_eq] at c3
  have c4 := hφ_eq (φ.symm CommAssoc4Vec.e₄); rw [φ.apply_symm_apply, hφs_eq] at c4
  have d2 := hφs_eq (φ CommAssoc4Vec.e₂); rw [φ.symm_apply_apply, hφ_eq] at d2
  have d3 := hφs_eq (φ CommAssoc4Vec.e₃); rw [φ.symm_apply_apply, hφ_eq] at d3
  have d4 := hφs_eq (φ CommAssoc4Vec.e₄); rw [φ.symm_apply_apply, hφ_eq] at d4
  simp only [CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃, CommAssoc4Vec.e₂_x₄,
    CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄,
    CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₃, CommAssoc4Vec.e₄_x₄,
    mul_one, mul_zero, add_zero, zero_add] at c2 c3 c4 d2 d3 d4
  have hMN : M * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      first
      | exact (congrArg CommAssoc4Vec.x₂ c2).symm | exact (congrArg CommAssoc4Vec.x₂ c3).symm
      | exact (congrArg CommAssoc4Vec.x₂ c4).symm | exact (congrArg CommAssoc4Vec.x₃ c2).symm
      | exact (congrArg CommAssoc4Vec.x₃ c3).symm | exact (congrArg CommAssoc4Vec.x₃ c4).symm
      | exact (congrArg CommAssoc4Vec.x₄ c2).symm | exact (congrArg CommAssoc4Vec.x₄ c3).symm
      | exact (congrArg CommAssoc4Vec.x₄ c4).symm
  have hNM : N * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      first
      | exact (congrArg CommAssoc4Vec.x₂ d2).symm | exact (congrArg CommAssoc4Vec.x₂ d3).symm
      | exact (congrArg CommAssoc4Vec.x₂ d4).symm | exact (congrArg CommAssoc4Vec.x₃ d2).symm
      | exact (congrArg CommAssoc4Vec.x₃ d3).symm | exact (congrArg CommAssoc4Vec.x₃ d4).symm
      | exact (congrArg CommAssoc4Vec.x₄ d2).symm | exact (congrArg CommAssoc4Vec.x₄ d3).symm
      | exact (congrArg CommAssoc4Vec.x₄ d4).symm
  refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
  ext x <;> rw [hφ_eq x, autA27_apply]

private def a27LieSubalgebra (θ : poissonTwoCocycles ℂ A27) :
    LieSubalgebra ℂ (WithPoissonBracket θ) where
  carrier := {x | x.val.x₁ = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x.val.x₁ + y.val.x₁ = 0
    rw [show x.val.x₁ = 0 from hx, show y.val.x₁ = 0 from hy, add_zero]
  smul_mem' c {x} hx := by
    change c * x.val.x₁ = 0; rw [show x.val.x₁ = 0 from hx, mul_zero]
  lie_mem' {x y} _ _ := (a27_cocycle_vanish θ.2).2.2 x.val y.val

private def a27LieSubalgebraEquivFin3 (θ : poissonTwoCocycles ℂ A27) :
    a27LieSubalgebra θ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.1.val.x₂, x.1.val.x₃, x.1.val.x₄]
  invFun f := ⟨⟨⟨0, f 0, f 1, f 2⟩⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext; apply WithPoissonBracket.ext
    have hx1 : x.1.val.x₁ = 0 := x.2; ext <;> simp [hx1]
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private lemma finrank_a27LieSubalgebra (θ : poissonTwoCocycles ℂ A27) :
    Module.finrank ℂ (a27LieSubalgebra θ) = 3 := by
  rw [LinearEquiv.finrank_eq (a27LieSubalgebraEquivFin3 θ), Module.finrank_fin_fun]

private lemma withPoissonBracket_a27_equiv_iff_lieEquiv (θ₁ θ₂ : poissonTwoCocycles ℂ A27) :
    Nonempty (WithPoissonBracket θ₁ ≃ₚₐ[ℂ] WithPoissonBracket θ₂) ↔
      Nonempty (a27LieSubalgebra θ₁ ≃ₗ⁅ℂ⁆ a27LieSubalgebra θ₂) := by
  have sq_iff : ∀ (θ : poissonTwoCocycles ℂ A27) (x : WithPoissonBracket θ),
      x * x = 0 ↔ x.val.x₁ = 0 := fun θ x ↦
    ⟨fun h ↦ mul_self_eq_zero.mp (by simpa using congrArg (fun z ↦ z.val.x₁) h),
     fun hx1 ↦ WithPoissonBracket.ext (by ext <;> simp [hx1])⟩
  constructor
  · rintro ⟨e⟩
    have hmem : ∀ x : a27LieSubalgebra θ₁, e x.1 ∈ a27LieSubalgebra θ₂ := fun x ↦ by
      change (e x.1).val.x₁ = 0
      rw [← sq_iff, ← e.map_mul, (sq_iff θ₁ x.1).mpr x.2, e.map_zero]
    have hmem_symm : ∀ y : a27LieSubalgebra θ₂, e.symm y.1 ∈ a27LieSubalgebra θ₁ := fun y ↦ by
      change (e.symm y.1).val.x₁ = 0
      rw [← sq_iff, ← e.symm.map_mul, (sq_iff θ₂ y.1).mpr y.2, e.symm.map_zero]
    exact ⟨{
      toFun := fun x ↦ ⟨e x.1, hmem x⟩, invFun := fun y ↦ ⟨e.symm y.1, hmem_symm y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1)
      map_lie' := @fun x y ↦ Subtype.ext (e.map_lie x.1 y.1) }⟩
  · rintro ⟨f⟩
    let proj : ∀ θ : poissonTwoCocycles ℂ A27, WithPoissonBracket θ → a27LieSubalgebra θ :=
      fun θ x ↦ ⟨⟨⟨0, x.val.x₂, x.val.x₃, x.val.x₄⟩⟩, rfl⟩
    let toF : WithPoissonBracket θ₁ → WithPoissonBracket θ₂ :=
      fun x ↦ x.val.x₁ • ⟨CommAssoc4Vec.e₁⟩ + (f (proj θ₁ x)).1
    let invF : WithPoissonBracket θ₂ → WithPoissonBracket θ₁ :=
      fun y ↦ y.val.x₁ • ⟨CommAssoc4Vec.e₁⟩ + (f.symm (proj θ₂ y)).1
    have hdecomp : ∀ (θ : poissonTwoCocycles ℂ A27) (x : WithPoissonBracket θ),
        x.val.x₁ • (⟨CommAssoc4Vec.e₁⟩ : WithPoissonBracket θ) + (proj θ x).1 = x := fun _ x ↦ by
      apply WithPoissonBracket.ext; ext <;> simp [proj]
    let hlin : WithPoissonBracket θ₁ ≃ₗ[ℂ] WithPoissonBracket θ₂ := {
      toFun := toF, invFun := invF
      left_inv := fun x ↦ by
        have hx1 : (toF x).val.x₁ = x.val.x₁ := by
          have hf1 : (f (proj θ₁ x)).1.val.x₁ = 0 := (f (proj θ₁ x)).2; simp [toF, hf1]
        have hp : proj θ₂ (toF x) = f (proj θ₁ x) := by
          apply Subtype.ext; apply WithPoissonBracket.ext
          have hf1 : (f (proj θ₁ x)).1.val.x₁ = 0 := (f (proj θ₁ x)).2
          ext <;> simp [proj, toF, hf1]
        dsimp only [invF]; rw [hx1, hp, f.symm_apply_apply, hdecomp]
      right_inv := fun y ↦ by
        have hy1 : (invF y).val.x₁ = y.val.x₁ := by
          have hf1 : (f.symm (proj θ₂ y)).1.val.x₁ = 0 := (f.symm (proj θ₂ y)).2; simp [invF, hf1]
        have hp : proj θ₁ (invF y) = f.symm (proj θ₂ y) := by
          apply Subtype.ext; apply WithPoissonBracket.ext
          have hf1 : (f.symm (proj θ₂ y)).1.val.x₁ = 0 := (f.symm (proj θ₂ y)).2
          ext <;> simp [proj, invF, hf1]
        dsimp only [toF]; rw [hy1, hp, f.apply_symm_apply, hdecomp]
      map_add' := fun x y ↦ by
        have hpa : proj θ₁ (x + y) = proj θ₁ x + proj θ₁ y := by
          apply Subtype.ext; apply WithPoissonBracket.ext; ext <;> simp [proj]
        dsimp only [toF]; rw [hpa, map_add f]
        apply WithPoissonBracket.ext; ext <;> simp; ring
      map_smul' := fun c x ↦ by
        have hps : proj θ₁ (c • x) = c • proj θ₁ x := by
          apply Subtype.ext; apply WithPoissonBracket.ext; ext <;> simp [proj]
        dsimp only [toF]; rw [hps, map_smul f]
        apply WithPoissonBracket.ext; ext <;> simp }
    refine ⟨PoissonAlgEquiv.ofLinearEquiv hlin (fun x y ↦ ?_) (fun x y ↦ ?_)⟩
    · change toF (x * y) = toF x * toF y
      have hpmul : proj θ₁ (x * y) = 0 := by
        apply Subtype.ext; apply WithPoissonBracket.ext; ext <;> simp [proj]
      have hf1 : (f (proj θ₁ x)).1.val.x₁ = 0 := (f (proj θ₁ x)).2
      have hf2 : (f (proj θ₁ y)).1.val.x₁ = 0 := (f (proj θ₁ y)).2
      dsimp only [toF]; rw [hpmul, map_zero f]
      apply WithPoissonBracket.ext; ext <;> simp [hf1, hf2]
    · change toF ⁅x, y⁆ = ⁅toF x, toF y⁆
      obtain ⟨he1L₁, he1R₁, hx1₁⟩ := a27_cocycle_vanish θ₁.2
      obtain ⟨he1L₂, he1R₂, _⟩ := a27_cocycle_vanish θ₂.2
      have hbr1 : ⁅x, y⁆ = ⁅(proj θ₁ x).1, (proj θ₁ y).1⁆ := by
        conv_lhs => rw [← hdecomp θ₁ x, ← hdecomp θ₁ y]
        apply WithPoissonBracket.ext; simp [he1L₁, he1R₁]
      have hbr2 : ⁅toF x, toF y⁆ = ⁅(f (proj θ₁ x)).1, (f (proj θ₁ y)).1⁆ := by
        apply WithPoissonBracket.ext; simp [toF, he1L₂, he1R₂]
      have hplie : proj θ₁ ⁅(proj θ₁ x).1, (proj θ₁ y).1⁆ = ⁅proj θ₁ x, proj θ₁ y⁆ := by
        apply Subtype.ext; apply WithPoissonBracket.ext; ext <;> simp [proj, hx1₁]
      rw [hbr1, hbr2]; dsimp only [toF]
      have hlx1 : (⁅(proj θ₁ x).1, (proj θ₁ y).1⁆ : WithPoissonBracket θ₁).val.x₁ = 0 := hx1₁ _ _
      rw [hlx1, zero_smul, zero_add, hplie, f.map_lie]; rfl

private noncomputable def a27StandardBasis (θ : poissonTwoCocycles ℂ A27) :
    Module.Basis (Fin 3) ℂ (a27LieSubalgebra θ) :=
  Module.Basis.ofEquivFun (a27LieSubalgebraEquivFin3 θ)

private def a27Swap12Equiv (θ : poissonTwoCocycles ℂ A27) :
    a27LieSubalgebra θ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.1.val.x₃, x.1.val.x₂, x.1.val.x₄]
  invFun f := ⟨⟨⟨0, f 1, f 0, f 2⟩⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext; apply WithPoissonBracket.ext
    have hx1 : x.1.val.x₁ = 0 := x.2; ext <;> simp [hx1]
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private noncomputable def a27Swap12Basis (θ : poissonTwoCocycles ℂ A27) :
    Module.Basis (Fin 3) ℂ (a27LieSubalgebra θ) :=
  Module.Basis.ofEquivFun (a27Swap12Equiv θ)

private def a27CocycleOfLie3Model : Lie3Model → poissonTwoCocycles ℂ A27
  | .solvableDiag α => cocycleP4_62 α
  | .solvableJordan => cocycleP4_63
  | .abelian => cocycleP4_64
  | .heisenberg => cocycleP4_65
  | .sl2 => cocycleP4_66

private def lie3ModelToA27 : Lie3Model → PoissonModel4
  | .solvableDiag α => .p4_62 α
  | .solvableJordan => .p4_63
  | .abelian => .p4_64
  | .heisenberg => .p4_65
  | .sl2 => .p4_66

private lemma lie3ModelToA27_baseIndex (m : Lie3Model) :
    (lie3ModelToA27 m).baseIndex = 26 := by cases m <;> rfl

private def lie3ModelToA27EquivToAlg (m : Lie3Model) :
    WithPoissonBracket (a27CocycleOfLie3Model m) ≃ₚₐ[ℂ] (lie3ModelToA27 m).toAlg :=
  match m with
  | .solvableDiag α => PoissonAlgEquiv.refl ℂ (P4_62 α)
  | .solvableJordan => PoissonAlgEquiv.refl ℂ P4_63
  | .abelian => PoissonAlgEquiv.refl ℂ P4_64
  | .heisenberg => PoissonAlgEquiv.refl ℂ P4_65
  | .sl2 => PoissonAlgEquiv.refl ℂ P4_66

private lemma lie3Model_lieEquiv_a27 (m : Lie3Model) :
    Nonempty (m.toLie ≃ₗ⁅ℂ⁆ a27LieSubalgebra (a27CocycleOfLie3Model m)) := by
  cases m with
  | solvableDiag α =>
    dsimp only [a27CocycleOfLie3Model]
    refine ⟨lieEquivCoordLie3OfBasis (L := a27LieSubalgebra (cocycleP4_62 α))
      (fun x y z ↦ LieRing.leibniz_lie x y z) (a27Swap12Basis (cocycleP4_62 α)) ?_ ?_ ?_⟩ <;>
    · apply Subtype.ext; apply WithPoissonBracket.ext
      ext <;> simp [a27Swap12Basis, a27Swap12Equiv, Module.Basis.coe_ofEquivFun]
  | abelian | heisenberg | solvableJordan | sl2 =>
    dsimp only [a27CocycleOfLie3Model]
    refine ⟨lieEquivCoordLie3OfBasis (L := a27LieSubalgebra _)
      (fun x y z ↦ LieRing.leibniz_lie x y z) (a27StandardBasis _) ?_ ?_ ?_⟩ <;>
    · apply Subtype.ext; apply WithPoissonBracket.ext
      ext <;> simp [a27StandardBasis, a27LieSubalgebraEquivFin3, Module.Basis.coe_ofEquivFun]

/-- Classification over $\mathcal{A}_{27}$: $\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,66}$
(`baseIndex = 26`). -/
theorem exists_poissonModel4_equiv_of_base_a27 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A27) :
    ∃ m : PoissonModel4, m.baseIndex = 26 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨mL, ⟨eL⟩⟩ := exists_lieEquiv_of_finrank_eq_three (finrank_a27LieSubalgebra θ)
  obtain ⟨eM⟩ := lie3Model_lieEquiv_a27 mL
  have hsub : Nonempty (a27LieSubalgebra θ ≃ₗ⁅ℂ⁆
      a27LieSubalgebra (a27CocycleOfLie3Model mL)) := ⟨eL.symm.trans eM⟩
  rcases (withPoissonBracket_a27_equiv_iff_lieEquiv θ (a27CocycleOfLie3Model mL)).mpr hsub with ⟨eW⟩
  exact ⟨lie3ModelToA27 mL, lie3ModelToA27_baseIndex mL,
    ⟨eP.trans (eW.trans (lie3ModelToA27EquivToAlg mL))⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,62}^\alpha$:
$\mathcal{P}_{4,62}^\alpha \cong \mathcal{P}_{4,62}^\beta$ if and only if
$(\alpha - \beta)(\alpha \beta - 1) = 0$. -/
theorem p4_62_equiv_iff (α β : ℂ) :
    Nonempty (P4_62 α ≃ₚₐ[ℂ] P4_62 β) ↔ (α - β) * (α * β - 1) = 0 := by
  rw [withPoissonBracket_a27_equiv_iff_lieEquiv]
  obtain ⟨eα⟩ := lie3Model_lieEquiv_a27 (.solvableDiag α)
  obtain ⟨eβ⟩ := lie3Model_lieEquiv_a27 (.solvableDiag β)
  have htr : Nonempty (a27LieSubalgebra (cocycleP4_62 α) ≃ₗ⁅ℂ⁆
      a27LieSubalgebra (cocycleP4_62 β)) ↔
      Nonempty (Lie3SolvableDiag α ≃ₗ⁅ℂ⁆ Lie3SolvableDiag β) :=
    ⟨fun ⟨f⟩ ↦ ⟨eα.trans (f.trans eβ.symm)⟩, fun ⟨f⟩ ↦ ⟨eα.symm.trans (f.trans eβ)⟩⟩
  rw [htr, lie3SolvableDiag_nonempty_lieEquiv_iff]

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{27}$ ($\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,66}$). -/
theorem poissonModel4_equiv_iff_of_base_a27 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 26) (h₂ : m₂.baseIndex = 26) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_62 α ∧ m₂ = .p4_62 β ∧ (α - β) * (α * β - 1) = 0) := by
  have hex : ∀ {m : PoissonModel4}, m.baseIndex = 26 → ∃ k : Lie3Model, m = lie3ModelToA27 k := by
    intro m hm; cases m <;> first
      | exact ⟨.solvableDiag _, rfl⟩ | exact ⟨.solvableJordan, rfl⟩
      | exact ⟨.abelian, rfl⟩ | exact ⟨.heisenberg, rfl⟩
      | exact ⟨.sl2, rfl⟩ | cases hm
  obtain ⟨k₁, rfl⟩ := hex h₁; obtain ⟨k₂, rfl⟩ := hex h₂
  have heq_alg : Nonempty ((lie3ModelToA27 k₁).toAlg ≃ₚₐ[ℂ] (lie3ModelToA27 k₂).toAlg) ↔
      Nonempty (WithPoissonBracket (a27CocycleOfLie3Model k₁) ≃ₚₐ[ℂ]
        WithPoissonBracket (a27CocycleOfLie3Model k₂)) :=
    ⟨fun ⟨e⟩ ↦ ⟨(lie3ModelToA27EquivToAlg k₁).trans (e.trans (lie3ModelToA27EquivToAlg k₂).symm)⟩,
     fun ⟨e⟩ ↦ ⟨(lie3ModelToA27EquivToAlg k₁).symm.trans (e.trans (lie3ModelToA27EquivToAlg k₂))⟩⟩
  rw [heq_alg]
  constructor
  · intro heqv
    obtain ⟨f⟩ := (withPoissonBracket_a27_equiv_iff_lieEquiv
      (a27CocycleOfLie3Model k₁) (a27CocycleOfLie3Model k₂)).mp heqv
    obtain ⟨e₁⟩ := lie3Model_lieEquiv_a27 k₁; obtain ⟨e₂⟩ := lie3Model_lieEquiv_a27 k₂
    have hm := (lie3Model_nonempty_lieEquiv_iff k₁ k₂).mp ⟨e₁.trans (f.trans e₂.symm)⟩
    cases k₁ <;> cases k₂ <;> simp only at hm
    all_goals try exact Or.inl rfl
    exact Or.inr ⟨_, _, rfl, rfl, hm⟩
  · rintro (hm | ⟨α, β, hm1, hm2, hab⟩)
    · cases k₁ <;> cases k₂ <;> cases hm <;> exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · have hk1 : k₁ = .solvableDiag α := by cases k₁ <;> cases hm1; rfl
      have hk2 : k₂ = .solvableDiag β := by cases k₂ <;> cases hm2; rfl
      rw [hk1, hk2]; exact (p4_62_equiv_iff α β).mpr hab

/-! ### 2. Branch $\mathcal{A}_{28}$ ($e_1^2 = e_1, e_2 e_3 = e_4$):
$\mathcal{P}_{4,67}^\alpha$ -/

/-- Complete characterization of $Z^2(\mathcal{A}_{28}, \mathcal{A}_{28})$: every Poisson
$2$-cocycle has the form `(cocycleP4_67 α).1`. -/
theorem mem_poissonTwoCocycles_a28_iff (θ : A28 →ₗ[ℂ] A28 →ₗ[ℂ] A28) :
    θ ∈ poissonTwoCocycles ℂ A28 ↔ ∃ α : ℂ, θ = (cocycleP4_67 α).1 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A28) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have hx1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₁ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₃
      have he12 : (CommAssoc4Vec.e₁ : A28) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      rw [he12, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₁ hm
    have hx2 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂ = 0 := by
      have hm : (CommAssoc4Vec.e₃ : A28) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄
        (hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₃ CommAssoc4Vec.e₂)
      rw [hm, map_zero, LinearMap.zero_apply, hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a28, CommAssoc4Vec.zero_x₄,
        CommAssoc4Vec.neg_x₂, CommAssoc4Vec.neg_x₃,
        CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination hl :
        2 * (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂ = 0)).resolve_left two_ne_zero
    have hx3 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₃ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A28) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄
        (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a28, CommAssoc4Vec.zero_x₄,
        CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl :
        2 * (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₃ = 0)).resolve_left two_ne_zero
    have h42 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A28) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₂
      rw [hm, hθ.map_self, zero_mul, zero_add, hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂] at hl
      rw [hl]; ext <;> simp [hx3]
    have h43 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₃ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A28) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₃
      rw [hm, hθ.map_self, mul_zero, add_zero] at hl
      rw [hl]; ext <;> simp [hx2]
    have h24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, h42, neg_zero]
    have h34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, h43, neg_zero]
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ =
        (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₄ • CommAssoc4Vec.e₄ := by
      ext <;> simp [hx1, hx2, hx3]
    refine ⟨(θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₄, ?_⟩
    conv_lhs =>
      rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
        cocycle_idempotent_left hθ h1, hb23, h24, h34]
    rw [cocycleP4_67_val]
  · rintro ⟨α, rfl⟩; exact (cocycleP4_67 α).2

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{28}$ with
$\epsilon \in \{0, 1\}$ and
$a_{44} := \epsilon a_{22} a_{33} + (1 - \epsilon) a_{23} a_{32} \neq 0$. -/
noncomputable def autA28 (ε a₂₂ a₂₃ a₃₂ a₃₃ a₄₂ a₄₃ : ℂ) (hε : ε = 0 ∨ ε = 1)
    (ha₄₄ : ε * a₂₂ * a₃₃ + (1 - ε) * a₂₃ * a₃₂ ≠ 0) : A28 ≃ₙₐ[ℂ] A28 :=
  let a₄₄ := ε * a₂₂ * a₃₃ + (1 - ε) * a₂₃ * a₃₂
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, ε * a₂₂ * x.x₂ + (1 - ε) * a₂₃ * x.x₃,
      (1 - ε) * a₃₂ * x.x₂ + ε * a₃₃ * x.x₃, a₄₂ * x.x₂ + a₄₃ * x.x₃ + a₄₄ * x.x₄⟩)
    (fun y ↦
      let x₂ := a₄₄⁻¹ * (ε * a₃₃ * y.x₂ + (1 - ε) * a₂₃ * y.x₃)
      let x₃ := a₄₄⁻¹ * ((1 - ε) * a₃₂ * y.x₂ + ε * a₂₂ * y.x₃)
      ⟨y.x₁, x₂, x₃, a₄₄⁻¹ * (y.x₄ - a₄₂ * x₂ - a₄₃ * x₃)⟩)
    (fun x ↦ by
      have hx2 : a₄₄⁻¹ * (ε * a₃₃ * (ε * a₂₂ * x.x₂ + (1 - ε) * a₂₃ * x.x₃) +
          (1 - ε) * a₂₃ * ((1 - ε) * a₃₂ * x.x₂ + ε * a₃₃ * x.x₃)) = x.x₂ := by
        rcases hε with rfl | rfl
        · have ha : a₂₃ * a₃₂ ≠ 0 := by simpa using ha₄₄
          dsimp only [a₄₄]; simp only [zero_mul, one_mul, sub_zero, add_zero, zero_add]
          rw [show a₂₃ * (a₃₂ * x.x₂) = (a₂₃ * a₃₂) * x.x₂ by ring, inv_mul_cancel_left₀ ha]
        · have ha : a₂₂ * a₃₃ ≠ 0 := by simpa using ha₄₄
          dsimp only [a₄₄]; simp only [zero_mul, one_mul, sub_self, add_zero, zero_add]
          rw [show a₃₃ * (a₂₂ * x.x₂) = (a₂₂ * a₃₃) * x.x₂ by ring, inv_mul_cancel_left₀ ha]
      have hx3 : a₄₄⁻¹ * ((1 - ε) * a₃₂ * (ε * a₂₂ * x.x₂ + (1 - ε) * a₂₃ * x.x₃) +
          ε * a₂₂ * ((1 - ε) * a₃₂ * x.x₂ + ε * a₃₃ * x.x₃)) = x.x₃ := by
        rcases hε with rfl | rfl
        · have ha : a₂₃ * a₃₂ ≠ 0 := by simpa using ha₄₄
          dsimp only [a₄₄]; simp only [zero_mul, one_mul, sub_zero, add_zero, zero_add]
          rw [show a₃₂ * (a₂₃ * x.x₃) = (a₂₃ * a₃₂) * x.x₃ by ring, inv_mul_cancel_left₀ ha]
        · have ha : a₂₂ * a₃₃ ≠ 0 := by simpa using ha₄₄
          dsimp only [a₄₄]; simp only [zero_mul, one_mul, sub_self, add_zero, zero_add]
          rw [show a₂₂ * (a₃₃ * x.x₃) = (a₂₂ * a₃₃) * x.x₃ by ring, inv_mul_cancel_left₀ ha]
      refine CommAssoc4Vec.ext rfl hx2 hx3 ?_
      dsimp only; rw [hx2, hx3,
        show a₄₂ * x.x₂ + a₄₃ * x.x₃ + a₄₄ * x.x₄ - a₄₂ * x.x₂ - a₄₃ * x.x₃ = a₄₄ * x.x₄ by ring,
        inv_mul_cancel_left₀ ha₄₄])
    (fun y ↦ by
      rcases hε with rfl | rfl
      · have ha : a₂₃ * a₃₂ ≠ 0 := by simpa using ha₄₄
        dsimp only [a₄₄]; simp only [zero_mul, one_mul, sub_zero, add_zero, zero_add]
        refine CommAssoc4Vec.ext rfl ?_ ?_ ?_
        · rw [show a₂₃ * ((a₂₃ * a₃₂)⁻¹ * (a₃₂ * y.x₂)) =
            (a₂₃ * a₃₂) * ((a₂₃ * a₃₂)⁻¹ * y.x₂) by ring, mul_inv_cancel_left₀ ha]
        · rw [show a₃₂ * ((a₂₃ * a₃₂)⁻¹ * (a₂₃ * y.x₃)) =
            (a₂₃ * a₃₂) * ((a₂₃ * a₃₂)⁻¹ * y.x₃) by ring, mul_inv_cancel_left₀ ha]
        · rw [mul_inv_cancel_left₀ ha]; ring
      · have ha : a₂₂ * a₃₃ ≠ 0 := by simpa using ha₄₄
        dsimp only [a₄₄]; simp only [zero_mul, one_mul, sub_self, add_zero, zero_add]
        refine CommAssoc4Vec.ext rfl ?_ ?_ ?_
        · rw [show a₂₂ * ((a₂₂ * a₃₃)⁻¹ * (a₃₃ * y.x₂)) =
            (a₂₂ * a₃₃) * ((a₂₂ * a₃₃)⁻¹ * y.x₂) by ring, mul_inv_cancel_left₀ ha]
        · rw [show a₃₃ * ((a₂₂ * a₃₃)⁻¹ * (a₂₂ * y.x₃)) =
            (a₂₂ * a₃₃) * ((a₂₂ * a₃₃)⁻¹ * y.x₃) by ring, mul_inv_cancel_left₀ ha]
        · rw [mul_inv_cancel_left₀ ha]; ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun x y ↦ by
      dsimp only [a₄₄]
      rcases hε with rfl | rfl <;>
      · ext
        · simp
        · simp
        · simp
        · simp; ring)

@[simp] theorem autA28_apply (ε a₂₂ a₂₃ a₃₂ a₃₃ a₄₂ a₄₃ : ℂ) (hε : ε = 0 ∨ ε = 1)
    (ha₄₄ : ε * a₂₂ * a₃₃ + (1 - ε) * a₂₃ * a₃₂ ≠ 0) (x : A28) :
    autA28 ε a₂₂ a₂₃ a₃₂ a₃₃ a₄₂ a₄₃ hε ha₄₄ x =
      ⟨x.x₁, ε * a₂₂ * x.x₂ + (1 - ε) * a₂₃ * x.x₃,
        (1 - ε) * a₃₂ * x.x₂ + ε * a₃₃ * x.x₃,
        a₄₂ * x.x₂ + a₄₃ * x.x₃ + (ε * a₂₂ * a₃₃ + (1 - ε) * a₂₃ * a₃₂) * x.x₄⟩ := by
  simp [autA28, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{28})$. -/
theorem exists_autA28_eq (φ : A28 ≃ₙₐ[ℂ] A28) :
    ∃ (ε a₂₂ a₂₃ a₃₂ a₃₃ a₄₂ a₄₃ : ℂ) (hε : ε = 0 ∨ ε = 1)
      (ha₄₄ : ε * a₂₂ * a₃₃ + (1 - ε) * a₂₃ * a₃₂ ≠ 0),
      φ = autA28 ε a₂₂ a₂₃ a₃₂ a₃₃ a₄₂ a₄₃ hε ha₄₄ := by
  have he1_id : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₁ = φ CommAssoc4Vec.e₁ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he1_1 : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₁).x₁ = (φ CommAssoc4Vec.e₁).x₁ := by
    simpa using congrArg CommAssoc4Vec.x₁ he1_id
  have he1_2 : (φ CommAssoc4Vec.e₁).x₂ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₂ he1_id).symm
  have he1_3 : (φ CommAssoc4Vec.e₁).x₃ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₃ he1_id).symm
  have he1_4 : (φ CommAssoc4Vec.e₁).x₄ = 0 := by
    have h := congrArg CommAssoc4Vec.x₄ he1_id
    simp only [CommAssoc4Vec.mul_a28, he1_2, he1_3, mul_zero, add_zero] at h
    exact h.symm
  have hx1_one : (φ CommAssoc4Vec.e₁).x₁ = 1 :=
    aut_x₁_eq_one φ he1_1 (fun h0 ↦ by ext <;> simp [h0, he1_2, he1_3, he1_4])
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by
    ext <;> simp [hx1_one, he1_2, he1_3, he1_4]
  have hsq0 : ∀ (ψ : A28 ≃ₙₐ[ℂ] A28) (u : A28), u * u = 0 → (ψ u).x₁ = 0 := fun ψ u hu ↦ by
    have h0 : ψ u * ψ u = 0 := by rw [← map_mul, hu, map_zero]
    exact mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0)
  have he2_1 := hsq0 φ CommAssoc4Vec.e₂ (by ext <;> simp)
  have he3_1 := hsq0 φ CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_1 := hsq0 φ CommAssoc4Vec.e₄ (by ext <;> simp)
  have hs2_1 := hsq0 φ.symm CommAssoc4Vec.e₂ (by ext <;> simp)
  have hs3_1 := hsq0 φ.symm CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_mul2 : φ CommAssoc4Vec.e₄ * CommAssoc4Vec.e₂ = 0 := by
    rw [← φ.apply_symm_apply CommAssoc4Vec.e₂, ← map_mul,
      show (CommAssoc4Vec.e₄ : A28) * φ.symm CommAssoc4Vec.e₂ = 0 by ext <;> simp [hs2_1], map_zero]
  have he4_mul3 : φ CommAssoc4Vec.e₄ * CommAssoc4Vec.e₃ = 0 := by
    rw [← φ.apply_symm_apply CommAssoc4Vec.e₃, ← map_mul,
      show (CommAssoc4Vec.e₄ : A28) * φ.symm CommAssoc4Vec.e₃ = 0 by ext <;> simp [hs3_1], map_zero]
  have he4_3 : (φ CommAssoc4Vec.e₄).x₃ = 0 := by simpa using congrArg CommAssoc4Vec.x₄ he4_mul2
  have he4_2 : (φ CommAssoc4Vec.e₄).x₂ = 0 := by simpa using congrArg CommAssoc4Vec.x₄ he4_mul3
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂; let a₃₂ := (φ CommAssoc4Vec.e₂).x₃
  let a₄₂ := (φ CommAssoc4Vec.e₂).x₄; let a₂₃ := (φ CommAssoc4Vec.e₃).x₂
  let a₃₃ := (φ CommAssoc4Vec.e₃).x₃; let a₄₃ := (φ CommAssoc4Vec.e₃).x₄
  let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he4 : φ CommAssoc4Vec.e₄ = ⟨0, 0, 0, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, he4_3, a₄₄]
  have ha₄₄_ne : a₄₄ ≠ 0 := fun h0 ↦ by
    have he40 : φ CommAssoc4Vec.e₄ = 0 := by rw [he4, h0]; ext <;> simp
    exact one_ne_zero
      (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he40))
  have hm23 : φ CommAssoc4Vec.e₂ * φ CommAssoc4Vec.e₃ = φ CommAssoc4Vec.e₄ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have hsq2 : φ CommAssoc4Vec.e₂ * φ CommAssoc4Vec.e₂ = 0 := by
    rw [← map_mul, show (CommAssoc4Vec.e₂ : A28) * CommAssoc4Vec.e₂ = 0 by ext <;> simp, map_zero]
  have hsq3 : φ CommAssoc4Vec.e₃ * φ CommAssoc4Vec.e₃ = 0 := by
    rw [← map_mul, show (CommAssoc4Vec.e₃ : A28) * CommAssoc4Vec.e₃ = 0 by ext <;> simp, map_zero]
  have ha44_eq : a₂₂ * a₃₃ + a₃₂ * a₂₃ = a₄₄ := by
    simpa [CommAssoc4Vec.mul_a28] using congrArg CommAssoc4Vec.x₄ hm23
  have h2_zero : a₂₂ * a₃₂ = 0 := by
    have h := congrArg CommAssoc4Vec.x₄ hsq2
    simp only [CommAssoc4Vec.mul_a28, CommAssoc4Vec.zero_x₄] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * (a₂₂ * a₃₂) = 0)).resolve_left two_ne_zero
  have h3_zero : a₂₃ * a₃₃ = 0 := by
    have h := congrArg CommAssoc4Vec.x₄ hsq3
    simp only [CommAssoc4Vec.mul_a28, CommAssoc4Vec.zero_x₄] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * (a₂₃ * a₃₃) = 0)).resolve_left two_ne_zero
  rcases mul_eq_zero.mp h2_zero with ha22 | ha32
  · have ha33 : a₃₃ = 0 := by
      have hne : a₂₃ ≠ 0 := fun h0 ↦ ha₄₄_ne (by rw [← ha44_eq, ha22, h0]; ring)
      exact (mul_eq_zero.mp h3_zero).resolve_left hne
    have hne44 : 0 * a₂₂ * a₃₃ + (1 - 0) * a₂₃ * a₃₂ ≠ 0 := by
      rw [← ha44_eq] at ha₄₄_ne; intro h0; exact ha₄₄_ne (by linear_combination h0 + ha22 * a₃₃)
    refine ⟨0, a₂₂, a₂₃, a₃₂, a₃₃, a₄₂, a₄₃, Or.inl rfl, hne44, ?_⟩
    ext x <;> (
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he4, autA28_apply]
      simp [he2_1, he3_1, ha22, ha33, ← ha44_eq, a₂₂, a₂₃, a₃₂, a₃₃, a₄₂, a₄₃]) <;> ring
  · have ha23 : a₂₃ = 0 := by
      have hne : a₃₃ ≠ 0 := fun h0 ↦ ha₄₄_ne (by rw [← ha44_eq, ha32, h0]; ring)
      exact (mul_eq_zero.mp h3_zero).resolve_right hne
    have hne44 : 1 * a₂₂ * a₃₃ + (1 - 1) * a₂₃ * a₃₂ ≠ 0 := by
      rw [← ha44_eq] at ha₄₄_ne; intro h0; exact ha₄₄_ne (by linear_combination h0 + ha32 * a₂₃)
    refine ⟨1, a₂₂, a₂₃, a₃₂, a₃₃, a₄₂, a₄₃, Or.inr rfl, hne44, ?_⟩
    ext x <;> (
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he4, autA28_apply]
      simp [he2_1, he3_1, ha32, ha23, ← ha44_eq, a₂₂, a₂₃, a₃₂, a₃₃, a₄₂, a₄₃]) <;> ring

/-- Classification over $\mathcal{A}_{28}$: $\mathcal{P}_{4,67}^\alpha$ (`baseIndex = 27`). -/
theorem exists_poissonModel4_equiv_of_base_a28 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A28) :
    ∃ m : PoissonModel4, m.baseIndex = 27 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α, hθ⟩ := (mem_poissonTwoCocycles_a28_iff θ.1).mp θ.2
  exact ⟨.p4_67 α, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_67 α)
    (NonUnitalAlgEquiv.refl ℂ A28) (by rw [actCocycle_refl, hθ])).symm⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,67}^\alpha$:
$\mathcal{P}_{4,67}^\alpha \cong \mathcal{P}_{4,67}^\beta$ if and only if
$\alpha^2 = \beta^2$. -/
theorem p4_67_equiv_iff (α β : ℂ) :
    Nonempty (P4_67 α ≃ₚₐ[ℂ] P4_67 β) ↔ α ^ 2 = β ^ 2 := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ε, a₂₂, a₂₃, a₃₂, a₃₃, a₄₂, a₄₃, hε, ha₄₄, rfl⟩ := exists_autA28_eq φ
    have h23 := congrArg (autA28 ε a₂₂ a₂₃ a₃₂ a₃₃ a₄₂ a₄₃ hε ha₄₄)
      (congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₂)) CommAssoc4Vec.e₃)
    simp only [actCocycle_apply, NonUnitalAlgEquiv.apply_symm_apply] at h23
    rcases hε with rfl | rfl
    · have ha : a₂₃ * a₃₂ ≠ 0 := by simpa using ha₄₄
      have h := congrArg CommAssoc4Vec.x₄ h23
      simp only [cocycleP4_67_val, autA28_apply, vec4SkewBilin_e₂_e₃,
        CommAssoc4Vec.zero_x₄, CommAssoc4Vec.smul_x₂, CommAssoc4Vec.smul_x₃,
        CommAssoc4Vec.smul_x₄, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₃, CommAssoc4Vec.e₄_x₄,
        vec4SkewBilin_x₄, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃,
        CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at h
      have hrel : β = -α := mul_left_cancel₀ ha (by linear_combination -h)
      rw [hrel, neg_sq]
    · have ha : a₂₂ * a₃₃ ≠ 0 := by simpa using ha₄₄
      have h := congrArg CommAssoc4Vec.x₄ h23
      simp only [cocycleP4_67_val, autA28_apply, vec4SkewBilin_e₂_e₃,
        CommAssoc4Vec.zero_x₄, CommAssoc4Vec.smul_x₂, CommAssoc4Vec.smul_x₃,
        CommAssoc4Vec.smul_x₄, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₃, CommAssoc4Vec.e₄_x₄,
        vec4SkewBilin_x₄, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃,
        CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃,
        mul_zero, mul_one, zero_mul, one_mul, sub_zero, sub_self, add_zero, zero_add] at h
      have hrel : α = β := mul_left_cancel₀ ha (by linear_combination h)
      rw [hrel]
  · intro hsq
    have hfac : (β - α) * (β + α) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hab : α = β := (sub_eq_zero.mp h1).symm
      subst hab; exact ⟨NonUnitalAlgEquiv.refl ℂ A28, actCocycle_refl _⟩
    · have hab : β = -α := eq_neg_of_add_eq_zero_left h2
      subst hab
      let φ := autA28 0 0 1 1 0 0 0 (Or.inl rfl) (by norm_num)
      refine ⟨φ, LinearMap.ext₂ fun x y ↦ ?_⟩
      rw [actCocycle_apply]
      have hval : (cocycleP4_67 α).1 (φ x) (φ y) = φ ((cocycleP4_67 (-α)).1 x y) := by
        ext <;> simp [φ, cocycleP4_67_val]; ring
      rw [hval, φ.symm_apply_apply]

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{28}$ ($\mathcal{P}_{4,67}^\alpha$). -/
theorem poissonModel4_equiv_iff_of_base_a28 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 27) (h₂ : m₂.baseIndex = 27) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_67 α ∧ m₂ = .p4_67 β ∧ α ^ 2 = β ^ 2) := by
  have hc : ∀ {m : PoissonModel4}, m.baseIndex = 27 → ∃ α : ℂ, m = .p4_67 α := by
    intro m hm; cases m <;> first | exact ⟨_, rfl⟩ | cases hm
  obtain ⟨α, rfl⟩ := hc h₁; obtain ⟨β, rfl⟩ := hc h₂
  constructor
  · intro heqv; exact Or.inr ⟨α, β, rfl, rfl, (p4_67_equiv_iff α β).mp heqv⟩
  · rintro (hm | ⟨α, β, hm1, hm2, hab⟩)
    · rw [hm]; exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · cases hm1; cases hm2; exact (p4_67_equiv_iff α β).mpr hab

/-! ### 3. Branch $\mathcal{A}_{29}$ ($e_1^2 = e_1, e_2^2 = e_3$):
$\mathcal{P}_{4,68}$–$\mathcal{P}_{4,70}$ -/

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{29}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{2,4}, \alpha_2 \Delta_{2,4})$. -/
def a29Cocycle (α₁ α₂ : ℂ) : A29 →ₗ[ℂ] A29 →ₗ[ℂ] A29 :=
  vec4SkewBilin .a29 0 0 0 0 ⟨0, 0, α₁, α₂⟩ 0

@[simp] theorem a29Cocycle_e₂_e₄ (α₁ α₂ : ℂ) :
    a29Cocycle α₁ α₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, α₁, α₂⟩ := by
  change vec4SkewBilin .a29 _ _ _ _ _ _ _ _ = _; simp

@[simp] theorem a29Cocycle_x₁ (α₁ α₂ : ℂ) (x y : A29) : (a29Cocycle α₁ α₂ x y).x₁ = 0 := by
  change (vec4SkewBilin .a29 _ _ _ _ _ _ x y).x₁ = _; simp

@[simp] theorem a29Cocycle_x₂ (α₁ α₂ : ℂ) (x y : A29) : (a29Cocycle α₁ α₂ x y).x₂ = 0 := by
  change (vec4SkewBilin .a29 _ _ _ _ _ _ x y).x₂ = _; simp

@[simp] theorem a29Cocycle_x₃ (α₁ α₂ : ℂ) (x y : A29) :
    (a29Cocycle α₁ α₂ x y).x₃ = (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₁ := by
  change (vec4SkewBilin .a29 _ _ _ _ _ _ x y).x₃ = _; simp

@[simp] theorem a29Cocycle_x₄ (α₁ α₂ : ℂ) (x y : A29) :
    (a29Cocycle α₁ α₂ x y).x₄ = (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₂ := by
  change (vec4SkewBilin .a29 _ _ _ _ _ _ x y).x₄ = _; simp

/-- Every `a29Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{29}$. -/
theorem isPoissonCocycle_a29Cocycle (α₁ α₂ : ℂ) : IsPoissonCocycle ℂ (a29Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a29 0 0 0 0 ⟨0, 0, α₁, α₂⟩ 0)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp) (by ext <;> simp [vec4SkewBilin_right_e₁])
    (by ext <;> simp) (by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{29}, \mathcal{A}_{29})$. -/
theorem mem_poissonTwoCocycles_a29_iff (θ : A29 →ₗ[ℂ] A29 →ₗ[ℂ] A29) :
    θ ∈ poissonTwoCocycles ℂ A29 ↔ ∃ α₁ α₂ : ℂ, θ = a29Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A29) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h23 := cocycle_mul_self_right hθ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ (by ext <;> simp)
    have hx1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₁ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
      have he12 : (CommAssoc4Vec.e₁ : A29) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      rw [he12, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₁ hm
    have hx2 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₂ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A29) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₃
        (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂)
      rw [hm, map_zero, LinearMap.zero_apply, hθ.map_self, zero_mul, zero_add,
        hθ.skew CommAssoc4Vec.e₄ CommAssoc4Vec.e₂] at hl
      simpa using hl.symm
    have h34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A29) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
      rw [hm] at hl; rw [hl]; ext <;> simp [hx2]
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₄⟩ := by ext <;> simp [hx1, hx2]
    refine ⟨(θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₃,
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
      cocycle_idempotent_left hθ h1, h23, hb24, h34]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a29Cocycle α₁ α₂

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{29}$ with $a_{22} \neq 0$
and $a_{44} \neq 0$. -/
noncomputable def autA29 (a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) :
    A29 ≃ₙₐ[ℂ] A29 :=
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, a₂₂ * x.x₂, a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ + a₃₄ * x.x₄,
      a₄₂ * x.x₂ + a₄₄ * x.x₄⟩)
    (fun y ↦
      let x₂ := a₂₂⁻¹ * y.x₂
      let x₄ := a₄₄⁻¹ * (y.x₄ - a₄₂ * x₂)
      ⟨y.x₁, x₂, (a₂₂ ^ 2)⁻¹ * (y.x₃ - a₃₂ * x₂ - a₃₄ * x₄), x₄⟩)
    (fun x ↦ by
      have hx₂ : a₂₂⁻¹ * (a₂₂ * x.x₂) = x.x₂ := inv_mul_cancel_left₀ ha₂₂ x.x₂
      have hx₄ : a₄₄⁻¹ * (a₄₂ * x.x₂ + a₄₄ * x.x₄ - a₄₂ * x.x₂) = x.x₄ := by
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha₄₄]
      refine CommAssoc4Vec.ext rfl hx₂ ?_ (by dsimp only; rw [hx₂]; exact hx₄)
      dsimp only; rw [hx₂, hx₄,
        show a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ + a₃₄ * x.x₄ - a₃₂ * x.x₂ - a₃₄ * x.x₄ =
          a₂₂ ^ 2 * x.x₃ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₂₂)])
    (fun y ↦ CommAssoc4Vec.ext rfl (mul_inv_cancel_left₀ ha₂₂ y.x₂)
      (by dsimp only; rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₂₂)]; ring)
      (by dsimp only; rw [mul_inv_cancel_left₀ ha₄₄]; ring))
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by
      ext
      · simp
      · simp
      · simp; ring
      · simp)

@[simp] theorem autA29_apply (a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0)
    (x : A29) :
    autA29 a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ ha₂₂ ha₄₄ x =
      ⟨x.x₁, a₂₂ * x.x₂, a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ + a₃₄ * x.x₄,
        a₄₂ * x.x₂ + a₄₄ * x.x₄⟩ := by
  simp [autA29, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{29})$. -/
theorem exists_autA29_eq (φ : A29 ≃ₙₐ[ℂ] A29) :
    ∃ (a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0),
      φ = autA29 a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ ha₂₂ ha₄₄ := by
  have he1_id : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₁ = φ CommAssoc4Vec.e₁ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he1_1 : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₁).x₁ = (φ CommAssoc4Vec.e₁).x₁ := by
    simpa using congrArg CommAssoc4Vec.x₁ he1_id
  have he1_2 : (φ CommAssoc4Vec.e₁).x₂ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₂ he1_id).symm
  have he1_4 : (φ CommAssoc4Vec.e₁).x₄ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₄ he1_id).symm
  have he1_3 : (φ CommAssoc4Vec.e₁).x₃ = 0 := by
    have h := congrArg CommAssoc4Vec.x₃ he1_id
    simp only [CommAssoc4Vec.mul_a29, he1_2, mul_zero] at h
    exact h.symm
  have hx1_one : (φ CommAssoc4Vec.e₁).x₁ = 1 :=
    aut_x₁_eq_one φ he1_1 (fun h0 ↦ by ext <;> simp [h0, he1_2, he1_3, he1_4])
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by
    ext <;> simp [hx1_one, he1_2, he1_3, he1_4]
  have hsq0 : ∀ u : A29, u * u = 0 → (φ u).x₁ = 0 ∧ (φ u).x₂ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    exact ⟨mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0),
      mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₃ h0)⟩
  obtain ⟨he3_1, _⟩ := hsq0 CommAssoc4Vec.e₃ (by ext <;> simp)
  obtain ⟨he4_1, he4_2⟩ := hsq0 CommAssoc4Vec.e₄ (by ext <;> simp)
  have he2_sq : φ CommAssoc4Vec.e₂ * φ CommAssoc4Vec.e₂ = φ CommAssoc4Vec.e₃ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he2_1 : (φ CommAssoc4Vec.e₂).x₁ = 0 :=
    mul_self_eq_zero.mp (by simpa [he3_1] using congrArg CommAssoc4Vec.x₁ he2_sq)
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂; let a₃₂ := (φ CommAssoc4Vec.e₂).x₃
  let a₄₂ := (φ CommAssoc4Vec.e₂).x₄; let a₃₄ := (φ CommAssoc4Vec.e₄).x₃
  let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he2 : φ CommAssoc4Vec.e₂ = ⟨0, a₂₂, a₃₂, a₄₂⟩ := by ext <;> simp [he2_1, a₂₂, a₃₂, a₄₂]
  have he3 : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₂₂ ^ 2, 0⟩ := by
    rw [← he2_sq, he2]; ext <;> simp; ring
  have he4 : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₃₄, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, a₃₄, a₄₄]
  have ha₂₂ : a₂₂ ≠ 0 := fun h0 ↦ by
    have he30 : φ CommAssoc4Vec.e₃ = 0 := by rw [he3, h0]; ext <;> simp
    exact one_ne_zero
      (congrArg CommAssoc4Vec.x₃ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he30))
  have hφ_eq : ∀ x : A29, φ x = ⟨x.x₁, a₂₂ * x.x₂,
      a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ + a₃₄ * x.x₄, a₄₂ * x.x₂ + a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4]
    ext <;> simp <;> ring
  have ha₄₄ : a₄₄ ≠ 0 := fun h0 ↦ by
    have hv0 : φ ⟨0, 0, -((a₂₂ ^ 2)⁻¹ * a₃₄), 1⟩ = 0 := by
      rw [hφ_eq]; ext <;> simp [h0, mul_inv_cancel_left₀ (pow_ne_zero 2 ha₂₂)]
    exact one_ne_zero
      (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp hv0))
  refine ⟨a₂₂, a₃₂, a₄₂, a₃₄, a₄₄, ha₂₂, ha₄₄, ?_⟩
  ext x <;> rw [hφ_eq x, autA29_apply]

private theorem actCocycle_a29Cocycle_eq_iff (α₁ α₂ β₁ β₂ : ℂ) (φ : A29 ≃ₙₐ[ℂ] A29) :
    actCocycle (a29Cocycle α₁ α₂) φ = a29Cocycle β₁ β₂ ↔
      a29Cocycle α₁ α₂ (φ CommAssoc4Vec.e₂) (φ CommAssoc4Vec.e₄) = φ ⟨0, 0, β₁, β₂⟩ := by
  have hmem : actCocycle (a29Cocycle α₁ α₂) φ ∈ poissonTwoCocycles ℂ A29 :=
    actCocycle_mem_poissonTwoCocycles (isPoissonCocycle_a29Cocycle α₁ α₂) φ
  obtain ⟨γ₁, γ₂, hγ⟩ := (mem_poissonTwoCocycles_a29_iff _).mp hmem
  constructor
  · intro h
    have h24 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₂)) CommAssoc4Vec.e₄)
    simpa [actCocycle_apply] using h24
  · intro h24
    rw [hγ]
    have hγ24 : a29Cocycle γ₁ γ₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, β₁, β₂⟩ := by
      rw [← hγ, actCocycle_apply, h24, φ.symm_apply_apply]
    rw [a29Cocycle_e₂_e₄] at hγ24
    have h1 : γ₁ = β₁ := congrArg CommAssoc4Vec.x₃ hγ24
    have h2 : γ₂ = β₂ := congrArg CommAssoc4Vec.x₄ hγ24
    rw [h1, h2]

/-- Classification over $\mathcal{A}_{29}$: $\mathcal{P}_{4,68}$, $\mathcal{P}_{4,69}$, or
$\mathcal{P}_{4,70}$ (`baseIndex = 28`). -/
theorem exists_poissonModel4_equiv_of_base_a29 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A29) :
    ∃ m : PoissonModel4, m.baseIndex = 28 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a29_iff θ.1).mp θ.2
  by_cases h₂ : α₂ ≠ 0
  · let φ := autA29 α₂⁻¹ 0 0 (α₁ * α₂⁻¹) 1 (inv_ne_zero h₂) one_ne_zero
    have heq : P ≃ₚₐ[ℂ] P4_68 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_68) φ (by
        rw [hθ]
        have hc : cocycleP4_68.1 = a29Cocycle 0 1 := by rw [cocycleP4_68_val]; ext x y <;> simp
        rw [hc, actCocycle_a29Cocycle_eq_iff]
        ext
        · simp [φ]
        · simp [φ]
        · simp [φ]; ring
        · simp only [φ, autA29_apply, a29Cocycle_x₄, CommAssoc4Vec.e₂_x₂,
            CommAssoc4Vec.e₂_x₄, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₄,
            mul_one, mul_zero, sub_zero, add_zero, zero_add]
          exact inv_mul_cancel₀ h₂)).symm
    exact ⟨.p4_68, rfl, ⟨heq⟩⟩
  · push Not at h₂; subst h₂
    by_cases h₁ : α₁ ≠ 0
    · let φ := autA29 α₁ 0 0 0 1 h₁ one_ne_zero
      have heq : P ≃ₚₐ[ℂ] P4_69 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_69) φ (by
          rw [hθ]
          have hc : cocycleP4_69.1 = a29Cocycle 1 0 := by rw [cocycleP4_69_val]; ext x y <;> simp
          rw [hc, actCocycle_a29Cocycle_eq_iff]
          ext
          · simp [φ]
          · simp [φ]
          · simp [φ]; ring
          · simp [φ])).symm
      exact ⟨.p4_69, rfl, ⟨heq⟩⟩
    · push Not at h₁; subst h₁
      exact ⟨.p4_70, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_70)
        (NonUnitalAlgEquiv.refl ℂ A29)
        (by rw [actCocycle_refl, hθ, cocycleP4_70_val]; ext x y <;> simp)).symm⟩⟩

/-- Pairwise non-isomorphism across all models over $\mathcal{A}_{29}$
($\mathcal{P}_{4,68}, \mathcal{P}_{4,69}, \mathcal{P}_{4,70}$). -/
theorem poissonModel4_equiv_iff_of_base_a29 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 28) (h₂ : m₂.baseIndex = 28) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have hcases : ∀ {m : PoissonModel4}, m.baseIndex = 28 →
      m = .p4_68 ∨ m = .p4_69 ∨ m = .p4_70 := by
    intro m hm; cases m <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases hm
  have rel : ∀ {α₁ α₂ β₁ β₂ : ℂ} (φ : A29 ≃ₙₐ[ℂ] A29),
      actCocycle (a29Cocycle α₁ α₂) φ = a29Cocycle β₁ β₂ →
      (α₂ = 0 ↔ β₂ = 0) ∧ ((α₁ = 0 ∧ α₂ = 0) ↔ (β₁ = 0 ∧ β₂ = 0)) := by
    intro α₁ α₂ β₁ β₂ φ hact
    obtain ⟨a₂₂, a₃₂, a₄₂, a₃₄, a₄₄, ha₂₂, ha₄₄, rfl⟩ := exists_autA29_eq φ
    rw [actCocycle_a29Cocycle_eq_iff] at hact
    have hx3 : a₂₂ * a₄₄ * α₁ = a₂₂ ^ 2 * β₁ + a₃₄ * β₂ := by
      simpa using congrArg CommAssoc4Vec.x₃ hact
    have hx4 : a₂₂ * a₄₄ * α₂ = a₄₄ * β₂ := by simpa using congrArg CommAssoc4Vec.x₄ hact
    have hb2 : β₂ = a₂₂ * α₂ := mul_left_cancel₀ ha₄₄ (by linear_combination -hx4)
    have h2_iff : α₂ = 0 ↔ β₂ = 0 := by
      rw [hb2]; exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_left ha₂₂⟩
    refine ⟨h2_iff, ?_⟩
    constructor
    · rintro ⟨rfl, rfl⟩; have hb20 : β₂ = 0 := h2_iff.mp rfl
      have h0 : a₂₂ ^ 2 * β₁ = 0 := by linear_combination -hx3 - a₃₄ * hb20
      exact ⟨(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 ha₂₂), hb20⟩
    · rintro ⟨rfl, rfl⟩; have ha20 : α₂ = 0 := h2_iff.mpr rfl
      have h0 : (a₂₂ * a₄₄) * α₁ = 0 := by linear_combination hx3
      exact ⟨(mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha₂₂ ha₄₄), ha20⟩
  have c68 : cocycleP4_68.1 = a29Cocycle 0 1 := by rw [cocycleP4_68_val]; ext x y <;> simp
  have c69 : cocycleP4_69.1 = a29Cocycle 1 0 := by rw [cocycleP4_69_val]; ext x y <;> simp
  have c70 : cocycleP4_70.1 = a29Cocycle 0 0 := by rw [cocycleP4_70_val]; ext x y <;> simp
  have n68_69 : ¬ Nonempty (P4_68 ≃ₚₐ[ℂ] P4_69) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_68 cocycleP4_69).mp h
    rw [c68, c69] at hφ; exact absurd ((rel φ hφ).1.mpr rfl) one_ne_zero
  have n68_70 : ¬ Nonempty (P4_68 ≃ₚₐ[ℂ] P4_70) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_68 cocycleP4_70).mp h
    rw [c68, c70] at hφ; exact absurd ((rel φ hφ).1.mpr rfl) one_ne_zero
  have n69_70 : ¬ Nonempty (P4_69 ≃ₚₐ[ℂ] P4_70) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_69 cocycleP4_70).mp h
    rw [c69, c70] at hφ; exact absurd ((rel φ hφ).2.mpr ⟨rfl, rfl⟩).1 one_ne_zero
  constructor
  · intro heqv
    rcases hcases h₁ with rfl | rfl | rfl <;> rcases hcases h₂ with rfl | rfl | rfl
    · rfl
    · exact absurd heqv n68_69
    · exact absurd heqv n68_70
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ n68_69
    · rfl
    · exact absurd heqv n69_70
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ n68_70
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ n69_70
    · rfl
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

end Papers.arxiv_2410_07957
