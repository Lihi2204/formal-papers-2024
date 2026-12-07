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
# Poisson $2$-Cocycles and Automorphism Orbits over $\mathcal{A}_{10}$–$\mathcal{A}_{18}$

This module formalizes the non-nilpotent commutative associative branches $\mathcal{A}_{10}$
through $\mathcal{A}_{18}$ (`baseIndex ∈ {9, …, 17}`, covering all models
$\mathcal{P}_{4,35}$–$\mathcal{P}_{4,50}^\alpha$) of the classification of four-dimensional
complex Poisson algebras from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a10_iff`, `a11`, `a12`, `a14`, `a17`:
  vanishing of $Z^2(\mathcal{P}, \mathcal{P})$ and unique-orbit classification
  (`exists_poissonModel4_equiv_of_base_a10`, `a11`, `a12`, `a14`, `a17`, with pairwise `iff`s)
  for $\mathcal{P}_{4,35}, \mathcal{P}_{4,36}, \mathcal{P}_{4,37}, \mathcal{P}_{4,40},
  \mathcal{P}_{4,49}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a13_iff`,
  `Papers.«arxiv-2410.07957».exists_autA13_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a13`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a13`: cocycles, automorphisms, and
  two-orbit classification ($\mathcal{P}_{4,38}, \mathcal{P}_{4,39}$) over $\mathcal{A}_{13}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a15_iff`,
  `Papers.«arxiv-2410.07957».exists_autA15_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a15`,
  `Papers.«arxiv-2410.07957».p4_41_equiv_iff`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a15`: cocycles, automorphisms,
  three-dimensional Lie subalgebra bridge, parameter criterion
  $(\alpha - \beta)(\alpha \beta - 1) = 0$ for $\mathcal{P}_{4,41}^\alpha$, and classification
  ($\mathcal{P}_{4,41}^\alpha$–$\mathcal{P}_{4,45}$) over $\mathcal{A}_{15}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a16_iff`,
  `Papers.«arxiv-2410.07957».exists_autA16_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a16`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a16`: cocycles, automorphisms, and
  three-orbit classification ($\mathcal{P}_{4,46}$–$\mathcal{P}_{4,48}$) over $\mathcal{A}_{16}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a18_iff`,
  `Papers.«arxiv-2410.07957».exists_autA18_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a18`,
  `Papers.«arxiv-2410.07957».p4_50_equiv_iff`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a18`: cocycles, automorphisms,
  parameter criterion $\alpha^2 = \beta^2$ for $\mathcal{P}_{4,50}^\alpha$, and classification
  over $\mathcal{A}_{18}$.

## Source correspondence

* Section 4, cases $(\mathcal{P}, \cdot) = \mathcal{A}_{10}, \dots, \mathcal{A}_{18}$
  (lines 1902–2433 of `Poisson_algebras.tex`), proving the $\mathcal{A}_{10}$–$\mathcal{A}_{18}$
  part of Theorem 3.2 (`\label{main}`, lines 608–697, 815–816).

## Formalization notes

None in the $\mathcal{A}_{10}$–$\mathcal{A}_{18}$ branches.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### 0. Idempotent, Peirce-space & $2 \times 2$ inverse helpers -/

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

private lemma cocycle_peirce_one_zero {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [SMulCommClass ℂ P P] [IsScalarTower ℂ P P] {θ : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hθ : IsPoissonCocycle ℂ θ) {u : P} (hu : u * u = u) (x y : P)
    (hx : u * x = x) (hy : u * y = 0) : θ x y = 0 := by
  calc θ x y = θ (u * x) y := by rw [hx]
    _ = u * θ x y := (cocycle_idempotent_mul hθ hu x y).symm
    _ = -θ (u * y) x := by rw [hθ.skew x y, mul_neg, cocycle_idempotent_mul hθ hu y x]
    _ = 0 := by rw [hy, map_zero, LinearMap.zero_apply, neg_zero]

private lemma cocycle_mul_self_right {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [SMulCommClass ℂ P P] [IsScalarTower ℂ P P] {θ : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hθ : IsPoissonCocycle ℂ θ) (x y : P) (hxy : x * x = y) : θ x y = 0 := by
  have hl := hθ.leibniz_eq x x x
  rw [hxy, hθ.map_self x, zero_mul, mul_zero, add_zero] at hl
  rw [hθ.skew x y, hl, neg_zero]

private lemma map_left_unit {P : Type*} [NonUnitalCommRing P] [Module ℂ P] (φ : P ≃ₙₐ[ℂ] P)
    {u : P} (hu : ∀ y : P, u * y = y) : φ u = u := by
  have h : ∀ y : P, φ u * y = y := fun y ↦ by rw [← φ.apply_symm_apply y, ← map_mul, hu]
  exact (hu (φ u)).symm.trans ((mul_comm u (φ u)).trans (h u))

private lemma two_by_two_inv_mul₁ {a b c d u v : ℂ} (hd : a * d - b * c ≠ 0) :
    (a * d - b * c)⁻¹ * (d * (a * u + b * v) - b * (c * u + d * v)) = u := by
  rw [show d * (a * u + b * v) - b * (c * u + d * v) = (a * d - b * c) * u by ring,
    inv_mul_cancel_left₀ hd]

private lemma two_by_two_inv_mul₂ {a b c d u v : ℂ} (hd : a * d - b * c ≠ 0) :
    (a * d - b * c)⁻¹ * (-c * (a * u + b * v) + a * (c * u + d * v)) = v := by
  rw [show -c * (a * u + b * v) + a * (c * u + d * v) = (a * d - b * c) * v by ring,
    inv_mul_cancel_left₀ hd]

private lemma two_by_two_mul_inv₁ {a b c d u v : ℂ} (hd : a * d - b * c ≠ 0) :
    a * ((a * d - b * c)⁻¹ * (d * u - b * v)) +
      b * ((a * d - b * c)⁻¹ * (-c * u + a * v)) = u := by
  rw [show a * ((a * d - b * c)⁻¹ * (d * u - b * v)) +
      b * ((a * d - b * c)⁻¹ * (-c * u + a * v)) =
      (a * d - b * c)⁻¹ * ((a * d - b * c) * u) by ring, inv_mul_cancel_left₀ hd]

private lemma two_by_two_mul_inv₂ {a b c d u v : ℂ} (hd : a * d - b * c ≠ 0) :
    c * ((a * d - b * c)⁻¹ * (d * u - b * v)) +
      d * ((a * d - b * c)⁻¹ * (-c * u + a * v)) = v := by
  rw [show c * ((a * d - b * c)⁻¹ * (d * u - b * v)) +
      d * ((a * d - b * c)⁻¹ * (-c * u + a * v)) =
      (a * d - b * c)⁻¹ * ((a * d - b * c) * v) by ring, inv_mul_cancel_left₀ hd]

private lemma two_by_two_det_ne_zero_of_inv {a b c d p q r s : ℂ}
    (h11 : a * p + b * r = 1) (h12 : a * q + b * s = 0) (h22 : c * q + d * s = 1) :
    a * d - b * c ≠ 0 := by
  have h : (a * d - b * c) * (p * s - q * r) = 1 := by
    linear_combination (c * q + d * s) * h11 + 1 * h22 - (c * p + d * r) * h12
  exact left_ne_zero_of_mul_eq_one h

private lemma exists_twoByTwo_row_orth (α₁ α₂ : ℂ) (h0 : ¬(α₁ = 0 ∧ α₂ = 0)) :
    ∃ p q r s : ℂ, α₁ * p + α₂ * r = 1 ∧ α₁ * q + α₂ * s = 0 ∧ s * p - (-r) * (-q) ≠ 0 := by
  have hX : (Matrix.of ![![α₁, α₂]] : Matrix (Fin 1) (Fin 2) ℂ) ≠ 0 := fun hmat ↦ h0
    ⟨by simpa using congrFun (congrFun hmat 0) 0, by simpa using congrFun (congrFun hmat 0) 1⟩
  obtain ⟨A, hdetA, hXA⟩ := exists_invertible_twoByTwo_row_mul_eq_one_zero _ hX
  refine ⟨A 0 0, A 0 1, A 1 0, A 1 1, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hXA 0) 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hXA 0) 1
  · have hd := hdetA.ne_zero; rw [Matrix.det_fin_two] at hd
    intro h; exact hd (by linear_combination h)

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

private lemma nonempty_equiv_of_cocycle_eq_zero {t : CommAssoc4Tag} {P : Type*}
    [PoissonRing P] [PoissonAlgebra ℂ P] (e : P ≃ₙₐ[ℂ] CommAssoc4Vec t)
    (hzero : ∀ θ : CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t,
      θ ∈ poissonTwoCocycles ℂ (CommAssoc4Vec t) → θ = 0)
    (ϑ : poissonTwoCocycles ℂ (CommAssoc4Vec t)) (hϑ : ϑ.1 = 0) :
    Nonempty (P ≃ₚₐ[ℂ] WithPoissonBracket ϑ) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  refine ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := ϑ)
    (NonUnitalAlgEquiv.refl ℂ (CommAssoc4Vec t)) ?_).symm⟩
  rw [actCocycle_refl, hzero θ.1 θ.2, hϑ]

private lemma unique_model_iff (m₀ : PoissonModel4) {idx : Fin 30}
    (hc : ∀ m : PoissonModel4, m.baseIndex = idx → m = m₀)
    {m₁ m₂ : PoissonModel4} (h₁ : m₁.baseIndex = idx) (h₂ : m₂.baseIndex = idx) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  rw [hc m₁ h₁, hc m₂ h₂]; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨PoissonAlgEquiv.refl ℂ _⟩⟩

private lemma two_orbit_model_iff (m₀ mₐ : PoissonModel4) {idx : Fin 30}
    (hc : ∀ m : PoissonModel4, m.baseIndex = idx → m = m₀ ∨ m = mₐ)
    (hne : ¬ Nonempty (m₀.toAlg ≃ₚₐ[ℂ] mₐ.toAlg))
    {m₁ m₂ : PoissonModel4} (h₁ : m₁.baseIndex = idx) (h₂ : m₂.baseIndex = idx) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  constructor
  · intro heqv
    rcases hc m₁ h₁ with rfl | rfl <;> rcases hc m₂ h₂ with rfl | rfl
    · rfl
    · exact absurd heqv hne
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ hne
    · rfl
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

/-! ### 1. Zero-cocycle branches $\mathcal{A}_{10}, \mathcal{A}_{11}, \mathcal{A}_{12},
\mathcal{A}_{14}, \mathcal{A}_{17}$ -/

/-- Complete characterization of $Z^2(\mathcal{A}_{10}, \mathcal{A}_{10}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a10_iff (θ : A10 →ₗ[ℂ] A10 →ₗ[ℂ] A10) :
    θ ∈ poissonTwoCocycles ℂ A10 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A10) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h2 : (CommAssoc4Vec.e₂ : A10) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
  have h3 : (CommAssoc4Vec.e₃ : A10) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₃ := by ext <;> simp
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2, cocycle_idempotent_left hθ h2,
    cocycle_idempotent_left hθ h3, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{10}$: unique model $\mathcal{P}_{4,35}$ (`baseIndex = 9`). -/
theorem exists_poissonModel4_equiv_of_base_a10 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A10) :
    ∃ m : PoissonModel4, m.baseIndex = 9 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_35, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a10_iff θ).mp hθ) cocycleP4_35 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{10}$ ($\mathcal{P}_{4,35}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a10 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 9) (h₂ : m₂.baseIndex = 9) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_35 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{11}, \mathcal{A}_{11}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a11_iff (θ : A11 →ₗ[ℂ] A11 →ₗ[ℂ] A11) :
    θ ∈ poissonTwoCocycles ℂ A11 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A11) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h2 : (CommAssoc4Vec.e₂ : A11) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
  have h3 : (CommAssoc4Vec.e₃ : A11) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₃ := by ext <;> simp
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2, cocycle_idempotent_left hθ h2,
    cocycle_idempotent_left hθ h3, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{11}$: unique model $\mathcal{P}_{4,36}$ (`baseIndex = 10`). -/
theorem exists_poissonModel4_equiv_of_base_a11 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A11) :
    ∃ m : PoissonModel4, m.baseIndex = 10 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_36, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a11_iff θ).mp hθ) cocycleP4_36 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{11}$ ($\mathcal{P}_{4,36}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a11 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 10) (h₂ : m₂.baseIndex = 10) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_36 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{12}, \mathcal{A}_{12}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a12_iff (θ : A12 →ₗ[ℂ] A12 →ₗ[ℂ] A12) :
    θ ∈ poissonTwoCocycles ℂ A12 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A12) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h3 : (CommAssoc4Vec.e₃ : A12) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₃ := by ext <;> simp
  have h24 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    (by ext <;> simp) (by ext <;> simp)
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_right hθ h3, h24,
    cocycle_idempotent_left hθ h3, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{12}$: unique model $\mathcal{P}_{4,37}$ (`baseIndex = 11`). -/
theorem exists_poissonModel4_equiv_of_base_a12 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A12) :
    ∃ m : PoissonModel4, m.baseIndex = 11 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_37, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a12_iff θ).mp hθ) cocycleP4_37 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{12}$ ($\mathcal{P}_{4,37}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a12 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 11) (h₂ : m₂.baseIndex = 11) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_37 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{14}, \mathcal{A}_{14}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a14_iff (θ : A14 →ₗ[ℂ] A14 →ₗ[ℂ] A14) :
    θ ∈ poissonTwoCocycles ℂ A14 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A14) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h2 : (CommAssoc4Vec.e₂ : A14) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
  have h34 := cocycle_mul_self_right hθ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ (by ext <;> simp)
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2, cocycle_idempotent_left hθ h2,
    h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{14}$: unique model $\mathcal{P}_{4,40}$ (`baseIndex = 13`). -/
theorem exists_poissonModel4_equiv_of_base_a14 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A14) :
    ∃ m : PoissonModel4, m.baseIndex = 13 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_40, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a14_iff θ).mp hθ) cocycleP4_40 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{14}$ ($\mathcal{P}_{4,40}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a14 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 13) (h₂ : m₂.baseIndex = 13) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_40 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{17}, \mathcal{A}_{17}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a17_iff (θ : A17 →ₗ[ℂ] A17 →ₗ[ℂ] A17) :
    θ ∈ poissonTwoCocycles ℂ A17 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A17) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h23 := cocycle_mul_self_right hθ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ (by ext <;> simp)
  have h42 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ = 0 := by
    have hm : (CommAssoc4Vec.e₂ : A17) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by ext <;> simp
    have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₂
    rwa [hm, hθ.map_self, hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂, h23, neg_zero,
      zero_mul, mul_zero, add_zero] at hl
  have h24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, h42, neg_zero]
  have h34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
    have hm : (CommAssoc4Vec.e₂ : A17) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
    have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    rwa [hm, h24, zero_mul, mul_zero, add_zero] at hl
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, h23, h24, h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{17}$: unique model $\mathcal{P}_{4,49}$ (`baseIndex = 16`). -/
theorem exists_poissonModel4_equiv_of_base_a17 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A17) :
    ∃ m : PoissonModel4, m.baseIndex = 16 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_49, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a17_iff θ).mp hθ) cocycleP4_49 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{17}$ ($\mathcal{P}_{4,49}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a17 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 16) (h₂ : m₂.baseIndex = 16) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_49 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-! ### 2. Branch $\mathcal{A}_{13}$ ($e_1^2 = e_1, e_2^2 = e_2, e_2 e_3 = e_3, e_2 e_4 = e_4$):
$\mathcal{P}_{4,38}, \mathcal{P}_{4,39}$ -/

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{13}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{3,4}, \alpha_2 \Delta_{3,4})$. -/
def a13Cocycle (α₁ α₂ : ℂ) : A13 →ₗ[ℂ] A13 →ₗ[ℂ] A13 :=
  vec4SkewBilin .a13 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩

@[simp] theorem a13Cocycle_apply (α₁ α₂ : ℂ) (x y : A13) :
    a13Cocycle α₁ α₂ x y = (x.x₃ * y.x₄ - x.x₄ * y.x₃) • (⟨0, 0, α₁, α₂⟩ : A13) := by
  change vec4SkewBilin .a13 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩ x y = _
  rw [vec4SkewBilin_apply]; simp only [smul_zero, zero_add]

/-- Every `a13Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{13}$. -/
theorem isPoissonCocycle_a13Cocycle (α₁ α₂ : ℂ) : IsPoissonCocycle ℂ (a13Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a13 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp [vec4SkewBilin_right_e₁]) (by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃] <;> ring)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄] <;> ring)

/-- Complete characterization of $Z^2(\mathcal{A}_{13}, \mathcal{A}_{13})$. -/
theorem mem_poissonTwoCocycles_a13_iff (θ : A13 →ₗ[ℂ] A13 →ₗ[ℂ] A13) :
    θ ∈ poissonTwoCocycles ℂ A13 ↔ ∃ α₁ α₂ : ℂ, θ = a13Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A13) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h2 : (CommAssoc4Vec.e₂ : A13) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
    have hx1 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₁ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
      have he13 : (CommAssoc4Vec.e₁ : A13) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      rw [he13, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₁ hm
    have hx2 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₂ = 0 := by
      have hm : (CommAssoc4Vec.e₃ : A13) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₃
        (hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      simp only [CommAssoc4Vec.add_x₃, CommAssoc4Vec.mul_a13, CommAssoc4Vec.zero_x₃,
        CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl :
        2 * (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₂ = 0)).resolve_left two_ne_zero
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄⟩ := by ext <;> simp [hx1, hx2]
    refine ⟨(θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
      (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
      cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2,
      cocycle_idempotent_left hθ h2, hb34]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a13Cocycle α₁ α₂

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{13}$ acting by an invertible
$2 \times 2$ matrix on $(e_3, e_4)$ and fixing $e_1, e_2$. -/
noncomputable def autA13 (a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) :
    A13 ≃ₙₐ[ℂ] A13 :=
  let d := a₃₃ * a₄₄ - a₃₄ * a₄₃
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩)
    (fun y ↦ ⟨y.x₁, y.x₂, d⁻¹ * (a₄₄ * y.x₃ - a₃₄ * y.x₄), d⁻¹ * (-a₄₃ * y.x₃ + a₃₃ * y.x₄)⟩)
    (fun _ ↦ CommAssoc4Vec.ext rfl rfl (two_by_two_inv_mul₁ hdet) (two_by_two_inv_mul₂ hdet))
    (fun _ ↦ CommAssoc4Vec.ext rfl rfl (two_by_two_mul_inv₁ hdet) (two_by_two_mul_inv₂ hdet))
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)

@[simp] theorem autA13_apply (a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) (x : A13) :
    autA13 a₃₃ a₃₄ a₄₃ a₄₄ hdet x =
      ⟨x.x₁, x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := by
  simp [autA13, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{13})$. -/
theorem exists_autA13_eq (φ : A13 ≃ₙₐ[ℂ] A13) :
    ∃ (a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0),
      φ = autA13 a₃₃ a₃₄ a₄₃ a₄₄ hdet := by
  have hidem : ∀ u : A13, u * u = u → (u.x₁ = 0 ∨ u.x₁ = 1) ∧ (u.x₂ = 0 ∨ u.x₂ = 1) ∧
      u.x₃ = 0 ∧ u.x₄ = 0 := fun u hu ↦ by
    have hx1 := congrArg CommAssoc4Vec.x₁ hu; have hx2 := congrArg CommAssoc4Vec.x₂ hu
    have hx3 := congrArg CommAssoc4Vec.x₃ hu; have hx4 := congrArg CommAssoc4Vec.x₄ hu
    simp only [CommAssoc4Vec.mul_a13] at hx1 hx2 hx3 hx4
    have h1' := (mul_eq_zero.mp (by linear_combination hx1 : u.x₁ * (u.x₁ - 1) = 0)).imp
      id sub_eq_zero.mp
    have h2' := (mul_eq_zero.mp (by linear_combination hx2 : u.x₂ * (u.x₂ - 1) = 0)).imp
      id sub_eq_zero.mp
    rcases h2' with h20 | h21
    · exact ⟨h1', Or.inl h20, by linear_combination -hx3 + 2 * u.x₃ * h20,
        by linear_combination -hx4 + 2 * u.x₄ * h20⟩
    · exact ⟨h1', Or.inr h21, by linear_combination hx3 - 2 * u.x₃ * h21,
        by linear_combination hx4 - 2 * u.x₄ * h21⟩
  have hnil : ∀ u : A13, u * u = 0 → (φ u).x₁ = 0 ∧ (φ u).x₂ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    exact ⟨mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0),
      mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₂ h0)⟩
  obtain ⟨he3_1, he3_2⟩ := hnil CommAssoc4Vec.e₃ (by ext <;> simp)
  obtain ⟨he4_1, he4_2⟩ := hnil CommAssoc4Vec.e₄ (by ext <;> simp)
  obtain ⟨he2_1, he2_2, he2_3, he2_4⟩ :=
    hidem (φ CommAssoc4Vec.e₂) (by rw [← map_mul]; congr 1; ext <;> simp)
  obtain ⟨he1_1, he1_2, he1_3, he1_4⟩ :=
    hidem (φ CommAssoc4Vec.e₁) (by rw [← map_mul]; congr 1; ext <;> simp)
  have he2_mul3 : φ CommAssoc4Vec.e₂ * φ CommAssoc4Vec.e₃ = φ CommAssoc4Vec.e₃ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he2_x2_one : (φ CommAssoc4Vec.e₂).x₂ = 1 := by
    rcases he2_2 with h0 | h1
    · exfalso; have h03 : φ CommAssoc4Vec.e₃ = 0 := by
        rw [← he2_mul3]; ext <;> simp [h0, he2_3, he2_4, he3_1, he3_2]
      exact one_ne_zero (congrArg CommAssoc4Vec.x₃ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp h03))
    · exact h1
  have horth : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₂ = 0 := by
    rw [← map_mul, show (CommAssoc4Vec.e₁ : A13) * CommAssoc4Vec.e₂ = 0 by ext <;> simp, map_zero]
  have he1_x2_zero : (φ CommAssoc4Vec.e₁).x₂ = 0 := by
    simpa [he2_x2_one] using congrArg CommAssoc4Vec.x₂ horth
  have he1_x1_one : (φ CommAssoc4Vec.e₁).x₁ = 1 := by
    rcases he1_1 with h0 | h1
    · exfalso; have h01 : φ CommAssoc4Vec.e₁ = 0 := by ext <;> simp [h0, he1_x2_zero, he1_3, he1_4]
      exact one_ne_zero (congrArg CommAssoc4Vec.x₁ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp h01))
    · exact h1
  have he2_x1_zero : (φ CommAssoc4Vec.e₂).x₁ = 0 := by
    simpa [he1_x1_one] using congrArg CommAssoc4Vec.x₁ horth
  have he1_eq : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by
    ext <;> simp [he1_x1_one, he1_x2_zero, he1_3, he1_4]
  have he2_eq : φ CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by
    ext <;> simp [he2_x1_zero, he2_x2_one, he2_3, he2_4]
  let a₃₃ := (φ CommAssoc4Vec.e₃).x₃; let a₄₃ := (φ CommAssoc4Vec.e₃).x₄
  let a₃₄ := (φ CommAssoc4Vec.e₄).x₃; let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he3_eq : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₃₃, a₄₃⟩ := by ext <;> simp [he3_1, he3_2, a₃₃, a₄₃]
  have he4_eq : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₃₄, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, a₃₄, a₄₄]
  have hφ_apply : ∀ x : A13,
      φ x = ⟨x.x₁, x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      he1_eq, he2_eq, he3_eq, he4_eq]
    ext <;> simp <;> ring
  have hc3 := hφ_apply (φ.symm CommAssoc4Vec.e₃); rw [φ.apply_symm_apply] at hc3
  have hc4 := hφ_apply (φ.symm CommAssoc4Vec.e₄); rw [φ.apply_symm_apply] at hc4
  have hdet := two_by_two_det_ne_zero_of_inv (congrArg CommAssoc4Vec.x₃ hc3).symm
    (congrArg CommAssoc4Vec.x₃ hc4).symm (congrArg CommAssoc4Vec.x₄ hc4).symm
  refine ⟨a₃₃, a₃₄, a₄₃, a₄₄, hdet, ?_⟩
  ext x <;> rw [hφ_apply x, autA13_apply]

/-- Classification over $\mathcal{A}_{13}$: $\mathcal{P}_{4,38}$ or $\mathcal{P}_{4,39}$
(`baseIndex = 12`). -/
theorem exists_poissonModel4_equiv_of_base_a13 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A13) :
    ∃ m : PoissonModel4, m.baseIndex = 12 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a13_iff θ.1).mp θ.2
  by_cases h0 : α₁ = 0 ∧ α₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact ⟨.p4_38, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_38)
      (NonUnitalAlgEquiv.refl ℂ A13)
      (by rw [actCocycle_refl, hθ, cocycleP4_38_val]; ext x y <;> simp)).symm⟩⟩
  · obtain ⟨p, q, r, s, hpq1, hpq0, hdet⟩ := exists_twoByTwo_row_orth α₁ α₂ h0
    let φ := autA13 s (-r) (-q) p hdet
    have heq : P ≃ₚₐ[ℂ] P4_39 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_39) φ (by
        rw [hθ, cocycleP4_39_val]; refine LinearMap.ext₂ fun x y ↦ ?_; rw [actCocycle_apply]
        have hval : a13Cocycle α₁ α₂ (φ x) (φ y) =
            φ (vec4SkewBilin .a13 0 0 0 0 0 CommAssoc4Vec.e₃ x y) := by
          ext
          · simp [φ, vec4SkewBilin_apply]
          · simp [φ, vec4SkewBilin_apply]
          · simp only [φ, autA13_apply, a13Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, CommAssoc4Vec.smul_x₃, CommAssoc4Vec.smul_x₄,
              CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄, mul_one, mul_zero, add_zero]
            linear_combination (x.x₃ * y.x₄ - x.x₄ * y.x₃) * (s * hpq1 - r * hpq0)
          · simp only [φ, autA13_apply, a13Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, CommAssoc4Vec.smul_x₃, CommAssoc4Vec.smul_x₄,
              CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄, mul_one, mul_zero, add_zero]
            linear_combination (x.x₃ * y.x₄ - x.x₄ * y.x₃) * (-q * hpq1 + p * hpq0)
        rw [hval, φ.symm_apply_apply])).symm
    exact ⟨.p4_39, rfl, ⟨heq⟩⟩

/-- Pairwise non-isomorphism across all models over $\mathcal{A}_{13}$
($\mathcal{P}_{4,38}, \mathcal{P}_{4,39}$). -/
theorem poissonModel4_equiv_iff_of_base_a13 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 12) (h₂ : m₂.baseIndex = 12) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  two_orbit_model_iff .p4_38 .p4_39
    (fun m hm ↦ by cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hm)
    (fun h ↦ by
      obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_38 cocycleP4_39).mp h
      rw [cocycleP4_38_val, zero_actCocycle, cocycleP4_39_val] at hφ
      have h34 := congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₃)) CommAssoc4Vec.e₄
      exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₃ h34).symm)) h₁ h₂

/-! ### 3. Branch $\mathcal{A}_{15}$ ($e_1^2 = e_1, e_1 e_2 = e_2, e_1 e_3 = e_3, e_1 e_4 = e_4$):
$\mathcal{P}_{4,41}^\alpha$–$\mathcal{P}_{4,45}$ via 3D Lie classification -/

/-- Nine-parameter skew-symmetric bilinear map on $\mathcal{A}_{15}$ supported on
$\mathrm{span}(e_2, e_3, e_4)$. -/
def a15Cocycle (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) : A15 →ₗ[ℂ] A15 →ₗ[ℂ] A15 :=
  vec4SkewBilin .a15 0 0 0 ⟨0, α₁, α₄, α₇⟩ ⟨0, α₂, α₅, α₈⟩ ⟨0, α₃, α₆, α₉⟩

private lemma a15_cocycle_vanish {θ : A15 →ₗ[ℂ] A15 →ₗ[ℂ] A15} (hθ : IsPoissonCocycle ℂ θ) :
    (∀ z : A15, θ CommAssoc4Vec.e₁ z = 0) ∧
    (∀ z : A15, θ z CommAssoc4Vec.e₁ = 0) ∧
    (∀ x y : A15, (θ x y).x₁ = 0) := by
  have h1 : (CommAssoc4Vec.e₁ : A15) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have he1L := cocycle_idempotent_left hθ h1; have he1R := cocycle_idempotent_right hθ h1
  have hx1_2 : ∀ z : A15, (θ CommAssoc4Vec.e₂ z).x₁ = 0 := fun z ↦ by
    have hm : (CommAssoc4Vec.e₂ : A15) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
    have hl := congrArg CommAssoc4Vec.x₂ (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ z)
    rw [hm, map_zero, LinearMap.zero_apply] at hl
    simp only [CommAssoc4Vec.add_x₂, CommAssoc4Vec.mul_a15, CommAssoc4Vec.zero_x₂,
      CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂] at hl
    exact (mul_eq_zero.mp (by linear_combination -hl :
      2 * (θ CommAssoc4Vec.e₂ z).x₁ = 0)).resolve_left two_ne_zero
  have hx1_3 : ∀ z : A15, (θ CommAssoc4Vec.e₃ z).x₁ = 0 := fun z ↦ by
    have hm : (CommAssoc4Vec.e₃ : A15) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
    have hl := congrArg CommAssoc4Vec.x₃ (hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₃ z)
    rw [hm, map_zero, LinearMap.zero_apply] at hl
    simp only [CommAssoc4Vec.add_x₃, CommAssoc4Vec.mul_a15, CommAssoc4Vec.zero_x₃,
      CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₃] at hl
    exact (mul_eq_zero.mp (by linear_combination -hl :
      2 * (θ CommAssoc4Vec.e₃ z).x₁ = 0)).resolve_left two_ne_zero
  refine ⟨he1L, he1R, fun x y ↦ ?_⟩
  conv_lhs => rw [hθ.eq_vec4SkewBilin]
  simp [he1L, hx1_2, hx1_3]

/-- Complete characterization of $Z^2(\mathcal{A}_{15}, \mathcal{A}_{15})$ in terms of the nine
structure constants $\alpha_1, \dots, \alpha_9$ and the three Jacobi equations. -/
theorem mem_poissonTwoCocycles_a15_iff (θ : A15 →ₗ[ℂ] A15 →ₗ[ℂ] A15) :
    θ ∈ poissonTwoCocycles ℂ A15 ↔
      ∃ α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ,
        α₁ * α₈ - α₂ * α₇ + α₄ * α₉ - α₆ * α₇ = 0 ∧
        α₁ * α₆ + α₂ * α₉ - α₃ * α₄ - α₃ * α₈ = 0 ∧
        α₁ * α₅ - α₂ * α₄ - α₅ * α₉ + α₆ * α₈ = 0 ∧
        θ = a15Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    obtain ⟨he1L, _, hx1⟩ := a15_cocycle_vanish hθ
    let b₂₃ := θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃
    let b₂₄ := θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    let b₃₄ := θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    have hθ_eq : θ = a15Cocycle b₂₃.x₂ b₂₄.x₂ b₃₄.x₂ b₂₃.x₃ b₂₄.x₃ b₃₄.x₃
        b₂₃.x₄ b₂₄.x₄ b₃₄.x₄ := by
      conv_lhs => rw [hθ.eq_vec4SkewBilin]; rw [he1L, he1L, he1L]
      have hb23 : b₂₃ = ⟨0, b₂₃.x₂, b₂₃.x₃, b₂₃.x₄⟩ := by ext <;> simp [b₂₃, hx1]
      have hb24 : b₂₄ = ⟨0, b₂₄.x₂, b₂₄.x₃, b₂₄.x₄⟩ := by ext <;> simp [b₂₄, hx1]
      have hb34 : b₃₄ = ⟨0, b₃₄.x₂, b₃₄.x₃, b₃₄.x₄⟩ := by ext <;> simp [b₃₄, hx1]
      change vec4SkewBilin .a15 0 0 0 b₂₃ b₂₄ b₃₄ = _; rw [hb23, hb24, hb34]; rfl
    have hj := hθ.jacobi CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    rw [hθ_eq] at hj
    have hj2 := congrArg CommAssoc4Vec.x₂ hj; have hj3 := congrArg CommAssoc4Vec.x₃ hj
    have hj4 := congrArg CommAssoc4Vec.x₄ hj
    simp only [a15Cocycle, CommAssoc4Vec.add_x₂, CommAssoc4Vec.add_x₃, CommAssoc4Vec.add_x₄,
      CommAssoc4Vec.zero_x₂, CommAssoc4Vec.zero_x₃, CommAssoc4Vec.zero_x₄,
      vec4SkewBilin_e₂_e₃, vec4SkewBilin_e₃_e₄, vec4SkewBilin_x₂, vec4SkewBilin_x₃,
      vec4SkewBilin_x₄, CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃,
      CommAssoc4Vec.e₂_x₄, CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃,
      CommAssoc4Vec.e₃_x₄, CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₃,
      CommAssoc4Vec.e₄_x₄] at hj2 hj3 hj4
    exact ⟨b₂₃.x₂, b₂₄.x₂, b₃₄.x₂, b₂₃.x₃, b₂₄.x₃, b₃₄.x₃, b₂₃.x₄, b₂₄.x₄, b₃₄.x₄,
      by linear_combination hj4, by linear_combination -hj2, by linear_combination hj3, hθ_eq⟩
  · rintro ⟨α₁, α₂, α₃, α₄, α₅, α₆, α₇, α₈, α₉, h1, h2, h3, rfl⟩
    change IsPoissonCocycle ℂ (vec4SkewBilin .a15 0 0 0 _ _ _)
    refine isPoissonCocycle_vec4SkewBilin
      (by ext <;> simp [vec4SkewBilin_right_e₁]) (by ext <;> simp [vec4SkewBilin_right_e₁])
      (by ext <;> simp [vec4SkewBilin_right_e₁])
      (by ext; · simp
          · simp; linear_combination -h2
          · simp; linear_combination h3
          · simp; linear_combination h1)
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂] <;> ring)
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃] <;> ring)
      (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄] <;> ring)

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{15}$ given by fixing $e_1$
and acting by $A \in \mathrm{GL}_3(\mathbb{C})$ on $\mathrm{span}(e_2, e_3, e_4)$. -/
noncomputable def autA15 (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) : A15 ≃ₙₐ[ℂ] A15 :=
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
    (fun _ _ ↦ by ext <;> simp <;> ring)

@[simp] theorem autA15_apply (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (x : A15) :
    autA15 A x = ⟨x.x₁,
      A.1 0 0 * x.x₂ + A.1 0 1 * x.x₃ + A.1 0 2 * x.x₄,
      A.1 1 0 * x.x₂ + A.1 1 1 * x.x₃ + A.1 1 2 * x.x₄,
      A.1 2 0 * x.x₂ + A.1 2 1 * x.x₃ + A.1 2 2 * x.x₄⟩ := by
  simp [autA15, mkNonUnitalAlgEquivOfLinear_apply]

private lemma a15_aut_struct (φ : A15 ≃ₙₐ[ℂ] A15) :
    φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ ∧ (φ CommAssoc4Vec.e₂).x₁ = 0 ∧
    (φ CommAssoc4Vec.e₃).x₁ = 0 ∧ (φ CommAssoc4Vec.e₄).x₁ = 0 := by
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := map_left_unit φ (fun _ ↦ by ext <;> simp)
  have hsq : ∀ u : A15, u * u = 0 → (φ u).x₁ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    exact mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0)
  exact ⟨he1, hsq _ (by ext <;> simp), hsq _ (by ext <;> simp), hsq _ (by ext <;> simp)⟩

/-- Matrix characterization of $\mathrm{Aut}(\mathcal{A}_{15}) \cong \mathrm{GL}_3(\mathbb{C})$. -/
theorem exists_autA15_eq (φ : A15 ≃ₙₐ[ℂ] A15) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) ℂ, φ = autA15 A := by
  obtain ⟨he1, h2, h3, h4⟩ := a15_aut_struct φ
  obtain ⟨he1', h2', h3', h4'⟩ := a15_aut_struct φ.symm
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![(φ CommAssoc4Vec.e₂).x₂, (φ CommAssoc4Vec.e₃).x₂, (φ CommAssoc4Vec.e₄).x₂],
      ![(φ CommAssoc4Vec.e₂).x₃, (φ CommAssoc4Vec.e₃).x₃, (φ CommAssoc4Vec.e₄).x₃],
      ![(φ CommAssoc4Vec.e₂).x₄, (φ CommAssoc4Vec.e₃).x₄, (φ CommAssoc4Vec.e₄).x₄]]
  let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![(φ.symm CommAssoc4Vec.e₂).x₂, (φ.symm CommAssoc4Vec.e₃).x₂, (φ.symm CommAssoc4Vec.e₄).x₂],
      ![(φ.symm CommAssoc4Vec.e₂).x₃, (φ.symm CommAssoc4Vec.e₃).x₃, (φ.symm CommAssoc4Vec.e₄).x₃],
      ![(φ.symm CommAssoc4Vec.e₂).x₄, (φ.symm CommAssoc4Vec.e₃).x₄, (φ.symm CommAssoc4Vec.e₄).x₄]]
  have hφ_eq : ∀ x : A15, φ x = ⟨x.x₁, M 0 0 * x.x₂ + M 0 1 * x.x₃ + M 0 2 * x.x₄,
      M 1 0 * x.x₂ + M 1 1 * x.x₃ + M 1 2 * x.x₄, M 2 0 * x.x₂ + M 2 1 * x.x₃ + M 2 2 * x.x₄⟩ :=
    fun x ↦ by
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1]
      ext <;> simp [M, h2, h3, h4] <;> ring
  have hφs_eq : ∀ x : A15, φ.symm x = ⟨x.x₁, N 0 0 * x.x₂ + N 0 1 * x.x₃ + N 0 2 * x.x₄,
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
  ext x <;> rw [hφ_eq x, autA15_apply]

private def a15LieSubalgebra (θ : poissonTwoCocycles ℂ A15) :
    LieSubalgebra ℂ (WithPoissonBracket θ) where
  carrier := {x | x.val.x₁ = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x.val.x₁ + y.val.x₁ = 0
    rw [show x.val.x₁ = 0 from hx, show y.val.x₁ = 0 from hy, add_zero]
  smul_mem' c {x} hx := by
    change c * x.val.x₁ = 0; rw [show x.val.x₁ = 0 from hx, mul_zero]
  lie_mem' {x y} _ _ := (a15_cocycle_vanish θ.2).2.2 x.val y.val

private def a15LieSubalgebraEquivFin3 (θ : poissonTwoCocycles ℂ A15) :
    a15LieSubalgebra θ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.1.val.x₂, x.1.val.x₃, x.1.val.x₄]
  invFun f := ⟨⟨⟨0, f 0, f 1, f 2⟩⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext; apply WithPoissonBracket.ext
    have hx1 : x.1.val.x₁ = 0 := x.2; ext <;> simp [hx1]
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private lemma finrank_a15LieSubalgebra (θ : poissonTwoCocycles ℂ A15) :
    Module.finrank ℂ (a15LieSubalgebra θ) = 3 := by
  rw [LinearEquiv.finrank_eq (a15LieSubalgebraEquivFin3 θ), Module.finrank_fin_fun]

private lemma withPoissonBracket_a15_equiv_iff_lieEquiv (θ₁ θ₂ : poissonTwoCocycles ℂ A15) :
    Nonempty (WithPoissonBracket θ₁ ≃ₚₐ[ℂ] WithPoissonBracket θ₂) ↔
      Nonempty (a15LieSubalgebra θ₁ ≃ₗ⁅ℂ⁆ a15LieSubalgebra θ₂) := by
  have sq_iff : ∀ (θ : poissonTwoCocycles ℂ A15) (x : WithPoissonBracket θ),
      x * x = 0 ↔ x.val.x₁ = 0 := fun θ x ↦
    ⟨fun h ↦ mul_self_eq_zero.mp (by simpa using congrArg (fun z ↦ z.val.x₁) h),
     fun hx1 ↦ WithPoissonBracket.ext (by ext <;> simp [hx1])⟩
  constructor
  · rintro ⟨e⟩
    have hmem : ∀ x : a15LieSubalgebra θ₁, e x.1 ∈ a15LieSubalgebra θ₂ := fun x ↦ by
      change (e x.1).val.x₁ = 0
      rw [← sq_iff, ← e.map_mul, (sq_iff θ₁ x.1).mpr x.2, e.map_zero]
    have hmem_symm : ∀ y : a15LieSubalgebra θ₂, e.symm y.1 ∈ a15LieSubalgebra θ₁ := fun y ↦ by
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
    let proj : ∀ θ : poissonTwoCocycles ℂ A15, WithPoissonBracket θ → a15LieSubalgebra θ :=
      fun θ x ↦ ⟨⟨⟨0, x.val.x₂, x.val.x₃, x.val.x₄⟩⟩, rfl⟩
    let toF : WithPoissonBracket θ₁ → WithPoissonBracket θ₂ :=
      fun x ↦ x.val.x₁ • ⟨CommAssoc4Vec.e₁⟩ + (f (proj θ₁ x)).1
    let invF : WithPoissonBracket θ₂ → WithPoissonBracket θ₁ :=
      fun y ↦ y.val.x₁ • ⟨CommAssoc4Vec.e₁⟩ + (f.symm (proj θ₂ y)).1
    have hdecomp : ∀ (θ : poissonTwoCocycles ℂ A15) (x : WithPoissonBracket θ),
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
      have hpmul : proj θ₁ (x * y) = x.val.x₁ • proj θ₁ y + y.val.x₁ • proj θ₁ x := by
        apply Subtype.ext; apply WithPoissonBracket.ext; ext <;> simp [proj] <;> ring
      have hf1 : (f (proj θ₁ x)).1.val.x₁ = 0 := (f (proj θ₁ x)).2
      have hf2 : (f (proj θ₁ y)).1.val.x₁ = 0 := (f (proj θ₁ y)).2
      dsimp only [toF]; rw [hpmul, map_add f, map_smul f, map_smul f]
      apply WithPoissonBracket.ext; ext <;> simp [hf1, hf2] <;> ring
    · change toF ⁅x, y⁆ = ⁅toF x, toF y⁆
      obtain ⟨he1L₁, he1R₁, hx1₁⟩ := a15_cocycle_vanish θ₁.2
      obtain ⟨he1L₂, he1R₂, _⟩ := a15_cocycle_vanish θ₂.2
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

private noncomputable def a15StandardBasis (θ : poissonTwoCocycles ℂ A15) :
    Module.Basis (Fin 3) ℂ (a15LieSubalgebra θ) :=
  Module.Basis.ofEquivFun (a15LieSubalgebraEquivFin3 θ)

private def a15Swap12Equiv (θ : poissonTwoCocycles ℂ A15) :
    a15LieSubalgebra θ ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.1.val.x₃, x.1.val.x₂, x.1.val.x₄]
  invFun f := ⟨⟨⟨0, f 1, f 0, f 2⟩⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext; apply WithPoissonBracket.ext
    have hx1 : x.1.val.x₁ = 0 := x.2; ext <;> simp [hx1]
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private noncomputable def a15Swap12Basis (θ : poissonTwoCocycles ℂ A15) :
    Module.Basis (Fin 3) ℂ (a15LieSubalgebra θ) :=
  Module.Basis.ofEquivFun (a15Swap12Equiv θ)

private def a15CocycleOfLie3Model : Lie3Model → poissonTwoCocycles ℂ A15
  | .solvableDiag α => cocycleP4_41 α
  | .solvableJordan => cocycleP4_42
  | .abelian => cocycleP4_43
  | .heisenberg => cocycleP4_44
  | .sl2 => cocycleP4_45

private def lie3ModelToA15 : Lie3Model → PoissonModel4
  | .solvableDiag α => .p4_41 α
  | .solvableJordan => .p4_42
  | .abelian => .p4_43
  | .heisenberg => .p4_44
  | .sl2 => .p4_45

private lemma lie3ModelToA15_baseIndex (m : Lie3Model) :
    (lie3ModelToA15 m).baseIndex = 14 := by cases m <;> rfl

private def lie3ModelToA15EquivToAlg (m : Lie3Model) :
    WithPoissonBracket (a15CocycleOfLie3Model m) ≃ₚₐ[ℂ] (lie3ModelToA15 m).toAlg :=
  match m with
  | .solvableDiag α => PoissonAlgEquiv.refl ℂ (P4_41 α)
  | .solvableJordan => PoissonAlgEquiv.refl ℂ P4_42
  | .abelian => PoissonAlgEquiv.refl ℂ P4_43
  | .heisenberg => PoissonAlgEquiv.refl ℂ P4_44
  | .sl2 => PoissonAlgEquiv.refl ℂ P4_45

private lemma lie3Model_lieEquiv_a15 (m : Lie3Model) :
    Nonempty (m.toLie ≃ₗ⁅ℂ⁆ a15LieSubalgebra (a15CocycleOfLie3Model m)) := by
  cases m with
  | solvableDiag α =>
    dsimp only [a15CocycleOfLie3Model]
    refine ⟨lieEquivCoordLie3OfBasis (L := a15LieSubalgebra (cocycleP4_41 α))
      (fun x y z ↦ LieRing.leibniz_lie x y z) (a15Swap12Basis (cocycleP4_41 α)) ?_ ?_ ?_⟩ <;>
    · apply Subtype.ext; apply WithPoissonBracket.ext
      ext <;> simp [a15Swap12Basis, a15Swap12Equiv, Module.Basis.coe_ofEquivFun]
  | abelian | heisenberg | solvableJordan | sl2 =>
    dsimp only [a15CocycleOfLie3Model]
    refine ⟨lieEquivCoordLie3OfBasis (L := a15LieSubalgebra _)
      (fun x y z ↦ LieRing.leibniz_lie x y z) (a15StandardBasis _) ?_ ?_ ?_⟩ <;>
    · apply Subtype.ext; apply WithPoissonBracket.ext
      ext <;> simp [a15StandardBasis, a15LieSubalgebraEquivFin3, Module.Basis.coe_ofEquivFun]

/-- Classification over $\mathcal{A}_{15}$: $\mathcal{P}_{4,41}^\alpha$–$\mathcal{P}_{4,45}$
(`baseIndex = 14`). -/
theorem exists_poissonModel4_equiv_of_base_a15 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A15) :
    ∃ m : PoissonModel4, m.baseIndex = 14 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨mL, ⟨eL⟩⟩ := exists_lieEquiv_of_finrank_eq_three (finrank_a15LieSubalgebra θ)
  obtain ⟨eM⟩ := lie3Model_lieEquiv_a15 mL
  have hsub : Nonempty (a15LieSubalgebra θ ≃ₗ⁅ℂ⁆
      a15LieSubalgebra (a15CocycleOfLie3Model mL)) := ⟨eL.symm.trans eM⟩
  rcases (withPoissonBracket_a15_equiv_iff_lieEquiv θ (a15CocycleOfLie3Model mL)).mpr hsub with ⟨eW⟩
  exact ⟨lie3ModelToA15 mL, lie3ModelToA15_baseIndex mL,
    ⟨eP.trans (eW.trans (lie3ModelToA15EquivToAlg mL))⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,41}^\alpha$:
$\mathcal{P}_{4,41}^\alpha \cong \mathcal{P}_{4,41}^\beta$ if and only if
$(\alpha - \beta)(\alpha \beta - 1) = 0$. -/
theorem p4_41_equiv_iff (α β : ℂ) :
    Nonempty (P4_41 α ≃ₚₐ[ℂ] P4_41 β) ↔ (α - β) * (α * β - 1) = 0 := by
  rw [withPoissonBracket_a15_equiv_iff_lieEquiv]
  obtain ⟨eα⟩ := lie3Model_lieEquiv_a15 (.solvableDiag α)
  obtain ⟨eβ⟩ := lie3Model_lieEquiv_a15 (.solvableDiag β)
  have htr : Nonempty (a15LieSubalgebra (cocycleP4_41 α) ≃ₗ⁅ℂ⁆
      a15LieSubalgebra (cocycleP4_41 β)) ↔
      Nonempty (Lie3SolvableDiag α ≃ₗ⁅ℂ⁆ Lie3SolvableDiag β) :=
    ⟨fun ⟨f⟩ ↦ ⟨eα.trans (f.trans eβ.symm)⟩, fun ⟨f⟩ ↦ ⟨eα.symm.trans (f.trans eβ)⟩⟩
  rw [htr, lie3SolvableDiag_nonempty_lieEquiv_iff]

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{15}$ ($\mathcal{P}_{4,41}^\alpha$–$\mathcal{P}_{4,45}$). -/
theorem poissonModel4_equiv_iff_of_base_a15 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 14) (h₂ : m₂.baseIndex = 14) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_41 α ∧ m₂ = .p4_41 β ∧ (α - β) * (α * β - 1) = 0) := by
  have hex : ∀ {m : PoissonModel4}, m.baseIndex = 14 → ∃ k : Lie3Model, m = lie3ModelToA15 k := by
    intro m hm; cases m <;> first
      | exact ⟨.solvableDiag _, rfl⟩ | exact ⟨.solvableJordan, rfl⟩
      | exact ⟨.abelian, rfl⟩ | exact ⟨.heisenberg, rfl⟩
      | exact ⟨.sl2, rfl⟩ | cases hm
  obtain ⟨k₁, rfl⟩ := hex h₁; obtain ⟨k₂, rfl⟩ := hex h₂
  have heq_alg : Nonempty ((lie3ModelToA15 k₁).toAlg ≃ₚₐ[ℂ] (lie3ModelToA15 k₂).toAlg) ↔
      Nonempty (WithPoissonBracket (a15CocycleOfLie3Model k₁) ≃ₚₐ[ℂ]
        WithPoissonBracket (a15CocycleOfLie3Model k₂)) :=
    ⟨fun ⟨e⟩ ↦ ⟨(lie3ModelToA15EquivToAlg k₁).trans (e.trans (lie3ModelToA15EquivToAlg k₂).symm)⟩,
     fun ⟨e⟩ ↦ ⟨(lie3ModelToA15EquivToAlg k₁).symm.trans (e.trans (lie3ModelToA15EquivToAlg k₂))⟩⟩
  rw [heq_alg]
  constructor
  · intro heqv
    obtain ⟨f⟩ := (withPoissonBracket_a15_equiv_iff_lieEquiv
      (a15CocycleOfLie3Model k₁) (a15CocycleOfLie3Model k₂)).mp heqv
    obtain ⟨e₁⟩ := lie3Model_lieEquiv_a15 k₁; obtain ⟨e₂⟩ := lie3Model_lieEquiv_a15 k₂
    have hm := (lie3Model_nonempty_lieEquiv_iff k₁ k₂).mp ⟨e₁.trans (f.trans e₂.symm)⟩
    cases k₁ <;> cases k₂ <;> simp only at hm
    all_goals try exact Or.inl rfl
    exact Or.inr ⟨_, _, rfl, rfl, hm⟩
  · rintro (hm | ⟨α, β, hm1, hm2, hab⟩)
    · cases k₁ <;> cases k₂ <;> cases hm <;> exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · have hk1 : k₁ = .solvableDiag α := by cases k₁ <;> cases hm1; rfl
      have hk2 : k₂ = .solvableDiag β := by cases k₂ <;> cases hm2; rfl
      rw [hk1, hk2]; exact (p4_41_equiv_iff α β).mpr hab

/-! ### 4. Branch $\mathcal{A}_{16}$ ($e_1^2 = e_1, e_1 e_2 = e_2, e_1 e_3 = e_3, e_1 e_4 = e_4,
e_2^2 = e_3$): $\mathcal{P}_{4,46}$–$\mathcal{P}_{4,48}$ -/

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{16}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{2,4}, \alpha_2 \Delta_{2,4})$. -/
def a16Cocycle (α₁ α₂ : ℂ) : A16 →ₗ[ℂ] A16 →ₗ[ℂ] A16 :=
  vec4SkewBilin .a16 0 0 0 0 ⟨0, 0, α₁, α₂⟩ 0

@[simp] theorem a16Cocycle_e₂_e₄ (α₁ α₂ : ℂ) :
    a16Cocycle α₁ α₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, α₁, α₂⟩ := by
  change vec4SkewBilin .a16 _ _ _ _ _ _ _ _ = _; simp

@[simp] theorem a16Cocycle_x₁ (α₁ α₂ : ℂ) (x y : A16) : (a16Cocycle α₁ α₂ x y).x₁ = 0 := by
  change (vec4SkewBilin .a16 _ _ _ _ _ _ x y).x₁ = _; simp

@[simp] theorem a16Cocycle_x₂ (α₁ α₂ : ℂ) (x y : A16) : (a16Cocycle α₁ α₂ x y).x₂ = 0 := by
  change (vec4SkewBilin .a16 _ _ _ _ _ _ x y).x₂ = _; simp

@[simp] theorem a16Cocycle_x₃ (α₁ α₂ : ℂ) (x y : A16) :
    (a16Cocycle α₁ α₂ x y).x₃ = (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₁ := by
  change (vec4SkewBilin .a16 _ _ _ _ _ _ x y).x₃ = _; simp

@[simp] theorem a16Cocycle_x₄ (α₁ α₂ : ℂ) (x y : A16) :
    (a16Cocycle α₁ α₂ x y).x₄ = (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₂ := by
  change (vec4SkewBilin .a16 _ _ _ _ _ _ x y).x₄ = _; simp

/-- Every `a16Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{16}$. -/
theorem isPoissonCocycle_a16Cocycle (α₁ α₂ : ℂ) : IsPoissonCocycle ℂ (a16Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a16 0 0 0 0 ⟨0, 0, α₁, α₂⟩ 0)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp) (by ext <;> simp [vec4SkewBilin_right_e₁])
    (by ext <;> simp) (by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂] <;> ring)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄] <;> ring)

/-- Complete characterization of $Z^2(\mathcal{A}_{16}, \mathcal{A}_{16})$. -/
theorem mem_poissonTwoCocycles_a16_iff (θ : A16 →ₗ[ℂ] A16 →ₗ[ℂ] A16) :
    θ ∈ poissonTwoCocycles ℂ A16 ↔ ∃ α₁ α₂ : ℂ, θ = a16Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A16) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h23 := cocycle_mul_self_right hθ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ (by ext <;> simp)
    have hmul24 : (CommAssoc4Vec.e₂ : A16) * θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A16) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂
      rwa [hm, map_zero, LinearMap.zero_apply, hθ.map_self, zero_mul, zero_add, eq_comm] at hl
    have hx1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₁ = 0 := by
      have h := congrArg CommAssoc4Vec.x₂ hmul24
      rw [hθ.skew CommAssoc4Vec.e₄ CommAssoc4Vec.e₂] at h; simpa using h
    have hx2 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₂ = 0 := by
      have h := congrArg CommAssoc4Vec.x₃ hmul24
      rw [hθ.skew CommAssoc4Vec.e₄ CommAssoc4Vec.e₂] at h; simpa using h
    have h34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A16) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
      rw [hm] at hl; rw [hl]; ext <;> simp [hx1, hx2]
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₄⟩ := by ext <;> simp [hx1, hx2]
    refine ⟨(θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₃,
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
      cocycle_idempotent_left hθ h1, h23, hb24, h34]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a16Cocycle α₁ α₂

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{16}$ with $a_{22} \neq 0$
and $a_{44} \neq 0$. -/
noncomputable def autA16 (a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) :
    A16 ≃ₙₐ[ℂ] A16 :=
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
    (fun _ _ ↦ by ext <;> simp <;> ring)

@[simp] theorem autA16_apply (a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0)
    (x : A16) :
    autA16 a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ ha₂₂ ha₄₄ x =
      ⟨x.x₁, a₂₂ * x.x₂, a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ + a₃₄ * x.x₄,
        a₄₂ * x.x₂ + a₄₄ * x.x₄⟩ := by
  simp [autA16, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{16})$. -/
theorem exists_autA16_eq (φ : A16 ≃ₙₐ[ℂ] A16) :
    ∃ (a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0),
      φ = autA16 a₂₂ a₃₂ a₄₂ a₃₄ a₄₄ ha₂₂ ha₄₄ := by
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := map_left_unit φ (fun _ ↦ by ext <;> simp)
  have hsq0 : ∀ u : A16, u * u = 0 → (φ u).x₁ = 0 ∧ (φ u).x₂ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    have hx1 : (φ u).x₁ = 0 := mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0)
    exact ⟨hx1, mul_self_eq_zero.mp (by simpa [hx1] using congrArg CommAssoc4Vec.x₃ h0)⟩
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
    exact one_ne_zero (congrArg CommAssoc4Vec.x₃ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he30))
  have hφ_eq : ∀ x : A16, φ x = ⟨x.x₁, a₂₂ * x.x₂,
      a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ + a₃₄ * x.x₄, a₄₂ * x.x₂ + a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4]
    ext <;> simp <;> ring
  have ha₄₄ : a₄₄ ≠ 0 := fun h0 ↦ by
    have hv0 : φ ⟨0, 0, -((a₂₂ ^ 2)⁻¹ * a₃₄), 1⟩ = 0 := by
      rw [hφ_eq]; ext <;> simp [h0, mul_inv_cancel_left₀ (pow_ne_zero 2 ha₂₂)]
    exact one_ne_zero (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp hv0))
  refine ⟨a₂₂, a₃₂, a₄₂, a₃₄, a₄₄, ha₂₂, ha₄₄, ?_⟩
  ext x <;> rw [hφ_eq x, autA16_apply]

private theorem actCocycle_a16Cocycle_eq_iff (α₁ α₂ β₁ β₂ : ℂ) (φ : A16 ≃ₙₐ[ℂ] A16) :
    actCocycle (a16Cocycle α₁ α₂) φ = a16Cocycle β₁ β₂ ↔
      a16Cocycle α₁ α₂ (φ CommAssoc4Vec.e₂) (φ CommAssoc4Vec.e₄) = φ ⟨0, 0, β₁, β₂⟩ := by
  have hmem : actCocycle (a16Cocycle α₁ α₂) φ ∈ poissonTwoCocycles ℂ A16 :=
    actCocycle_mem_poissonTwoCocycles (isPoissonCocycle_a16Cocycle α₁ α₂) φ
  obtain ⟨γ₁, γ₂, hγ⟩ := (mem_poissonTwoCocycles_a16_iff _).mp hmem
  constructor
  · intro h
    have h24 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₂)) CommAssoc4Vec.e₄)
    simpa [actCocycle_apply] using h24
  · intro h24
    rw [hγ]
    have hγ24 : a16Cocycle γ₁ γ₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, β₁, β₂⟩ := by
      rw [← hγ, actCocycle_apply, h24, φ.symm_apply_apply]
    rw [a16Cocycle_e₂_e₄] at hγ24
    have h1 : γ₁ = β₁ := congrArg CommAssoc4Vec.x₃ hγ24
    have h2 : γ₂ = β₂ := congrArg CommAssoc4Vec.x₄ hγ24
    rw [h1, h2]

/-- Classification over $\mathcal{A}_{16}$: $\mathcal{P}_{4,46}$, $\mathcal{P}_{4,47}$, or
$\mathcal{P}_{4,48}$ (`baseIndex = 15`). -/
theorem exists_poissonModel4_equiv_of_base_a16 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A16) :
    ∃ m : PoissonModel4, m.baseIndex = 15 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a16_iff θ.1).mp θ.2
  by_cases h₂ : α₂ ≠ 0
  · let φ := autA16 α₂⁻¹ 0 0 (α₁ * α₂⁻¹) 1 (inv_ne_zero h₂) one_ne_zero
    have heq : P ≃ₚₐ[ℂ] P4_47 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_47) φ (by
        rw [hθ]
        have hc : cocycleP4_47.1 = a16Cocycle 0 1 := by rw [cocycleP4_47_val]; ext x y <;> simp
        rw [hc, actCocycle_a16Cocycle_eq_iff]
        ext
        · simp [φ]
        · simp [φ]
        · simp [φ]; ring
        · simp only [φ, autA16_apply, a16Cocycle_x₄, CommAssoc4Vec.e₂_x₂,
            CommAssoc4Vec.e₂_x₄, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₄,
            mul_one, mul_zero, sub_zero, add_zero, zero_add]
          exact inv_mul_cancel₀ h₂)).symm
    exact ⟨.p4_47, rfl, ⟨heq⟩⟩
  · push Not at h₂; subst h₂
    by_cases h₁ : α₁ ≠ 0
    · let φ := autA16 1 0 0 0 α₁⁻¹ one_ne_zero (inv_ne_zero h₁)
      have heq : P ≃ₚₐ[ℂ] P4_48 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_48) φ (by
          rw [hθ]
          have hc : cocycleP4_48.1 = a16Cocycle 1 0 := by rw [cocycleP4_48_val]; ext x y <;> simp
          rw [hc, actCocycle_a16Cocycle_eq_iff]
          ext <;> simp [φ, inv_mul_cancel₀ h₁])).symm
      exact ⟨.p4_48, rfl, ⟨heq⟩⟩
    · push Not at h₁; subst h₁
      exact ⟨.p4_46, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_46)
        (NonUnitalAlgEquiv.refl ℂ A16)
        (by rw [actCocycle_refl, hθ, cocycleP4_46_val]; ext x y <;> simp)).symm⟩⟩

/-- Pairwise non-isomorphism across all models over $\mathcal{A}_{16}$
($\mathcal{P}_{4,46}, \mathcal{P}_{4,47}, \mathcal{P}_{4,48}$). -/
theorem poissonModel4_equiv_iff_of_base_a16 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 15) (h₂ : m₂.baseIndex = 15) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have hcases : ∀ {m : PoissonModel4}, m.baseIndex = 15 →
      m = .p4_46 ∨ m = .p4_47 ∨ m = .p4_48 := by
    intro m hm; cases m <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases hm
  have rel : ∀ {α₁ α₂ β₁ β₂ : ℂ} (φ : A16 ≃ₙₐ[ℂ] A16),
      actCocycle (a16Cocycle α₁ α₂) φ = a16Cocycle β₁ β₂ →
      (α₂ = 0 ↔ β₂ = 0) ∧ ((α₁ = 0 ∧ α₂ = 0) ↔ (β₁ = 0 ∧ β₂ = 0)) := by
    intro α₁ α₂ β₁ β₂ φ hact
    obtain ⟨a₂₂, a₃₂, a₄₂, a₃₄, a₄₄, ha₂₂, ha₄₄, rfl⟩ := exists_autA16_eq φ
    rw [actCocycle_a16Cocycle_eq_iff] at hact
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
  have c46 : cocycleP4_46.1 = a16Cocycle 0 0 := by rw [cocycleP4_46_val]; ext x y <;> simp
  have c47 : cocycleP4_47.1 = a16Cocycle 0 1 := by rw [cocycleP4_47_val]; ext x y <;> simp
  have c48 : cocycleP4_48.1 = a16Cocycle 1 0 := by rw [cocycleP4_48_val]; ext x y <;> simp
  have n46_47 : ¬ Nonempty (P4_46 ≃ₚₐ[ℂ] P4_47) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c46, c47] at hφ; exact absurd ((rel φ hφ).1.mp rfl) one_ne_zero
  have n46_48 : ¬ Nonempty (P4_46 ≃ₚₐ[ℂ] P4_48) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c46, c48] at hφ; exact absurd ((rel φ hφ).2.mp ⟨rfl, rfl⟩).1 one_ne_zero
  have n47_48 : ¬ Nonempty (P4_47 ≃ₚₐ[ℂ] P4_48) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c47, c48] at hφ; exact absurd ((rel φ hφ).1.mpr rfl) one_ne_zero
  constructor
  · intro heqv
    rcases hcases h₁ with rfl | rfl | rfl <;> rcases hcases h₂ with rfl | rfl | rfl
    · rfl
    · exact absurd heqv n46_47
    · exact absurd heqv n46_48
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ n46_47
    · rfl
    · exact absurd heqv n47_48
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ n46_48
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ n47_48
    · rfl
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

/-! ### 5. Branch $\mathcal{A}_{18}$ ($e_1^2 = e_1, e_1 e_2 = e_2, e_1 e_3 = e_3, e_1 e_4 = e_4,
e_2^2 = e_4, e_3^2 = e_4$): $\mathcal{P}_{4,50}^\alpha$ -/

/-- Complete characterization of $Z^2(\mathcal{A}_{18}, \mathcal{A}_{18})$: every Poisson
$2$-cocycle has the form `(cocycleP4_50 α).1`. -/
theorem mem_poissonTwoCocycles_a18_iff (θ : A18 →ₗ[ℂ] A18 →ₗ[ℂ] A18) :
    θ ∈ poissonTwoCocycles ℂ A18 ↔ ∃ α : ℂ, θ = (cocycleP4_50 α).1 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A18) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h24 := cocycle_mul_self_right hθ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ (by ext <;> simp)
    have h34 := cocycle_mul_self_right hθ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ (by ext <;> simp)
    have hm23 : (CommAssoc4Vec.e₂ : A18) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
    have hl2 := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₂
    rw [hm23, map_zero, LinearMap.zero_apply, hθ.map_self, zero_mul, zero_add] at hl2
    have hx1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₁ = 0 := by
      have h := congrArg CommAssoc4Vec.x₂ hl2
      rw [hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂] at h; simpa using h
    have hx2 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂ = 0 := by
      have h := congrArg CommAssoc4Vec.x₄ hl2
      rw [hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂] at h; simpa using h
    have hl3 := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₃
    rw [hm23, map_zero, LinearMap.zero_apply, hθ.map_self, mul_zero, add_zero] at hl3
    have hx3 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₃ = 0 := by
      simpa using (congrArg CommAssoc4Vec.x₄ hl3).symm
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ =
        (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₄ • CommAssoc4Vec.e₄ := by
      ext <;> simp [hx1, hx2, hx3]
    refine ⟨(θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₄, ?_⟩
    conv_lhs =>
      rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
        cocycle_idempotent_left hθ h1, hb23, h24, h34]
    rw [cocycleP4_50_val]
  · rintro ⟨α, rfl⟩; exact (cocycleP4_50 α).2

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{18}$ with $\epsilon^2 = 1$
and $a_{22}^2 + a_{32}^2 \neq 0$. -/
noncomputable def autA18 (ε a₂₂ a₃₂ a₄₂ a₄₃ : ℂ) (hε : ε ^ 2 = 1)
    (hs : a₂₂ ^ 2 + a₃₂ ^ 2 ≠ 0) : A18 ≃ₙₐ[ℂ] A18 :=
  let s := a₂₂ ^ 2 + a₃₂ ^ 2
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, a₂₂ * x.x₂ - ε * a₃₂ * x.x₃, a₃₂ * x.x₂ + ε * a₂₂ * x.x₃,
      a₄₂ * x.x₂ + a₄₃ * x.x₃ + s * x.x₄⟩)
    (fun y ↦
      let x₂ := s⁻¹ * (a₂₂ * y.x₂ + a₃₂ * y.x₃)
      let x₃ := s⁻¹ * ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃)
      ⟨y.x₁, x₂, x₃, s⁻¹ * (y.x₄ - a₄₂ * x₂ - a₄₃ * x₃)⟩)
    (fun x ↦ by
      have hx2 : s⁻¹ * (a₂₂ * (a₂₂ * x.x₂ - ε * a₃₂ * x.x₃) +
          a₃₂ * (a₃₂ * x.x₂ + ε * a₂₂ * x.x₃)) = x.x₂ := by
        rw [show a₂₂ * (a₂₂ * x.x₂ - ε * a₃₂ * x.x₃) +
          a₃₂ * (a₃₂ * x.x₂ + ε * a₂₂ * x.x₃) = s * x.x₂ by ring, inv_mul_cancel_left₀ hs]
      have hx3 : s⁻¹ * ε * (-a₃₂ * (a₂₂ * x.x₂ - ε * a₃₂ * x.x₃) +
          a₂₂ * (a₃₂ * x.x₂ + ε * a₂₂ * x.x₃)) = x.x₃ := by
        have h : ε * (-a₃₂ * (a₂₂ * x.x₂ - ε * a₃₂ * x.x₃) +
            a₂₂ * (a₃₂ * x.x₂ + ε * a₂₂ * x.x₃)) = s * x.x₃ := by
          linear_combination s * x.x₃ * hε
        rw [mul_assoc, h, inv_mul_cancel_left₀ hs]
      refine CommAssoc4Vec.ext rfl hx2 hx3 ?_
      dsimp only; rw [hx2, hx3,
        show a₄₂ * x.x₂ + a₄₃ * x.x₃ + s * x.x₄ - a₄₂ * x.x₂ - a₄₃ * x.x₃ = s * x.x₄ by ring,
        inv_mul_cancel_left₀ hs])
    (fun y ↦ by
      have hx2 : a₂₂ * (s⁻¹ * (a₂₂ * y.x₂ + a₃₂ * y.x₃)) -
          ε * a₃₂ * (s⁻¹ * ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃)) = y.x₂ := by
        apply mul_left_cancel₀ hs
        have h1 : s * (a₂₂ * (s⁻¹ * (a₂₂ * y.x₂ + a₃₂ * y.x₃))) =
            a₂₂ * (a₂₂ * y.x₂ + a₃₂ * y.x₃) := by
          rw [mul_left_comm, ← mul_assoc s, mul_inv_cancel₀ hs, one_mul]
        have h2 : s * (ε * a₃₂ * (s⁻¹ * ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃))) =
            ε * a₃₂ * (ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃)) := by
          rw [mul_left_comm, ← mul_assoc s, ← mul_assoc s, mul_inv_cancel₀ hs, one_mul]
        rw [mul_sub, h1, h2]; linear_combination -a₃₂ * (-a₃₂ * y.x₂ + a₂₂ * y.x₃) * hε
      have hx3 : a₃₂ * (s⁻¹ * (a₂₂ * y.x₂ + a₃₂ * y.x₃)) +
          ε * a₂₂ * (s⁻¹ * ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃)) = y.x₃ := by
        apply mul_left_cancel₀ hs
        have h1 : s * (a₃₂ * (s⁻¹ * (a₂₂ * y.x₂ + a₃₂ * y.x₃))) =
            a₃₂ * (a₂₂ * y.x₂ + a₃₂ * y.x₃) := by
          rw [mul_left_comm, ← mul_assoc s, mul_inv_cancel₀ hs, one_mul]
        have h2 : s * (ε * a₂₂ * (s⁻¹ * ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃))) =
            ε * a₂₂ * (ε * (-a₃₂ * y.x₂ + a₂₂ * y.x₃)) := by
          rw [mul_left_comm, ← mul_assoc s, ← mul_assoc s, mul_inv_cancel₀ hs, one_mul]
        rw [mul_add, h1, h2]; linear_combination a₂₂ * (-a₃₂ * y.x₂ + a₂₂ * y.x₃) * hε
      refine CommAssoc4Vec.ext rfl hx2 hx3 ?_
      dsimp only; rw [mul_inv_cancel_left₀ hs]; ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun x y ↦ by
      ext; · simp
      · simp; ring
      · simp; ring
      · dsimp only [s]; simp only [CommAssoc4Vec.mul_a18]
        linear_combination -((a₂₂ ^ 2 + a₃₂ ^ 2) * x.x₃ * y.x₃) * hε)

@[simp] theorem autA18_apply (ε a₂₂ a₃₂ a₄₂ a₄₃ : ℂ) (hε : ε ^ 2 = 1)
    (hs : a₂₂ ^ 2 + a₃₂ ^ 2 ≠ 0) (x : A18) :
    autA18 ε a₂₂ a₃₂ a₄₂ a₄₃ hε hs x =
      ⟨x.x₁, a₂₂ * x.x₂ - ε * a₃₂ * x.x₃, a₃₂ * x.x₂ + ε * a₂₂ * x.x₃,
        a₄₂ * x.x₂ + a₄₃ * x.x₃ + (a₂₂ ^ 2 + a₃₂ ^ 2) * x.x₄⟩ := by
  simp [autA18, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{18})$. -/
theorem exists_autA18_eq (φ : A18 ≃ₙₐ[ℂ] A18) :
    ∃ (ε a₂₂ a₃₂ a₄₂ a₄₃ : ℂ) (hε : ε ^ 2 = 1) (hs : a₂₂ ^ 2 + a₃₂ ^ 2 ≠ 0),
      φ = autA18 ε a₂₂ a₃₂ a₄₂ a₄₃ hε hs := by
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := map_left_unit φ (fun _ ↦ by ext <;> simp)
  have hcube0 : ∀ (ψ : A18 ≃ₙₐ[ℂ] A18) (u : A18), u * (u * u) = 0 → (ψ u).x₁ = 0 :=
      fun ψ u hu ↦ by
    have h0 : ψ u * (ψ u * ψ u) = 0 := by rw [← map_mul, ← map_mul, hu, map_zero]
    have h1 : (ψ u).x₁ * ((ψ u).x₁ * (ψ u).x₁) = 0 := by
      have h := congrArg CommAssoc4Vec.x₁ h0
      simp only [CommAssoc4Vec.mul_a18, CommAssoc4Vec.zero_x₁] at h; exact h
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact mul_self_eq_zero.mp h
  have he2_1 := hcube0 φ CommAssoc4Vec.e₂ (by ext <;> simp)
  have he3_1 := hcube0 φ CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_1 := hcube0 φ CommAssoc4Vec.e₄ (by ext <;> simp)
  have hs2_1 := hcube0 φ.symm CommAssoc4Vec.e₂ (by ext <;> simp)
  have hs3_1 := hcube0 φ.symm CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_mul2 : φ CommAssoc4Vec.e₄ * CommAssoc4Vec.e₂ = 0 := by
    rw [← φ.apply_symm_apply CommAssoc4Vec.e₂, ← map_mul,
      show (CommAssoc4Vec.e₄ : A18) * φ.symm CommAssoc4Vec.e₂ = 0 by ext <;> simp [hs2_1], map_zero]
  have he4_mul3 : φ CommAssoc4Vec.e₄ * CommAssoc4Vec.e₃ = 0 := by
    rw [← φ.apply_symm_apply CommAssoc4Vec.e₃, ← map_mul,
      show (CommAssoc4Vec.e₄ : A18) * φ.symm CommAssoc4Vec.e₃ = 0 by ext <;> simp [hs3_1], map_zero]
  have he4_2 : (φ CommAssoc4Vec.e₄).x₂ = 0 := by simpa using congrArg CommAssoc4Vec.x₄ he4_mul2
  have he4_3 : (φ CommAssoc4Vec.e₄).x₃ = 0 := by simpa using congrArg CommAssoc4Vec.x₄ he4_mul3
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂; let a₃₂ := (φ CommAssoc4Vec.e₂).x₃
  let a₄₂ := (φ CommAssoc4Vec.e₂).x₄; let a₂₃ := (φ CommAssoc4Vec.e₃).x₂
  let a₃₃ := (φ CommAssoc4Vec.e₃).x₃; let a₄₃ := (φ CommAssoc4Vec.e₃).x₄
  let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he4 : φ CommAssoc4Vec.e₄ = ⟨0, 0, 0, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, he4_3, a₄₄]
  have ha₄₄ : a₄₄ ≠ 0 := fun h0 ↦ by
    have he40 : φ CommAssoc4Vec.e₄ = 0 := by rw [he4, h0]; ext <;> simp
    exact one_ne_zero (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he40))
  have hsq2 : φ CommAssoc4Vec.e₂ * φ CommAssoc4Vec.e₂ = φ CommAssoc4Vec.e₄ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have hsq3 : φ CommAssoc4Vec.e₃ * φ CommAssoc4Vec.e₃ = φ CommAssoc4Vec.e₄ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have hm23 : φ CommAssoc4Vec.e₂ * φ CommAssoc4Vec.e₃ = 0 := by
    rw [← map_mul, show (CommAssoc4Vec.e₂ : A18) * CommAssoc4Vec.e₃ = 0 by ext <;> simp, map_zero]
  have eq_s2 : a₂₂ ^ 2 + a₃₂ ^ 2 = a₄₄ := by
    have h := congrArg CommAssoc4Vec.x₄ hsq2
    simp only [CommAssoc4Vec.mul_a18, he2_1] at h; linear_combination h
  have eq_s3 : a₂₃ ^ 2 + a₃₃ ^ 2 = a₄₄ := by
    have h := congrArg CommAssoc4Vec.x₄ hsq3
    simp only [CommAssoc4Vec.mul_a18, he3_1] at h; linear_combination h
  have eq_orth : a₂₂ * a₂₃ + a₃₂ * a₃₃ = 0 := by
    have h := congrArg CommAssoc4Vec.x₄ hm23
    simp only [CommAssoc4Vec.mul_a18, he2_1, he3_1, CommAssoc4Vec.zero_x₄] at h
    linear_combination h
  have hs : a₂₂ ^ 2 + a₃₂ ^ 2 ≠ 0 := eq_s2.symm ▸ ha₄₄
  let ε := a₄₄⁻¹ * (a₂₂ * a₃₃ - a₃₂ * a₂₃)
  have hD_sq : (a₂₂ * a₃₃ - a₃₂ * a₂₃) ^ 2 = a₄₄ ^ 2 := by
    linear_combination (a₂₃ ^ 2 + a₃₃ ^ 2) * eq_s2 + a₄₄ * eq_s3 -
      (a₂₂ * a₂₃ + a₃₂ * a₃₃) * eq_orth
  have hε : ε ^ 2 = 1 := by
    dsimp only [ε]; rw [mul_pow, hD_sq, ← mul_pow, inv_mul_cancel₀ ha₄₄, one_pow]
  have ha₂₃ : a₂₃ = -ε * a₃₂ := by
    apply mul_left_cancel₀ ha₄₄
    have h1 : a₄₄ * (-ε * a₃₂) = -a₃₂ * (a₂₂ * a₃₃ - a₃₂ * a₂₃) := by
      dsimp only [ε]; rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel_left₀ ha₄₄]; ring
    rw [h1]; linear_combination -a₂₃ * eq_s2 + a₂₂ * eq_orth
  have ha₃₃ : a₃₃ = ε * a₂₂ := by
    apply mul_left_cancel₀ ha₄₄
    have h1 : a₄₄ * (ε * a₂₂) = a₂₂ * (a₂₂ * a₃₃ - a₃₂ * a₂₃) := by
      dsimp only [ε]; rw [← mul_assoc, mul_inv_cancel_left₀ ha₄₄]; ring
    rw [h1]; linear_combination -a₃₃ * eq_s2 + a₃₂ * eq_orth
  have he2 : φ CommAssoc4Vec.e₂ = ⟨0, a₂₂, a₃₂, a₄₂⟩ := by ext <;> simp [he2_1, a₂₂, a₃₂, a₄₂]
  have he3 : φ CommAssoc4Vec.e₃ = ⟨0, -ε * a₃₂, ε * a₂₂, a₄₃⟩ := by
    ext <;> simp [he3_1, ← ha₂₃, ← ha₃₃, a₂₃, a₃₃, a₄₃]
  refine ⟨ε, a₂₂, a₃₂, a₄₂, a₄₃, hε, hs, NonUnitalAlgEquiv.ext fun x ↦ ?_⟩
  conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4,
    autA18_apply]
  ext
  · simp
  · simp; ring
  · simp; ring
  · simp [eq_s2]; ring

/-- Classification over $\mathcal{A}_{18}$: $\mathcal{P}_{4,50}^\alpha$ (`baseIndex = 17`). -/
theorem exists_poissonModel4_equiv_of_base_a18 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A18) :
    ∃ m : PoissonModel4, m.baseIndex = 17 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α, hθ⟩ := (mem_poissonTwoCocycles_a18_iff θ.1).mp θ.2
  exact ⟨.p4_50 α, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_50 α)
    (NonUnitalAlgEquiv.refl ℂ A18) (by rw [actCocycle_refl, hθ])).symm⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,50}^\alpha$:
$\mathcal{P}_{4,50}^\alpha \cong \mathcal{P}_{4,50}^\beta$ if and only if
$\alpha^2 = \beta^2$. -/
theorem p4_50_equiv_iff (α β : ℂ) :
    Nonempty (P4_50 α ≃ₚₐ[ℂ] P4_50 β) ↔ α ^ 2 = β ^ 2 := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ε, a₂₂, a₃₂, a₄₂, a₄₃, hε, hs, rfl⟩ := exists_autA18_eq φ
    have h23 := congrArg (autA18 ε a₂₂ a₃₂ a₄₂ a₄₃ hε hs) (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₂)) CommAssoc4Vec.e₃)
    simp only [actCocycle_apply, NonUnitalAlgEquiv.apply_symm_apply] at h23
    have hx4 : (a₂₂ * (ε * a₂₂) - a₃₂ * (-ε * a₃₂)) * α = (a₂₂ ^ 2 + a₃₂ ^ 2) * β := by
      have h := congrArg CommAssoc4Vec.x₄ h23
      simp only [cocycleP4_50_val, autA18_apply, vec4SkewBilin_e₂_e₃,
        CommAssoc4Vec.zero_x₄, CommAssoc4Vec.smul_x₂, CommAssoc4Vec.smul_x₃,
        CommAssoc4Vec.smul_x₄, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₃, CommAssoc4Vec.e₄_x₄,
        mul_zero, sub_zero, add_zero, zero_add,
        vec4SkewBilin_x₄, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃,
        CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃] at h
      linear_combination h
    have hrel : ε * α = β := mul_left_cancel₀ hs (by linear_combination hx4)
    rw [← hrel, mul_pow, hε, one_mul]
  · intro hsq
    have hfac : (β - α) * (β + α) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hab : α = β := (sub_eq_zero.mp h1).symm
      subst hab; exact ⟨NonUnitalAlgEquiv.refl ℂ A18, actCocycle_refl _⟩
    · have hab : β = -α := eq_neg_of_add_eq_zero_left h2
      subst hab
      let φ := autA18 (-1) 1 0 0 0 (by norm_num) (by norm_num)
      refine ⟨φ, LinearMap.ext₂ fun x y ↦ ?_⟩
      rw [actCocycle_apply]
      have hval : (cocycleP4_50 α).1 (φ x) (φ y) = φ ((cocycleP4_50 (-α)).1 x y) := by
        ext <;> simp [φ, cocycleP4_50_val]; ring
      rw [hval, φ.symm_apply_apply]

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{18}$ ($\mathcal{P}_{4,50}^\alpha$). -/
theorem poissonModel4_equiv_iff_of_base_a18 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 17) (h₂ : m₂.baseIndex = 17) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_50 α ∧ m₂ = .p4_50 β ∧ α ^ 2 = β ^ 2) := by
  have hc : ∀ {m : PoissonModel4}, m.baseIndex = 17 → ∃ α : ℂ, m = .p4_50 α := by
    intro m hm; cases m <;> first | exact ⟨_, rfl⟩ | cases hm
  obtain ⟨α, rfl⟩ := hc h₁; obtain ⟨β, rfl⟩ := hc h₂
  constructor
  · intro heqv; exact Or.inr ⟨α, β, rfl, rfl, (p4_50_equiv_iff α β).mp heqv⟩
  · rintro (hm | ⟨α, β, hm1, hm2, hab⟩)
    · rw [hm]; exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · cases hm1; cases hm2; exact (p4_50_equiv_iff α β).mpr hab

end Papers.arxiv_2410_07957
