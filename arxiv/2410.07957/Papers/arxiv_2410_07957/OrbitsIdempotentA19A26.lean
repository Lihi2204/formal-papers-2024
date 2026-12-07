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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Poisson $2$-Cocycles and Automorphism Orbits over $\mathcal{A}_{19}$–$\mathcal{A}_{26}$
  and $\mathcal{A}_{30}$

This module formalizes the non-nilpotent commutative associative branches $\mathcal{A}_{19}$
through $\mathcal{A}_{26}$ together with $\mathcal{A}_{30}$ (`baseIndex ∈ {18, …, 25, 29}`,
covering the models $\mathcal{P}_{4,51}$–$\mathcal{P}_{4,61}$ and $\mathcal{P}_{4,71}$) of the
classification of four-dimensional complex Poisson algebras from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a19_iff`, `a20`, `a22`, `a24`, `a26`, `a30`:
  vanishing of $Z^2(\mathcal{P}, \mathcal{P})$ and unique-orbit classification
  (`exists_poissonModel4_equiv_of_base_a19`, `a20`, `a22`, `a24`, `a26`, `a30`, with pairwise
  `iff`s) for $\mathcal{P}_{4,51}, \mathcal{P}_{4,52}, \mathcal{P}_{4,55}, \mathcal{P}_{4,58},
  \mathcal{P}_{4,61}, \mathcal{P}_{4,71}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a21_iff`,
  `Papers.«arxiv-2410.07957».exists_autA21_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a21`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a21`: cocycles, automorphisms, and
  two-orbit classification ($\mathcal{P}_{4,53}, \mathcal{P}_{4,54}$) over $\mathcal{A}_{21}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a23_iff`,
  `Papers.«arxiv-2410.07957».exists_autA23_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a23`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a23`: cocycles, automorphisms, and
  two-orbit classification ($\mathcal{P}_{4,56}, \mathcal{P}_{4,57}$) over $\mathcal{A}_{23}$.
* `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a25_iff`,
  `Papers.«arxiv-2410.07957».exists_autA25_eq`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a25`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a25`: cocycles, automorphisms, and
  two-orbit classification ($\mathcal{P}_{4,59}, \mathcal{P}_{4,60}$) over $\mathcal{A}_{25}$.

## Source correspondence

* Section 4, cases $(\mathcal{P}, \cdot) = \mathcal{A}_{19}, \dots, \mathcal{A}_{26}$ and
  $\mathcal{A}_{30}$ (lines 2434–2536 and 2657–2660 of `Poisson_algebras.tex`), proving the
  corresponding part of Theorem 3.2 (`\label{main}`, lines 698–739, 794–796).

## Formalization notes

None in the $\mathcal{A}_{19}$–$\mathcal{A}_{26}$ and $\mathcal{A}_{30}$ branches.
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

/-! ### 1. Zero-cocycle branches $\mathcal{A}_{19}, \mathcal{A}_{20}, \mathcal{A}_{22},
\mathcal{A}_{24}, \mathcal{A}_{26}, \mathcal{A}_{30}$ -/

/-- Complete characterization of $Z^2(\mathcal{A}_{19}, \mathcal{A}_{19}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a19_iff (θ : A19 →ₗ[ℂ] A19 →ₗ[ℂ] A19) :
    θ ∈ poissonTwoCocycles ℂ A19 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A19) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h2 : (CommAssoc4Vec.e₂ : A19) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
  have h3 : (CommAssoc4Vec.e₃ : A19) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₃ := by ext <;> simp
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2, cocycle_idempotent_left hθ h2,
    cocycle_idempotent_left hθ h3, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{19}$: unique model $\mathcal{P}_{4,51}$ (`baseIndex = 18`). -/
theorem exists_poissonModel4_equiv_of_base_a19 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A19) :
    ∃ m : PoissonModel4, m.baseIndex = 18 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_51, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a19_iff θ).mp hθ) cocycleP4_51 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{19}$ ($\mathcal{P}_{4,51}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a19 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 18) (h₂ : m₂.baseIndex = 18) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_51 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{20}, \mathcal{A}_{20}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a20_iff (θ : A20 →ₗ[ℂ] A20 →ₗ[ℂ] A20) :
    θ ∈ poissonTwoCocycles ℂ A20 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A20) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h2 : (CommAssoc4Vec.e₂ : A20) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
  have h34 := cocycle_peirce_one_zero hθ h2 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    (by ext <;> simp) (by ext <;> simp)
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2, cocycle_idempotent_left hθ h2,
    h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{20}$: unique model $\mathcal{P}_{4,52}$ (`baseIndex = 19`). -/
theorem exists_poissonModel4_equiv_of_base_a20 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A20) :
    ∃ m : PoissonModel4, m.baseIndex = 19 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_52, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a20_iff θ).mp hθ) cocycleP4_52 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{20}$ ($\mathcal{P}_{4,52}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a20 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 19) (h₂ : m₂.baseIndex = 19) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_52 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{22}, \mathcal{A}_{22}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a22_iff (θ : A22 →ₗ[ℂ] A22 →ₗ[ℂ] A22) :
    θ ∈ poissonTwoCocycles ℂ A22 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A22) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h23 := cocycle_mul_self_right hθ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ (by ext <;> simp)
  have h24 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    (by ext <;> simp) (by ext <;> simp)
  have h34 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    (by ext <;> simp) (by ext <;> simp)
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, h23, h24, h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{22}$: unique model $\mathcal{P}_{4,55}$ (`baseIndex = 21`). -/
theorem exists_poissonModel4_equiv_of_base_a22 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A22) :
    ∃ m : PoissonModel4, m.baseIndex = 21 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_55, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a22_iff θ).mp hθ) cocycleP4_55 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{22}$ ($\mathcal{P}_{4,55}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a22 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 21) (h₂ : m₂.baseIndex = 21) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_55 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{24}, \mathcal{A}_{24}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a24_iff (θ : A24 →ₗ[ℂ] A24 →ₗ[ℂ] A24) :
    θ ∈ poissonTwoCocycles ℂ A24 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A24) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h2 : (CommAssoc4Vec.e₂ : A24) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
  have h34 := cocycle_mul_self_right hθ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ (by ext <;> simp)
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2, cocycle_idempotent_left hθ h2,
    h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{24}$: unique model $\mathcal{P}_{4,58}$ (`baseIndex = 23`). -/
theorem exists_poissonModel4_equiv_of_base_a24 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A24) :
    ∃ m : PoissonModel4, m.baseIndex = 23 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_58, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a24_iff θ).mp hθ) cocycleP4_58 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{24}$ ($\mathcal{P}_{4,58}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a24 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 23) (h₂ : m₂.baseIndex = 23) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_58 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{26}, \mathcal{A}_{26}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a26_iff (θ : A26 →ₗ[ℂ] A26 →ₗ[ℂ] A26) :
    θ ∈ poissonTwoCocycles ℂ A26 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A26) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h23 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₃
    (by ext <;> simp) (by ext <;> simp)
  have h24 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    (by ext <;> simp) (by ext <;> simp)
  have h34 := cocycle_mul_self_right hθ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ (by ext <;> simp)
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, h23, h24, h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{26}$: unique model $\mathcal{P}_{4,61}$ (`baseIndex = 25`). -/
theorem exists_poissonModel4_equiv_of_base_a26 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A26) :
    ∃ m : PoissonModel4, m.baseIndex = 25 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_61, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a26_iff θ).mp hθ) cocycleP4_61 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{26}$ ($\mathcal{P}_{4,61}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a26 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 25) (h₂ : m₂.baseIndex = 25) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_61 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-- Complete characterization of $Z^2(\mathcal{A}_{30}, \mathcal{A}_{30}) = \{0\}$. -/
theorem mem_poissonTwoCocycles_a30_iff (θ : A30 →ₗ[ℂ] A30 →ₗ[ℂ] A30) :
    θ ∈ poissonTwoCocycles ℂ A30 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ isPoissonCocycle_zero⟩
  have h1 : (CommAssoc4Vec.e₁ : A30) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
  have h23 := cocycle_mul_self_right hθ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ (by ext <;> simp)
  have h42 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ = 0 := by
    have hm : (CommAssoc4Vec.e₂ : A30) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by ext <;> simp
    have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ CommAssoc4Vec.e₂
    rwa [hm, hθ.map_self, hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂, h23, neg_zero,
      zero_mul, mul_zero, add_zero] at hl
  have h24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, h42, neg_zero]
  have h34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
    have hm : (CommAssoc4Vec.e₂ : A30) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
    have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
    rwa [hm, h24, zero_mul, mul_zero, add_zero] at hl
  rw [hθ.eq_vec4SkewBilin, cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
    cocycle_idempotent_left hθ h1, h23, h24, h34, vec4SkewBilin_zero]

/-- Classification over $\mathcal{A}_{30}$: unique model $\mathcal{P}_{4,71}$ (`baseIndex = 29`). -/
theorem exists_poissonModel4_equiv_of_base_a30 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A30) :
    ∃ m : PoissonModel4, m.baseIndex = 29 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) :=
  ⟨.p4_71, rfl, nonempty_equiv_of_cocycle_eq_zero e
    (fun θ hθ ↦ (mem_poissonTwoCocycles_a30_iff θ).mp hθ) cocycleP4_71 rfl⟩

/-- Pairwise equivalence over $\mathcal{A}_{30}$ ($\mathcal{P}_{4,71}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a30 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 29) (h₂ : m₂.baseIndex = 29) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  unique_model_iff .p4_71 (fun m hm ↦ by cases m <;> first | rfl | cases hm) h₁ h₂

/-! ### 2. Two-orbit branches $\mathcal{A}_{21}, \mathcal{A}_{23}, \mathcal{A}_{25}$ -/

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{21}$ corresponding to
$\theta = (0, \alpha_1 \Delta_{2,3}, \alpha_2 \Delta_{2,3}, 0)$. -/
def a21Cocycle (α₁ α₂ : ℂ) : A21 →ₗ[ℂ] A21 →ₗ[ℂ] A21 :=
  vec4SkewBilin .a21 0 0 0 ⟨0, α₁, α₂, 0⟩ 0 0

@[simp] theorem a21Cocycle_apply (α₁ α₂ : ℂ) (x y : A21) :
    a21Cocycle α₁ α₂ x y = (x.x₂ * y.x₃ - x.x₃ * y.x₂) • (⟨0, α₁, α₂, 0⟩ : A21) := by
  change vec4SkewBilin .a21 0 0 0 ⟨0, α₁, α₂, 0⟩ 0 0 x y = _
  rw [vec4SkewBilin_apply]; simp only [smul_zero, zero_add, add_zero]

/-- Every `a21Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{21}$. -/
theorem isPoissonCocycle_a21Cocycle (α₁ α₂ : ℂ) : IsPoissonCocycle ℂ (a21Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a21 0 0 0 ⟨0, α₁, α₂, 0⟩ 0 0)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp [vec4SkewBilin_right_e₁]) (by ext <;> simp)
    (by ext <;> simp) (by ext <;> simp)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂] <;> ring)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃] <;> ring)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{21}, \mathcal{A}_{21})$. -/
theorem mem_poissonTwoCocycles_a21_iff (θ : A21 →ₗ[ℂ] A21 →ₗ[ℂ] A21) :
    θ ∈ poissonTwoCocycles ℂ A21 ↔ ∃ α₁ α₂ : ℂ, θ = a21Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A21) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h24 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
      (by ext <;> simp) (by ext <;> simp)
    have h34 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
      (by ext <;> simp) (by ext <;> simp)
    have hx1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₁ = 0 := by
      have hm : (CommAssoc4Vec.e₂ : A21) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₂
        (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      simp only [CommAssoc4Vec.add_x₂, CommAssoc4Vec.mul_a21, CommAssoc4Vec.zero_x₂,
        CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl :
        2 * (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₁ = 0)).resolve_left two_ne_zero
    have hx4 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₄ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₃
      have he12 : (CommAssoc4Vec.e₁ : A21) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
      rw [he12] at hm; simpa using (congrArg CommAssoc4Vec.x₄ hm).symm
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ =
        ⟨0, (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂,
            (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₃, 0⟩ := by ext <;> simp [hx1, hx4]
    refine ⟨(θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂,
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₃, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
      cocycle_idempotent_left hθ h1, hb23, h24, h34]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a21Cocycle α₁ α₂

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{21}$ fixing $e_1$, acting
by an invertible $2 \times 2$ matrix on $(e_2, e_3)$, and scaling $e_4$ by $a_{44} \neq 0$. -/
noncomputable def autA21 (a₂₂ a₂₃ a₃₂ a₃₃ a₄₄ : ℂ)
    (hdet : a₂₂ * a₃₃ - a₂₃ * a₃₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) : A21 ≃ₙₐ[ℂ] A21 :=
  let d := a₂₂ * a₃₃ - a₂₃ * a₃₂
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, a₂₂ * x.x₂ + a₂₃ * x.x₃, a₃₂ * x.x₂ + a₃₃ * x.x₃, a₄₄ * x.x₄⟩)
    (fun y ↦ ⟨y.x₁, d⁻¹ * (a₃₃ * y.x₂ - a₂₃ * y.x₃), d⁻¹ * (-a₃₂ * y.x₂ + a₂₂ * y.x₃),
      a₄₄⁻¹ * y.x₄⟩)
    (fun x ↦ CommAssoc4Vec.ext rfl (two_by_two_inv_mul₁ hdet) (two_by_two_inv_mul₂ hdet)
      (inv_mul_cancel_left₀ ha₄₄ x.x₄))
    (fun y ↦ CommAssoc4Vec.ext rfl (two_by_two_mul_inv₁ hdet) (two_by_two_mul_inv₂ hdet)
      (mul_inv_cancel_left₀ ha₄₄ y.x₄))
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by
      ext
      · simp
      · simp; ring
      · simp; ring
      · simp)

@[simp] theorem autA21_apply (a₂₂ a₂₃ a₃₂ a₃₃ a₄₄ : ℂ)
    (hdet : a₂₂ * a₃₃ - a₂₃ * a₃₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) (x : A21) :
    autA21 a₂₂ a₂₃ a₃₂ a₃₃ a₄₄ hdet ha₄₄ x =
      ⟨x.x₁, a₂₂ * x.x₂ + a₂₃ * x.x₃, a₃₂ * x.x₂ + a₃₃ * x.x₃, a₄₄ * x.x₄⟩ := by
  simp [autA21, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{21})$. -/
theorem exists_autA21_eq (φ : A21 ≃ₙₐ[ℂ] A21) :
    ∃ (a₂₂ a₂₃ a₃₂ a₃₃ a₄₄ : ℂ) (hdet : a₂₂ * a₃₃ - a₂₃ * a₃₂ ≠ 0) (ha₄₄ : a₄₄ ≠ 0),
      φ = autA21 a₂₂ a₂₃ a₃₂ a₃₃ a₄₄ hdet ha₄₄ := by
  have he1_id : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₁ = φ CommAssoc4Vec.e₁ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he1_1 : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₁).x₁ = (φ CommAssoc4Vec.e₁).x₁ := by
    simpa using congrArg CommAssoc4Vec.x₁ he1_id
  have he1_4 : (φ CommAssoc4Vec.e₁).x₄ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₄ he1_id).symm
  have hx1_sq : (φ CommAssoc4Vec.e₁).x₁ * ((φ CommAssoc4Vec.e₁).x₁ - 1) = 0 := by
    linear_combination he1_1
  have hx1_one : (φ CommAssoc4Vec.e₁).x₁ = 1 := by
    rcases mul_eq_zero.mp hx1_sq with h0 | h1
    · exfalso; have he10 : φ CommAssoc4Vec.e₁ = 0 := by rw [← he1_id]; ext <;> simp [h0]
      exact one_ne_zero
        (congrArg CommAssoc4Vec.x₁ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he10))
    · exact sub_eq_zero.mp h1
  have he1_2 : (φ CommAssoc4Vec.e₁).x₂ = 0 := by
    have h := congrArg CommAssoc4Vec.x₂ he1_id
    simp only [CommAssoc4Vec.mul_a21, hx1_one, one_mul, mul_one] at h
    linear_combination h
  have he1_3 : (φ CommAssoc4Vec.e₁).x₃ = 0 := by
    have h := congrArg CommAssoc4Vec.x₃ he1_id
    simp only [CommAssoc4Vec.mul_a21, hx1_one, one_mul, mul_one] at h
    linear_combination h
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by
    ext <;> simp [hx1_one, he1_2, he1_3, he1_4]
  have hsq : ∀ u : A21, u * u = 0 → (φ u).x₁ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    exact mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0)
  have he2_1 := hsq CommAssoc4Vec.e₂ (by ext <;> simp)
  have he3_1 := hsq CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_1 := hsq CommAssoc4Vec.e₄ (by ext <;> simp)
  have hp1 : ∀ u : A21, CommAssoc4Vec.e₁ * u = u → (φ u).x₄ = 0 := fun u hu ↦ by
    have hm : CommAssoc4Vec.e₁ * φ u = φ u := by rw [← he1, ← map_mul, hu]
    simpa using (congrArg CommAssoc4Vec.x₄ hm).symm
  have he2_4 := hp1 CommAssoc4Vec.e₂ (by ext <;> simp)
  have he3_4 := hp1 CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_mul1 : φ CommAssoc4Vec.e₄ * CommAssoc4Vec.e₁ = 0 := by
    rw [← he1, ← map_mul, show (CommAssoc4Vec.e₄ : A21) * CommAssoc4Vec.e₁ = 0 by ext <;> simp,
      map_zero]
  have he4_2 : (φ CommAssoc4Vec.e₄).x₂ = 0 := by simpa using congrArg CommAssoc4Vec.x₂ he4_mul1
  have he4_3 : (φ CommAssoc4Vec.e₄).x₃ = 0 := by simpa using congrArg CommAssoc4Vec.x₃ he4_mul1
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂; let a₃₂ := (φ CommAssoc4Vec.e₂).x₃
  let a₂₃ := (φ CommAssoc4Vec.e₃).x₂; let a₃₃ := (φ CommAssoc4Vec.e₃).x₃
  let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he2 : φ CommAssoc4Vec.e₂ = ⟨0, a₂₂, a₃₂, 0⟩ := by ext <;> simp [he2_1, he2_4, a₂₂, a₃₂]
  have he3 : φ CommAssoc4Vec.e₃ = ⟨0, a₂₃, a₃₃, 0⟩ := by ext <;> simp [he3_1, he3_4, a₂₃, a₃₃]
  have he4 : φ CommAssoc4Vec.e₄ = ⟨0, 0, 0, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, he4_3, a₄₄]
  have ha₄₄ : a₄₄ ≠ 0 := fun h0 ↦ by
    have he40 : φ CommAssoc4Vec.e₄ = 0 := by rw [he4, h0]; ext <;> simp
    exact one_ne_zero
      (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he40))
  have hφ_apply : ∀ x : A21,
      φ x = ⟨x.x₁, a₂₂ * x.x₂ + a₂₃ * x.x₃, a₃₂ * x.x₂ + a₃₃ * x.x₃, a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4]
    ext <;> simp <;> ring
  have hc2 := hφ_apply (φ.symm CommAssoc4Vec.e₂); rw [φ.apply_symm_apply] at hc2
  have hc3 := hφ_apply (φ.symm CommAssoc4Vec.e₃); rw [φ.apply_symm_apply] at hc3
  have hdet := two_by_two_det_ne_zero_of_inv (congrArg CommAssoc4Vec.x₂ hc2).symm
    (congrArg CommAssoc4Vec.x₂ hc3).symm (congrArg CommAssoc4Vec.x₃ hc3).symm
  refine ⟨a₂₂, a₂₃, a₃₂, a₃₃, a₄₄, hdet, ha₄₄, ?_⟩
  ext x <;> rw [hφ_apply x, autA21_apply]

/-- Classification over $\mathcal{A}_{21}$: $\mathcal{P}_{4,53}$ or $\mathcal{P}_{4,54}$
(`baseIndex = 20`). -/
theorem exists_poissonModel4_equiv_of_base_a21 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A21) :
    ∃ m : PoissonModel4, m.baseIndex = 20 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a21_iff θ.1).mp θ.2
  by_cases h0 : α₁ = 0 ∧ α₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact ⟨.p4_53, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_53)
      (NonUnitalAlgEquiv.refl ℂ A21)
      (by rw [actCocycle_refl, hθ, cocycleP4_53_val]; ext x y <;> simp)).symm⟩⟩
  · obtain ⟨p, q, r, s, hpq1, hpq0, hdet⟩ := exists_twoByTwo_row_orth α₁ α₂ h0
    let φ := autA21 s (-r) (-q) p 1 hdet one_ne_zero
    have heq : P ≃ₚₐ[ℂ] P4_54 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_54) φ (by
        rw [hθ, cocycleP4_54_val]; refine LinearMap.ext₂ fun x y ↦ ?_; rw [actCocycle_apply]
        have hval : a21Cocycle α₁ α₂ (φ x) (φ y) =
            φ (vec4SkewBilin .a21 0 0 0 CommAssoc4Vec.e₂ 0 0 x y) := by
          ext
          · simp [φ, vec4SkewBilin_apply]
          · simp only [φ, autA21_apply, a21Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, add_zero, CommAssoc4Vec.smul_x₂, CommAssoc4Vec.smul_x₃,
              CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃, mul_one, mul_zero]
            linear_combination (x.x₂ * y.x₃ - x.x₃ * y.x₂) * (s * hpq1 - r * hpq0)
          · simp only [φ, autA21_apply, a21Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, add_zero, CommAssoc4Vec.smul_x₂, CommAssoc4Vec.smul_x₃,
              CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃, mul_one, mul_zero]
            linear_combination (x.x₂ * y.x₃ - x.x₃ * y.x₂) * (-q * hpq1 + p * hpq0)
          · simp [φ, vec4SkewBilin_apply]
        rw [hval, φ.symm_apply_apply])).symm
    exact ⟨.p4_54, rfl, ⟨heq⟩⟩

/-- Pairwise non-isomorphism across all models over $\mathcal{A}_{21}$
($\mathcal{P}_{4,53}, \mathcal{P}_{4,54}$). -/
theorem poissonModel4_equiv_iff_of_base_a21 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 20) (h₂ : m₂.baseIndex = 20) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  two_orbit_model_iff .p4_53 .p4_54
    (fun m hm ↦ by cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hm)
    (fun h ↦ by
      obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_53 cocycleP4_54).mp h
      rw [cocycleP4_53_val, zero_actCocycle, cocycleP4_54_val] at hφ
      have h23 := congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₂)) CommAssoc4Vec.e₃
      exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₂ h23).symm)) h₁ h₂

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{23}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{3,4}, \alpha_2 \Delta_{3,4})$. -/
def a23Cocycle (α₁ α₂ : ℂ) : A23 →ₗ[ℂ] A23 →ₗ[ℂ] A23 :=
  vec4SkewBilin .a23 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩

@[simp] theorem a23Cocycle_apply (α₁ α₂ : ℂ) (x y : A23) :
    a23Cocycle α₁ α₂ x y = (x.x₃ * y.x₄ - x.x₄ * y.x₃) • (⟨0, 0, α₁, α₂⟩ : A23) := by
  change vec4SkewBilin .a23 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩ x y = _
  rw [vec4SkewBilin_apply]; simp only [smul_zero, zero_add]

/-- Every `a23Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{23}$. -/
theorem isPoissonCocycle_a23Cocycle (α₁ α₂ : ℂ) : IsPoissonCocycle ℂ (a23Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a23 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp [vec4SkewBilin_right_e₁]) (by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{23}, \mathcal{A}_{23})$. -/
theorem mem_poissonTwoCocycles_a23_iff (θ : A23 →ₗ[ℂ] A23 →ₗ[ℂ] A23) :
    θ ∈ poissonTwoCocycles ℂ A23 ↔ ∃ α₁ α₂ : ℂ, θ = a23Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A23) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h2 : (CommAssoc4Vec.e₂ : A23) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp
    have hx1 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₁ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
      have he13 : (CommAssoc4Vec.e₁ : A23) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      rw [he13, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₁ hm
    have hx2 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₂ = 0 := by
      have hm := cocycle_idempotent_mul hθ h2 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
      have he23 : (CommAssoc4Vec.e₂ : A23) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      rw [he23, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₂ hm
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄⟩ := by ext <;> simp [hx1, hx2]
    refine ⟨(θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
      (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
      cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h2,
      cocycle_idempotent_left hθ h2, hb34]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a23Cocycle α₁ α₂

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{23}$ acting by
$\epsilon \in \{0, 1\}$ on $(e_1, e_2)$ and an invertible $2 \times 2$ matrix on $(e_3, e_4)$. -/
noncomputable def autA23 (ε a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (hε : ε = 0 ∨ ε = 1)
    (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) : A23 ≃ₙₐ[ℂ] A23 :=
  let d := a₃₃ * a₄₄ - a₃₄ * a₄₃
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨ε * x.x₁ + (1 - ε) * x.x₂, (1 - ε) * x.x₁ + ε * x.x₂,
      a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩)
    (fun y ↦ ⟨ε * y.x₁ + (1 - ε) * y.x₂, (1 - ε) * y.x₁ + ε * y.x₂,
      d⁻¹ * (a₄₄ * y.x₃ - a₃₄ * y.x₄), d⁻¹ * (-a₄₃ * y.x₃ + a₃₃ * y.x₄)⟩)
    (fun _ ↦ by
      rcases hε with rfl | rfl <;>
      · ext; · simp
        · simp
        · exact two_by_two_inv_mul₁ hdet
        · exact two_by_two_inv_mul₂ hdet)
    (fun _ ↦ by
      rcases hε with rfl | rfl <;>
      · ext; · simp
        · simp
        · exact two_by_two_mul_inv₁ hdet
        · exact two_by_two_mul_inv₂ hdet)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun x y ↦ by rcases hε with rfl | rfl <;> ext <;> simp)

@[simp] theorem autA23_apply (ε a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (hε : ε = 0 ∨ ε = 1)
    (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) (x : A23) :
    autA23 ε a₃₃ a₃₄ a₄₃ a₄₄ hε hdet x =
      ⟨ε * x.x₁ + (1 - ε) * x.x₂, (1 - ε) * x.x₁ + ε * x.x₂,
        a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := by
  simp [autA23, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{23})$. -/
theorem exists_autA23_eq (φ : A23 ≃ₙₐ[ℂ] A23) :
    ∃ (ε a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (hε : ε = 0 ∨ ε = 1) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0),
      φ = autA23 ε a₃₃ a₃₄ a₄₃ a₄₄ hε hdet := by
  have hidem : ∀ u : A23, u * u = u → (u.x₁ = 0 ∨ u.x₁ = 1) ∧ (u.x₂ = 0 ∨ u.x₂ = 1) ∧
      u.x₃ = 0 ∧ u.x₄ = 0 := fun u hu ↦ by
    have hx1 := congrArg CommAssoc4Vec.x₁ hu; have hx2 := congrArg CommAssoc4Vec.x₂ hu
    have hx3 := congrArg CommAssoc4Vec.x₃ hu; have hx4 := congrArg CommAssoc4Vec.x₄ hu
    simp only [CommAssoc4Vec.mul_a23] at hx1 hx2 hx3 hx4
    exact ⟨(mul_eq_zero.mp (by linear_combination hx1 : u.x₁ * (u.x₁ - 1) = 0)).imp id
        sub_eq_zero.mp,
      (mul_eq_zero.mp (by linear_combination hx2 : u.x₂ * (u.x₂ - 1) = 0)).imp id
        sub_eq_zero.mp,
      hx3.symm, hx4.symm⟩
  have hann : ∀ u : A23, (∀ z : A23, u * z = 0) → (φ u).x₁ = 0 ∧ (φ u).x₂ = 0 := fun u hu ↦ by
    have h1 : φ u * CommAssoc4Vec.e₁ = 0 := by
      rw [← φ.apply_symm_apply CommAssoc4Vec.e₁, ← map_mul, hu, map_zero]
    have h2 : φ u * CommAssoc4Vec.e₂ = 0 := by
      rw [← φ.apply_symm_apply CommAssoc4Vec.e₂, ← map_mul, hu, map_zero]
    exact ⟨by simpa using congrArg CommAssoc4Vec.x₁ h1, by simpa using congrArg CommAssoc4Vec.x₂ h2⟩
  obtain ⟨he3_1, he3_2⟩ := hann CommAssoc4Vec.e₃ (fun _ ↦ by ext <;> simp)
  obtain ⟨he4_1, he4_2⟩ := hann CommAssoc4Vec.e₄ (fun _ ↦ by ext <;> simp)
  obtain ⟨he1_1, he1_2, he1_3, he1_4⟩ :=
    hidem (φ CommAssoc4Vec.e₁) (by rw [← map_mul]; congr 1; ext <;> simp)
  obtain ⟨he2_1, he2_2, he2_3, he2_4⟩ :=
    hidem (φ CommAssoc4Vec.e₂) (by rw [← map_mul]; congr 1; ext <;> simp)
  have horth : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₂ = 0 := by
    rw [← map_mul, show (CommAssoc4Vec.e₁ : A23) * CommAssoc4Vec.e₂ = 0 by ext <;> simp, map_zero]
  have horth1 : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₂).x₁ = 0 := by
    simpa using congrArg CommAssoc4Vec.x₁ horth
  have horth2 : (φ CommAssoc4Vec.e₁).x₂ * (φ CommAssoc4Vec.e₂).x₂ = 0 := by
    simpa using congrArg CommAssoc4Vec.x₂ horth
  let a₃₃ := (φ CommAssoc4Vec.e₃).x₃; let a₄₃ := (φ CommAssoc4Vec.e₃).x₄
  let a₃₄ := (φ CommAssoc4Vec.e₄).x₃; let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he3 : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₃₃, a₄₃⟩ := by ext <;> simp [he3_1, he3_2, a₃₃, a₄₃]
  have he4 : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₃₄, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, a₃₄, a₄₄]
  have hdet_of : ∀ (ε : ℂ), (∀ x : A23, φ x = ⟨ε * x.x₁ + (1 - ε) * x.x₂,
      (1 - ε) * x.x₁ + ε * x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩) →
      a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0 := fun ε hφ ↦ by
    have hc3 := hφ (φ.symm CommAssoc4Vec.e₃); rw [φ.apply_symm_apply] at hc3
    have hc4 := hφ (φ.symm CommAssoc4Vec.e₄); rw [φ.apply_symm_apply] at hc4
    exact two_by_two_det_ne_zero_of_inv (congrArg CommAssoc4Vec.x₃ hc3).symm
      (congrArg CommAssoc4Vec.x₃ hc4).symm (congrArg CommAssoc4Vec.x₄ hc4).symm
  rcases he1_1 with h10 | h11
  · have h12 : (φ CommAssoc4Vec.e₁).x₂ = 1 := he1_2.resolve_left fun h20 ↦ by
      have he10 : φ CommAssoc4Vec.e₁ = 0 := by ext <;> simp [h10, h20, he1_3, he1_4]
      exact one_ne_zero
        (congrArg CommAssoc4Vec.x₁ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he10))
    have h22 : (φ CommAssoc4Vec.e₂).x₂ = 0 := by simpa [h12] using horth2
    have h21 : (φ CommAssoc4Vec.e₂).x₁ = 1 := he2_1.resolve_left fun h20 ↦ by
      have he20 : φ CommAssoc4Vec.e₂ = 0 := by ext <;> simp [h20, h22, he2_3, he2_4]
      exact one_ne_zero
        (congrArg CommAssoc4Vec.x₂ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he20))
    have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp [h10, h12, he1_3, he1_4]
    have he2 : φ CommAssoc4Vec.e₂ = CommAssoc4Vec.e₁ := by ext <;> simp [h21, h22, he2_3, he2_4]
    have hφ : ∀ x : A23, φ x = ⟨0 * x.x₁ + (1 - 0) * x.x₂, (1 - 0) * x.x₁ + 0 * x.x₂,
        a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := fun x ↦ by
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4]
      ext <;> simp <;> ring
    refine ⟨0, a₃₃, a₃₄, a₄₃, a₄₄, Or.inl rfl, hdet_of 0 hφ, ?_⟩
    ext x <;> rw [hφ x, autA23_apply]
  · have h21 : (φ CommAssoc4Vec.e₂).x₁ = 0 := by simpa [h11] using horth1
    have h22 : (φ CommAssoc4Vec.e₂).x₂ = 1 := he2_2.resolve_left fun h20 ↦ by
      have he20 : φ CommAssoc4Vec.e₂ = 0 := by ext <;> simp [h21, h20, he2_3, he2_4]
      exact one_ne_zero
        (congrArg CommAssoc4Vec.x₂ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he20))
    have h12 : (φ CommAssoc4Vec.e₁).x₂ = 0 := by simpa [h22] using horth2
    have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp [h11, h12, he1_3, he1_4]
    have he2 : φ CommAssoc4Vec.e₂ = CommAssoc4Vec.e₂ := by ext <;> simp [h21, h22, he2_3, he2_4]
    have hφ : ∀ x : A23, φ x = ⟨1 * x.x₁ + (1 - 1) * x.x₂, (1 - 1) * x.x₁ + 1 * x.x₂,
        a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := fun x ↦ by
      conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4]
      ext <;> simp <;> ring
    refine ⟨1, a₃₃, a₃₄, a₄₃, a₄₄, Or.inr rfl, hdet_of 1 hφ, ?_⟩
    ext x <;> rw [hφ x, autA23_apply]

/-- Classification over $\mathcal{A}_{23}$: $\mathcal{P}_{4,56}$ or $\mathcal{P}_{4,57}$
(`baseIndex = 22`). -/
theorem exists_poissonModel4_equiv_of_base_a23 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A23) :
    ∃ m : PoissonModel4, m.baseIndex = 22 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a23_iff θ.1).mp θ.2
  by_cases h0 : α₁ = 0 ∧ α₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact ⟨.p4_56, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_56)
      (NonUnitalAlgEquiv.refl ℂ A23)
      (by rw [actCocycle_refl, hθ, cocycleP4_56_val]; ext x y <;> simp)).symm⟩⟩
  · obtain ⟨p, q, r, s, hpq1, hpq0, hdet⟩ := exists_twoByTwo_row_orth α₁ α₂ h0
    let φ := autA23 1 s (-r) (-q) p (Or.inr rfl) hdet
    have heq : P ≃ₚₐ[ℂ] P4_57 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_57) φ (by
        rw [hθ, cocycleP4_57_val]; refine LinearMap.ext₂ fun x y ↦ ?_; rw [actCocycle_apply]
        have hval : a23Cocycle α₁ α₂ (φ x) (φ y) =
            φ (vec4SkewBilin .a23 0 0 0 0 0 CommAssoc4Vec.e₃ x y) := by
          ext
          · simp [φ, vec4SkewBilin_apply]
          · simp [φ, vec4SkewBilin_apply]
          · simp only [φ, autA23_apply, a23Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, CommAssoc4Vec.smul_x₃, CommAssoc4Vec.smul_x₄,
              CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄, mul_one, mul_zero, add_zero]
            linear_combination (x.x₃ * y.x₄ - x.x₄ * y.x₃) * (s * hpq1 - r * hpq0)
          · simp only [φ, autA23_apply, a23Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, CommAssoc4Vec.smul_x₃, CommAssoc4Vec.smul_x₄,
              CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄, mul_one, mul_zero, add_zero]
            linear_combination (x.x₃ * y.x₄ - x.x₄ * y.x₃) * (-q * hpq1 + p * hpq0)
        rw [hval, φ.symm_apply_apply])).symm
    exact ⟨.p4_57, rfl, ⟨heq⟩⟩

/-- Pairwise non-isomorphism across all models over $\mathcal{A}_{23}$
($\mathcal{P}_{4,56}, \mathcal{P}_{4,57}$). -/
theorem poissonModel4_equiv_iff_of_base_a23 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 22) (h₂ : m₂.baseIndex = 22) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  two_orbit_model_iff .p4_56 .p4_57
    (fun m hm ↦ by cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hm)
    (fun h ↦ by
      obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_56 cocycleP4_57).mp h
      rw [cocycleP4_56_val, zero_actCocycle, cocycleP4_57_val] at hφ
      have h34 := congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₃)) CommAssoc4Vec.e₄
      exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₃ h34).symm)) h₁ h₂

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{25}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{3,4}, \alpha_2 \Delta_{3,4})$. -/
def a25Cocycle (α₁ α₂ : ℂ) : A25 →ₗ[ℂ] A25 →ₗ[ℂ] A25 :=
  vec4SkewBilin .a25 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩

@[simp] theorem a25Cocycle_apply (α₁ α₂ : ℂ) (x y : A25) :
    a25Cocycle α₁ α₂ x y = (x.x₃ * y.x₄ - x.x₄ * y.x₃) • (⟨0, 0, α₁, α₂⟩ : A25) := by
  change vec4SkewBilin .a25 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩ x y = _
  rw [vec4SkewBilin_apply]; simp only [smul_zero, zero_add]

/-- Every `a25Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{25}$. -/
theorem isPoissonCocycle_a25Cocycle (α₁ α₂ : ℂ) : IsPoissonCocycle ℂ (a25Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a25 0 0 0 0 0 ⟨0, 0, α₁, α₂⟩)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp) (by ext <;> simp)
    (by ext <;> simp [vec4SkewBilin_right_e₁]) (by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{25}, \mathcal{A}_{25})$. -/
theorem mem_poissonTwoCocycles_a25_iff (θ : A25 →ₗ[ℂ] A25 →ₗ[ℂ] A25) :
    θ ∈ poissonTwoCocycles ℂ A25 ↔ ∃ α₁ α₂ : ℂ, θ = a25Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · have h1 : (CommAssoc4Vec.e₁ : A25) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by ext <;> simp
    have h23 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₃
      (by ext <;> simp) (by ext <;> simp)
    have h24 := cocycle_peirce_one_zero hθ h1 CommAssoc4Vec.e₂ CommAssoc4Vec.e₄
      (by ext <;> simp) (by ext <;> simp)
    have hx1 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₁ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
      have he13 : (CommAssoc4Vec.e₁ : A25) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      rw [he13, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₁ hm
    have hx2 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₂ = 0 := by
      have hm := cocycle_idempotent_mul hθ h1 CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
      have he13 : (CommAssoc4Vec.e₁ : A25) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      rw [he13, map_zero, LinearMap.zero_apply] at hm; simpa using congrArg CommAssoc4Vec.x₂ hm
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄⟩ := by ext <;> simp [hx1, hx2]
    refine ⟨(θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
      (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [cocycle_idempotent_left hθ h1, cocycle_idempotent_left hθ h1,
      cocycle_idempotent_left hθ h1, h23, h24, hb34]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a25Cocycle α₁ α₂

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{25}$ fixing $e_1$, scaling
$e_2$ by $a_{22} \neq 0$, and acting by an invertible $2 \times 2$ matrix on $(e_3, e_4)$. -/
noncomputable def autA25 (a₂₂ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0)
    (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) : A25 ≃ₙₐ[ℂ] A25 :=
  let d := a₃₃ * a₄₄ - a₃₄ * a₄₃
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨x.x₁, a₂₂ * x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩)
    (fun y ↦ ⟨y.x₁, a₂₂⁻¹ * y.x₂, d⁻¹ * (a₄₄ * y.x₃ - a₃₄ * y.x₄),
      d⁻¹ * (-a₄₃ * y.x₃ + a₃₃ * y.x₄)⟩)
    (fun x ↦ CommAssoc4Vec.ext rfl (inv_mul_cancel_left₀ ha₂₂ x.x₂)
      (two_by_two_inv_mul₁ hdet) (two_by_two_inv_mul₂ hdet))
    (fun y ↦ CommAssoc4Vec.ext rfl (mul_inv_cancel_left₀ ha₂₂ y.x₂)
      (two_by_two_mul_inv₁ hdet) (two_by_two_mul_inv₂ hdet))
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by
      ext
      · simp
      · simp; ring
      · simp
      · simp)

@[simp] theorem autA25_apply (a₂₂ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0)
    (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) (x : A25) :
    autA25 a₂₂ a₃₃ a₃₄ a₄₃ a₄₄ ha₂₂ hdet x =
      ⟨x.x₁, a₂₂ * x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := by
  simp [autA25, mkNonUnitalAlgEquivOfLinear_apply]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{25})$. -/
theorem exists_autA25_eq (φ : A25 ≃ₙₐ[ℂ] A25) :
    ∃ (a₂₂ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (ha₂₂ : a₂₂ ≠ 0) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0),
      φ = autA25 a₂₂ a₃₃ a₃₄ a₄₃ a₄₄ ha₂₂ hdet := by
  have he1_id : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₁ = φ CommAssoc4Vec.e₁ := by
    rw [← map_mul]; congr 1; ext <;> simp
  have he1_1 : (φ CommAssoc4Vec.e₁).x₁ * (φ CommAssoc4Vec.e₁).x₁ = (φ CommAssoc4Vec.e₁).x₁ := by
    simpa using congrArg CommAssoc4Vec.x₁ he1_id
  have he1_3 : (φ CommAssoc4Vec.e₁).x₃ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₃ he1_id).symm
  have he1_4 : (φ CommAssoc4Vec.e₁).x₄ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₄ he1_id).symm
  have hx1_sq : (φ CommAssoc4Vec.e₁).x₁ * ((φ CommAssoc4Vec.e₁).x₁ - 1) = 0 := by
    linear_combination he1_1
  have hx1_one : (φ CommAssoc4Vec.e₁).x₁ = 1 := by
    rcases mul_eq_zero.mp hx1_sq with h0 | h1
    · exfalso; have he10 : φ CommAssoc4Vec.e₁ = 0 := by rw [← he1_id]; ext <;> simp [h0]
      exact one_ne_zero
        (congrArg CommAssoc4Vec.x₁ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he10))
    · exact sub_eq_zero.mp h1
  have he1_2 : (φ CommAssoc4Vec.e₁).x₂ = 0 := by
    have h := congrArg CommAssoc4Vec.x₂ he1_id
    simp only [CommAssoc4Vec.mul_a25, hx1_one, one_mul, mul_one] at h
    linear_combination h
  have he1 : φ CommAssoc4Vec.e₁ = CommAssoc4Vec.e₁ := by
    ext <;> simp [hx1_one, he1_2, he1_3, he1_4]
  have hsq : ∀ u : A25, u * u = 0 → (φ u).x₁ = 0 := fun u hu ↦ by
    have h0 : φ u * φ u = 0 := by rw [← map_mul, hu, map_zero]
    exact mul_self_eq_zero.mp (by simpa using congrArg CommAssoc4Vec.x₁ h0)
  have he2_1 := hsq CommAssoc4Vec.e₂ (by ext <;> simp)
  have he3_1 := hsq CommAssoc4Vec.e₃ (by ext <;> simp)
  have he4_1 := hsq CommAssoc4Vec.e₄ (by ext <;> simp)
  have he12 : CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₂ = φ CommAssoc4Vec.e₂ := by
    rw [← he1, ← map_mul]; congr 1; ext <;> simp
  have he2_3 : (φ CommAssoc4Vec.e₂).x₃ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₃ he12).symm
  have he2_4 : (φ CommAssoc4Vec.e₂).x₄ = 0 := by
    simpa using (congrArg CommAssoc4Vec.x₄ he12).symm
  have hann2 : ∀ u : A25, (∀ z : A25, u * z = 0) → (φ u).x₂ = 0 := fun u hu ↦ by
    have h1 : φ u * CommAssoc4Vec.e₁ = 0 := by
      rw [← φ.apply_symm_apply CommAssoc4Vec.e₁, ← map_mul, hu, map_zero]
    simpa using congrArg CommAssoc4Vec.x₂ h1
  have he3_2 : (φ CommAssoc4Vec.e₃).x₂ = 0 := hann2 CommAssoc4Vec.e₃ (fun _ ↦ by ext <;> simp)
  have he4_2 : (φ CommAssoc4Vec.e₄).x₂ = 0 := hann2 CommAssoc4Vec.e₄ (fun _ ↦ by ext <;> simp)
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂
  let a₃₃ := (φ CommAssoc4Vec.e₃).x₃; let a₄₃ := (φ CommAssoc4Vec.e₃).x₄
  let a₃₄ := (φ CommAssoc4Vec.e₄).x₃; let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he2 : φ CommAssoc4Vec.e₂ = ⟨0, a₂₂, 0, 0⟩ := by ext <;> simp [he2_1, he2_3, he2_4, a₂₂]
  have he3 : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₃₃, a₄₃⟩ := by ext <;> simp [he3_1, he3_2, a₃₃, a₄₃]
  have he4 : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₃₄, a₄₄⟩ := by ext <;> simp [he4_1, he4_2, a₃₄, a₄₄]
  have ha₂₂ : a₂₂ ≠ 0 := fun h0 ↦ by
    have he20 : φ CommAssoc4Vec.e₂ = 0 := by rw [he2, h0]; ext <;> simp
    exact one_ne_zero
      (congrArg CommAssoc4Vec.x₂ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he20))
  have hφ_apply : ∀ x : A25,
      φ x = ⟨x.x₁, a₂₂ * x.x₂, a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he2, he3, he4]
    ext <;> simp <;> ring
  have hc3 := hφ_apply (φ.symm CommAssoc4Vec.e₃); rw [φ.apply_symm_apply] at hc3
  have hc4 := hφ_apply (φ.symm CommAssoc4Vec.e₄); rw [φ.apply_symm_apply] at hc4
  have hdet := two_by_two_det_ne_zero_of_inv (congrArg CommAssoc4Vec.x₃ hc3).symm
    (congrArg CommAssoc4Vec.x₃ hc4).symm (congrArg CommAssoc4Vec.x₄ hc4).symm
  refine ⟨a₂₂, a₃₃, a₃₄, a₄₃, a₄₄, ha₂₂, hdet, ?_⟩
  ext x <;> rw [hφ_apply x, autA25_apply]

/-- Classification over $\mathcal{A}_{25}$: $\mathcal{P}_{4,59}$ or $\mathcal{P}_{4,60}$
(`baseIndex = 24`). -/
theorem exists_poissonModel4_equiv_of_base_a25 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A25) :
    ∃ m : PoissonModel4, m.baseIndex = 24 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a25_iff θ.1).mp θ.2
  by_cases h0 : α₁ = 0 ∧ α₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact ⟨.p4_59, rfl, ⟨eP.trans (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_59)
      (NonUnitalAlgEquiv.refl ℂ A25)
      (by rw [actCocycle_refl, hθ, cocycleP4_59_val]; ext x y <;> simp)).symm⟩⟩
  · obtain ⟨p, q, r, s, hpq1, hpq0, hdet⟩ := exists_twoByTwo_row_orth α₁ α₂ h0
    let φ := autA25 1 s (-r) (-q) p one_ne_zero hdet
    have heq : P ≃ₚₐ[ℂ] P4_60 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_60) φ (by
        rw [hθ, cocycleP4_60_val]; refine LinearMap.ext₂ fun x y ↦ ?_; rw [actCocycle_apply]
        have hval : a25Cocycle α₁ α₂ (φ x) (φ y) =
            φ (vec4SkewBilin .a25 0 0 0 0 0 CommAssoc4Vec.e₃ x y) := by
          ext
          · simp [φ, vec4SkewBilin_apply]
          · simp [φ, vec4SkewBilin_apply]
          · simp only [φ, autA25_apply, a25Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, CommAssoc4Vec.smul_x₃, CommAssoc4Vec.smul_x₄,
              CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄, mul_one, mul_zero, add_zero]
            linear_combination (x.x₃ * y.x₄ - x.x₄ * y.x₃) * (s * hpq1 - r * hpq0)
          · simp only [φ, autA25_apply, a25Cocycle_apply, vec4SkewBilin_apply,
              smul_zero, zero_add, CommAssoc4Vec.smul_x₃, CommAssoc4Vec.smul_x₄,
              CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄, mul_one, mul_zero, add_zero]
            linear_combination (x.x₃ * y.x₄ - x.x₄ * y.x₃) * (-q * hpq1 + p * hpq0)
        rw [hval, φ.symm_apply_apply])).symm
    exact ⟨.p4_60, rfl, ⟨heq⟩⟩

/-- Pairwise non-isomorphism across all models over $\mathcal{A}_{25}$
($\mathcal{P}_{4,59}, \mathcal{P}_{4,60}$). -/
theorem poissonModel4_equiv_iff_of_base_a25 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 24) (h₂ : m₂.baseIndex = 24) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ :=
  two_orbit_model_iff .p4_59 .p4_60
    (fun m hm ↦ by cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hm)
    (fun h ↦ by
      obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff cocycleP4_59 cocycleP4_60).mp h
      rw [cocycleP4_59_val, zero_actCocycle, cocycleP4_60_val] at hφ
      have h34 := congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₃)) CommAssoc4Vec.e₄
      exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₃ h34).symm)) h₁ h₂

end Papers.arxiv_2410_07957
