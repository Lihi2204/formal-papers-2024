module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v1,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.Models
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Poisson $2$-Cocycles and $\mathrm{Aut}(\mathcal{A}_{07}')$-Orbits over $\mathcal{A}_{07}$

This module formalizes the $\mathcal{A}_{07}$ branch (via the isomorphic auxiliary algebra
$\mathcal{A}_{07}' : e_1 \cdot e_2 = e_4, e_3^2 = e_4$, models
$\mathcal{P}_{4,29}, \mathcal{P}_{4,30}, \mathcal{P}_{4,31}^\alpha$) of the classification of
four-dimensional complex Poisson algebras from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».a07PrimeCocycle`,
  `Papers.«arxiv-2410.07957».isPoissonCocycle_a07PrimeCocycle`, and
  `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a07Prime_iff`: explicit $4$-parameter
  description of $Z^2(\mathcal{A}_{07}', \mathcal{A}_{07}')$.
* `Papers.«arxiv-2410.07957».autA07Prime` and `Papers.«arxiv-2410.07957».exists_autA07Prime_eq`:
  orthogonal-similarity matrix constructor and complete characterization of
  $\mathrm{Aut}(\mathcal{A}_{07}')$.
* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a07`: every complex Poisson
  algebra whose associative reduct is isomorphic to $\mathcal{A}_{07}$ is isomorphic to one of
  $\mathcal{P}_{4,29}, \mathcal{P}_{4,30}, \mathcal{P}_{4,31}^\alpha$.
* `Papers.«arxiv-2410.07957».p4_31_equiv_iff` and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a07`: parameter criterion
  $\alpha^2 = \beta^2$ for $\mathcal{P}_{4,31}^\alpha$ and pairwise non-isomorphism over
  $\mathcal{A}_{07}$.

## Source correspondence

* Section 4, case $(\mathcal{P}, \cdot) = \mathcal{A}_{07}$ (lines 1747–1876 of
  `Poisson_algebras.tex`), proving the $\mathcal{A}_{07}$ part of Theorem 3.2 (`\label{main}`,
  lines 573–594, 818–819).

## Formalization notes

None in the $\mathcal{A}_{07}$ branch.
-/

public section

namespace Papers.arxiv_2410_07957

private lemma exists_complex_sq_eq (c : ℂ) : ∃ z : ℂ, z ^ 2 = c :=
  IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < 2)

/-! ### 1. Characterization of $Z^2(\mathcal{A}_{07}', \mathcal{A}_{07}')$ -/

/-- Four-parameter skew-symmetric bilinear map on $\mathcal{A}_{07}'$ corresponding to
$\theta = (-\alpha_1 \Delta_{1,3}, \alpha_1 \Delta_{2,3}, \alpha_1 \Delta_{1,2},
\alpha_2 \Delta_{1,2} + \alpha_3 \Delta_{1,3} + \alpha_4 \Delta_{2,3})$. -/
def a07PrimeCocycle (α₁ α₂ α₃ α₄ : ℂ) : A07Prime →ₗ[ℂ] A07Prime →ₗ[ℂ] A07Prime :=
  vec4SkewBilin .a07Prime ⟨0, 0, α₁, α₂⟩ ⟨-α₁, 0, 0, α₃⟩ 0 ⟨0, α₁, 0, α₄⟩ 0 0

@[simp] theorem a07PrimeCocycle_self (α₁ α₂ α₃ α₄ : ℂ) (x : A07Prime) :
    a07PrimeCocycle α₁ α₂ α₃ α₄ x x = 0 :=
  vec4SkewBilin_self .a07Prime _ _ _ _ _ _ x

@[simp] theorem a07PrimeCocycle_e₁_e₂ (α₁ α₂ α₃ α₄ : ℂ) :
    a07PrimeCocycle α₁ α₂ α₃ α₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨0, 0, α₁, α₂⟩ := by
  change vec4SkewBilin .a07Prime _ _ _ _ _ _ _ _ = _; simp

@[simp] theorem a07PrimeCocycle_e₁_e₃ (α₁ α₂ α₃ α₄ : ℂ) :
    a07PrimeCocycle α₁ α₂ α₃ α₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = ⟨-α₁, 0, 0, α₃⟩ := by
  change vec4SkewBilin .a07Prime _ _ _ _ _ _ _ _ = _; simp

@[simp] theorem a07PrimeCocycle_e₂_e₃ (α₁ α₂ α₃ α₄ : ℂ) :
    a07PrimeCocycle α₁ α₂ α₃ α₄ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = ⟨0, α₁, 0, α₄⟩ := by
  change vec4SkewBilin .a07Prime _ _ _ _ _ _ _ _ = _; simp

@[simp] theorem a07PrimeCocycle_x₁ (α₁ α₂ α₃ α₄ : ℂ) (x y : A07Prime) :
    (a07PrimeCocycle α₁ α₂ α₃ α₄ x y).x₁ = -(x.x₁ * y.x₃ - x.x₃ * y.x₁) * α₁ := by
  change (vec4SkewBilin .a07Prime _ _ _ _ _ _ x y).x₁ = _; simp; ring

@[simp] theorem a07PrimeCocycle_x₂ (α₁ α₂ α₃ α₄ : ℂ) (x y : A07Prime) :
    (a07PrimeCocycle α₁ α₂ α₃ α₄ x y).x₂ = (x.x₂ * y.x₃ - x.x₃ * y.x₂) * α₁ := by
  change (vec4SkewBilin .a07Prime _ _ _ _ _ _ x y).x₂ = _; simp

@[simp] theorem a07PrimeCocycle_x₃ (α₁ α₂ α₃ α₄ : ℂ) (x y : A07Prime) :
    (a07PrimeCocycle α₁ α₂ α₃ α₄ x y).x₃ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₁ := by
  change (vec4SkewBilin .a07Prime _ _ _ _ _ _ x y).x₃ = _; simp

@[simp] theorem a07PrimeCocycle_x₄ (α₁ α₂ α₃ α₄ : ℂ) (x y : A07Prime) :
    (a07PrimeCocycle α₁ α₂ α₃ α₄ x y).x₄ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₂ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * α₃ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) * α₄ := by
  change (vec4SkewBilin .a07Prime _ _ _ _ _ _ x y).x₄ = _; simp

/-- Every `a07PrimeCocycle α₁ α₂ α₃ α₄` is a Poisson $2$-cocycle on $\mathcal{A}_{07}'$. -/
theorem isPoissonCocycle_a07PrimeCocycle (α₁ α₂ α₃ α₄ : ℂ) :
    IsPoissonCocycle ℂ (a07PrimeCocycle α₁ α₂ α₃ α₄) := by
  change IsPoissonCocycle ℂ
    (vec4SkewBilin .a07Prime ⟨0, 0, α₁, α₂⟩ ⟨-α₁, 0, 0, α₃⟩ 0 ⟨0, α₁, 0, α₄⟩ 0 0)
  refine isPoissonCocycle_vec4SkewBilin ?_ ?_ ?_ ?_
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
  · ext <;> simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₂, vec4SkewBilin_right_e₃]
  · ext <;> simp [vec4SkewBilin_right_e₄]
  · ext <;> simp [vec4SkewBilin_right_e₄]
  · ext <;> simp [vec4SkewBilin_right_e₄]
  · ext <;> simp [vec4SkewBilin_right_e₁]; ring
  · ext <;> simp [vec4SkewBilin_right_e₂]; ring
  · ext <;> simp [vec4SkewBilin_right_e₃]; ring
  · ext <;> simp [vec4SkewBilin_right_e₄]

/-- Complete characterization of $Z^2(\mathcal{A}_{07}', \mathcal{A}_{07}')$: every Poisson
$2$-cocycle on $\mathcal{A}_{07}'$ has the form `a07PrimeCocycle α₁ α₂ α₃ α₄`. -/
theorem mem_poissonTwoCocycles_a07Prime_iff (θ : A07Prime →ₗ[ℂ] A07Prime →ₗ[ℂ] A07Prime) :
    θ ∈ poissonTwoCocycles ℂ A07Prime ↔
      ∃ α₁ α₂ α₃ α₄ : ℂ, θ = a07PrimeCocycle α₁ α₂ α₃ α₄ := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have he₄_123 : ∀ z : A07Prime, (θ CommAssoc4Vec.e₄ z).x₁ = 0 ∧
        (θ CommAssoc4Vec.e₄ z).x₂ = 0 ∧ (θ CommAssoc4Vec.e₄ z).x₃ = 0 := fun z ↦ by
      have hl1 := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ z
      have hl2 := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ z
      have hl3 := hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ z
      have hm1 : (CommAssoc4Vec.e₁ : A07Prime) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hm2 : (CommAssoc4Vec.e₂ : A07Prime) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hm3 : (CommAssoc4Vec.e₃ : A07Prime) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hn1 : θ CommAssoc4Vec.e₁ z * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hn2 : θ CommAssoc4Vec.e₂ z * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hn3 : θ CommAssoc4Vec.e₃ z * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      rw [hm1, map_zero, LinearMap.zero_apply, hn1, zero_add] at hl1
      rw [hm2, map_zero, LinearMap.zero_apply, hn2, zero_add] at hl2
      rw [hm3, map_zero, LinearMap.zero_apply, hn3, zero_add] at hl3
      exact ⟨by simpa using (congrArg CommAssoc4Vec.x₄ hl2).symm,
             by simpa using (congrArg CommAssoc4Vec.x₄ hl1).symm,
             by simpa using (congrArg CommAssoc4Vec.x₄ hl3).symm⟩
    have he₁_x2 : ∀ z : A07Prime, (θ CommAssoc4Vec.e₁ z).x₂ = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₁ : A07Prime) * CommAssoc4Vec.e₁ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a07Prime, CommAssoc4Vec.zero_x₄,
        CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl : 2 * (θ CommAssoc4Vec.e₁ z).x₂ = 0))
        |>.resolve_left two_ne_zero
    have he₂_x1 : ∀ z : A07Prime, (θ CommAssoc4Vec.e₂ z).x₁ = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₂ : A07Prime) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ z)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a07Prime, CommAssoc4Vec.zero_x₄,
        CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl : 2 * (θ CommAssoc4Vec.e₂ z).x₁ = 0))
        |>.resolve_left two_ne_zero
    have he₁₃ : ∀ z : A07Prime, (θ CommAssoc4Vec.e₁ z).x₃ + (θ CommAssoc4Vec.e₃ z).x₂ = 0 :=
      fun z ↦ by
        have hm : (CommAssoc4Vec.e₁ : A07Prime) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
        have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ z)
        rw [hm, map_zero, LinearMap.zero_apply] at hl
        simpa [add_comm] using hl.symm
    have he₂₃ : ∀ z : A07Prime, (θ CommAssoc4Vec.e₂ z).x₃ + (θ CommAssoc4Vec.e₃ z).x₁ = 0 :=
      fun z ↦ by
        have hm : (CommAssoc4Vec.e₂ : A07Prime) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
        have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ z)
        rw [hm, map_zero, LinearMap.zero_apply] at hl
        simpa [add_comm] using hl.symm
    have he₄_eq : ∀ z : A07Prime,
        (θ CommAssoc4Vec.e₄ z).x₄ = 2 * (θ CommAssoc4Vec.e₃ z).x₃ := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₃ : A07Prime) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by
        ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₃ z)
      rw [hsq] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a07Prime,
        CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃] at hl
      linear_combination hl
    let α₁ := (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₃
    let α₂ := (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₄
    let α₃ := (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₄
    let α₄ := (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₄
    have hb13_x3 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₃ = 0 := by
      have h := he₁₃ CommAssoc4Vec.e₃; rw [hθ.map_self] at h; simpa using h
    have hb23_x3 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₃ = 0 := by
      have h := he₂₃ CommAssoc4Vec.e₃; rw [hθ.map_self] at h; simpa using h
    have hb12_x1 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁ = 0 := by
      rw [hθ.skew]; simp [he₂_x1 CommAssoc4Vec.e₁]
    have hb13_x1 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₁ = -α₁ := by
      have h := he₂₃ CommAssoc4Vec.e₁
      rw [hθ.skew CommAssoc4Vec.e₂ CommAssoc4Vec.e₁,
          hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₁] at h
      simp only [CommAssoc4Vec.neg_x₃, CommAssoc4Vec.neg_x₁] at h
      dsimp only [α₁]; linear_combination -h
    have hb23_x2 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂ = α₁ := by
      have h := he₁₃ CommAssoc4Vec.e₂
      rw [hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂] at h
      simp only [CommAssoc4Vec.neg_x₂] at h
      dsimp only [α₁]; linear_combination -h
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = 0 := by
      have hx4 : (θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₁).x₄ = 0 := by
        rw [he₄_eq, hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₁]; simp [hb13_x3]
      have h41 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ = 0 := by
        ext <;> simp [(he₄_123 CommAssoc4Vec.e₁).1, (he₄_123 CommAssoc4Vec.e₁).2.1,
          (he₄_123 CommAssoc4Vec.e₁).2.2, hx4]
      rw [hθ.skew, h41, neg_zero]
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := by
      have hx4 : (θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂).x₄ = 0 := by
        rw [he₄_eq, hθ.skew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂]; simp [hb23_x3]
      have h42 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ = 0 := by
        ext <;> simp [(he₄_123 CommAssoc4Vec.e₂).1, (he₄_123 CommAssoc4Vec.e₂).2.1,
          (he₄_123 CommAssoc4Vec.e₂).2.2, hx4]
      rw [hθ.skew, h42, neg_zero]
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
      have hx4 : (θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₃).x₄ = 0 := by
        rw [he₄_eq, hθ.map_self]; simp
      have h43 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₃ = 0 := by
        ext <;> simp [(he₄_123 CommAssoc4Vec.e₃).1, (he₄_123 CommAssoc4Vec.e₃).2.1,
          (he₄_123 CommAssoc4Vec.e₃).2.2, hx4]
      rw [hθ.skew, h43, neg_zero]
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨0, 0, α₁, α₂⟩ := by
      ext <;> simp [hb12_x1, he₁_x2 CommAssoc4Vec.e₂, α₁, α₂]
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = ⟨-α₁, 0, 0, α₃⟩ := by
      ext <;> simp [hb13_x1, he₁_x2 CommAssoc4Vec.e₃, hb13_x3, α₃]
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = ⟨0, α₁, 0, α₄⟩ := by
      ext <;> simp [he₂_x1 CommAssoc4Vec.e₃, hb23_x2, hb23_x3, α₄]
    refine ⟨α₁, α₂, α₃, α₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [hb12, hb13, hb14, hb23, hb24, hb34]; rfl
  · rintro ⟨α₁, α₂, α₃, α₄, rfl⟩
    exact isPoissonCocycle_a07PrimeCocycle α₁ α₂ α₃ α₄

/-! ### 2. Orthogonal-Similarity Automorphisms $\mathrm{Aut}(\mathcal{A}_{07}')$ and Invariants -/

/-- Symmetric bilinear-form matrix $J = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1
\end{pmatrix}$ defining the associative product on $\mathcal{A}_{07}'$. -/
def a07J : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private theorem a07J_mul_self : a07J * a07J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a07J, Matrix.mul_apply, Fin.sum_univ_three]

private def a07Vec3 (x : A07Prime) : Fin 3 → ℂ :=
  ![x.x₁, x.x₂, x.x₃]

private def autA07PrimeToFun (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) (a₄₄ : ℂ)
    (x : A07Prime) : A07Prime :=
  let u := A.mulVec (a07Vec3 x)
  ⟨u 0, u 1, u 2, dotProduct w (a07Vec3 x) + a₄₄ * x.x₄⟩

private theorem a07Vec3_autA07PrimeToFun (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ)
    (a₄₄ : ℂ) (x : A07Prime) :
    a07Vec3 (autA07PrimeToFun A w a₄₄ x) = A.mulVec (a07Vec3 x) := by
  ext i; fin_cases i <;> rfl

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{07}'$ determined by
$A \in M_3(\mathbb{C})$, $w \in \mathbb{C}^3$, and $a_{44} \in \mathbb{C}^\times$ satisfying
$A^T J A = a_{44} J$. -/
noncomputable def autA07Prime (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) (a₄₄ : ℂ)
    (ha₄₄ : a₄₄ ≠ 0) (hA : A.transpose * a07J * A = a₄₄ • a07J) :
    A07Prime ≃ₙₐ[ℂ] A07Prime :=
  let B : Matrix (Fin 3) (Fin 3) ℂ := a₄₄⁻¹ • (a07J * A.transpose * a07J)
  have hBA : B * A = 1 := by
    calc B * A
      _ = a₄₄⁻¹ • (a07J * A.transpose * a07J * A) := by rw [smul_mul_assoc]
      _ = a₄₄⁻¹ • (a07J * (A.transpose * a07J * A)) := by simp only [Matrix.mul_assoc]
      _ = a₄₄⁻¹ • (a07J * (a₄₄ • a07J)) := by rw [hA]
      _ = (a₄₄⁻¹ * a₄₄) • (a07J * a07J) := by rw [Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ ha₄₄, a07J_mul_self, one_smul]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  mkNonUnitalAlgEquivOfLinear
    (autA07PrimeToFun A w a₄₄)
    (fun y ↦
      let v := B.mulVec (a07Vec3 y)
      ⟨v 0, v 1, v 2, a₄₄⁻¹ * (y.x₄ - dotProduct w v)⟩)
    (fun x ↦ by
      have hv : B.mulVec (a07Vec3 (autA07PrimeToFun A w a₄₄ x)) = a07Vec3 x := by
        rw [a07Vec3_autA07PrimeToFun, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      ext
      · exact congrFun hv 0
      · exact congrFun hv 1
      · exact congrFun hv 2
      · dsimp only
        rw [hv]
        have h : (autA07PrimeToFun A w a₄₄ x).x₄ - dotProduct w (a07Vec3 x) = a₄₄ * x.x₄ := by
          dsimp only [autA07PrimeToFun]; ring
        rw [h, inv_mul_cancel_left₀ ha₄₄])
    (fun y ↦ by
      set v := B.mulVec (a07Vec3 y)
      have hv_vec : a07Vec3 ⟨v 0, v 1, v 2, a₄₄⁻¹ * (y.x₄ - dotProduct w v)⟩ = v := by
        ext i; fin_cases i <;> rfl
      have hu : A.mulVec v = a07Vec3 y := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      ext
      · dsimp only [autA07PrimeToFun]; rw [hv_vec]; exact congrFun hu 0
      · dsimp only [autA07PrimeToFun]; rw [hv_vec]; exact congrFun hu 1
      · dsimp only [autA07PrimeToFun]; rw [hv_vec]; exact congrFun hu 2
      · dsimp only [autA07PrimeToFun]; rw [hv_vec, mul_inv_cancel_left₀ ha₄₄]; ring)
    (fun x y ↦ by
      have hadd : a07Vec3 (x + y) = a07Vec3 x + a07Vec3 y := by ext i; fin_cases i <;> rfl
      ext <;> simp [autA07PrimeToFun, hadd, Matrix.mulVec_add]; ring)
    (fun c x ↦ by
      have hsmul : a07Vec3 (c • x) = c • a07Vec3 x := by ext i; fin_cases i <;> rfl
      ext <;> simp [autA07PrimeToFun, hsmul, Matrix.mulVec_smul, dotProduct_smul]; ring)
    (fun x y ↦ by
      have hquad : ∀ u v : Fin 3 → ℂ,
          dotProduct (A.mulVec u) (a07J.mulVec (A.mulVec v)) =
            dotProduct u ((A.transpose * a07J * A).mulVec v) := fun u v ↦ by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hmul4 : ∀ p q : A07Prime,
          (p * q).x₄ = dotProduct (a07Vec3 p) (a07J.mulVec (a07Vec3 q)) := fun p q ↦ by
        simp [a07Vec3, a07J, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      have h0vec : a07Vec3 (x * y) = 0 := by ext i; fin_cases i <;> rfl
      ext
      · dsimp only [autA07PrimeToFun]; rw [h0vec]; simp
      · dsimp only [autA07PrimeToFun]; rw [h0vec]; simp
      · dsimp only [autA07PrimeToFun]; rw [h0vec]; simp
      · rw [hmul4 (autA07PrimeToFun A w a₄₄ x) (autA07PrimeToFun A w a₄₄ y),
            a07Vec3_autA07PrimeToFun, a07Vec3_autA07PrimeToFun, hquad, hA]
        dsimp only [autA07PrimeToFun]
        rw [h0vec, dotProduct_zero, zero_add, hmul4 x y, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul])

@[simp] theorem autA07Prime_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) (a₄₄ : ℂ)
    (ha₄₄ : a₄₄ ≠ 0) (hA : A.transpose * a07J * A = a₄₄ • a07J) (x : A07Prime) :
    autA07Prime A w a₄₄ ha₄₄ hA x =
      ⟨(A.mulVec ![x.x₁, x.x₂, x.x₃]) 0,
       (A.mulVec ![x.x₁, x.x₂, x.x₃]) 1,
       (A.mulVec ![x.x₁, x.x₂, x.x₃]) 2,
       dotProduct w ![x.x₁, x.x₂, x.x₃] + a₄₄ * x.x₄⟩ := by
  simp [autA07Prime, autA07PrimeToFun, a07Vec3]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{07}')$. -/
theorem exists_autA07Prime_eq (φ : A07Prime ≃ₙₐ[ℂ] A07Prime) :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) (a₄₄ : ℂ)
      (ha₄₄ : a₄₄ ≠ 0) (hA : A.transpose * a07J * A = a₄₄ • a07J),
      φ = autA07Prime A w a₄₄ ha₄₄ hA := by
  let b : Fin 3 → A07Prime := ![CommAssoc4Vec.e₁, CommAssoc4Vec.e₂, CommAssoc4Vec.e₃]
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ a07Vec3 (φ (b j)) i
  let w : Fin 3 → ℂ := fun j ↦ (φ (b j)).x₄
  let a₄₄ : ℂ := (φ CommAssoc4Vec.e₄).x₄
  have he₄_ann : ∀ z : A07Prime, φ CommAssoc4Vec.e₄ * z = 0 := fun z ↦ by
    have h0 : (CommAssoc4Vec.e₄ : A07Prime) * φ.symm z = 0 := by ext <;> simp
    rw [← φ.apply_symm_apply z, ← map_mul, h0, map_zero]
  have he₄ : φ CommAssoc4Vec.e₄ = ⟨0, 0, 0, a₄₄⟩ := by
    have hx1 : (φ CommAssoc4Vec.e₄).x₁ = 0 := by
      simpa using congrArg CommAssoc4Vec.x₄ (he₄_ann CommAssoc4Vec.e₂)
    have hx2 : (φ CommAssoc4Vec.e₄).x₂ = 0 := by
      simpa using congrArg CommAssoc4Vec.x₄ (he₄_ann CommAssoc4Vec.e₁)
    have hx3 : (φ CommAssoc4Vec.e₄).x₃ = 0 := by
      simpa using congrArg CommAssoc4Vec.x₄ (he₄_ann CommAssoc4Vec.e₃)
    ext <;> simp [hx1, hx2, hx3, a₄₄]
  have ha₄₄ : a₄₄ ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg CommAssoc4Vec.x₄
      ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp (by rw [he₄, h0]; ext <;> simp)))
  have hA : A.transpose * a07J * A = a₄₄ • a07J := by
    ext i j
    have hentry : (A.transpose * a07J * A) i j = (φ (b i) * φ (b j)).x₄ := by
      simp [A, a07Vec3, a07J, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; ring
    rw [hentry, ← map_mul]
    fin_cases i <;> fin_cases j <;>
      simp [b, a07J, he₄,
        show (CommAssoc4Vec.e₁ : A07Prime) * CommAssoc4Vec.e₁ = 0 by ext <;> simp,
        show (CommAssoc4Vec.e₁ : A07Prime) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₄ by ext <;> simp,
        show (CommAssoc4Vec.e₁ : A07Prime) * CommAssoc4Vec.e₃ = 0 by ext <;> simp,
        show (CommAssoc4Vec.e₂ : A07Prime) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₄ by ext <;> simp,
        show (CommAssoc4Vec.e₂ : A07Prime) * CommAssoc4Vec.e₂ = 0 by ext <;> simp,
        show (CommAssoc4Vec.e₂ : A07Prime) * CommAssoc4Vec.e₃ = 0 by ext <;> simp,
        show (CommAssoc4Vec.e₃ : A07Prime) * CommAssoc4Vec.e₁ = 0 by ext <;> simp,
        show (CommAssoc4Vec.e₃ : A07Prime) * CommAssoc4Vec.e₂ = 0 by ext <;> simp,
        show (CommAssoc4Vec.e₃ : A07Prime) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ by ext <;> simp]
  refine ⟨A, w, a₄₄, ha₄₄, hA, ?_⟩
  have hb0 : φ CommAssoc4Vec.e₁ = ⟨A 0 0, A 1 0, A 2 0, w 0⟩ := by ext <;> rfl
  have hb1 : φ CommAssoc4Vec.e₂ = ⟨A 0 1, A 1 1, A 2 1, w 1⟩ := by ext <;> rfl
  have hb2 : φ CommAssoc4Vec.e₃ = ⟨A 0 2, A 1 2, A 2 2, w 2⟩ := by ext <;> rfl
  ext x <;>
    (conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]) <;>
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hb0, hb1, hb2, he₄] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private def a07Skew (α₂ α₃ α₄ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, α₂, α₃; -α₂, 0, α₄; -α₃, -α₄, 0]

private theorem actCocycle_a07PrimeCocycle_eq_iff (α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℂ)
    (φ : A07Prime ≃ₙₐ[ℂ] A07Prime) :
    actCocycle (a07PrimeCocycle α₁ α₂ α₃ α₄) φ = a07PrimeCocycle β₁ β₂ β₃ β₄ ↔
      a07PrimeCocycle α₁ α₂ α₃ α₄ (φ CommAssoc4Vec.e₁) (φ CommAssoc4Vec.e₂) =
        φ ⟨0, 0, β₁, β₂⟩ ∧
      a07PrimeCocycle α₁ α₂ α₃ α₄ (φ CommAssoc4Vec.e₁) (φ CommAssoc4Vec.e₃) =
        φ ⟨-β₁, 0, 0, β₃⟩ ∧
      a07PrimeCocycle α₁ α₂ α₃ α₄ (φ CommAssoc4Vec.e₂) (φ CommAssoc4Vec.e₃) =
        φ ⟨0, β₁, 0, β₄⟩ := by
  have hmem : actCocycle (a07PrimeCocycle α₁ α₂ α₃ α₄) φ ∈ poissonTwoCocycles ℂ A07Prime :=
    actCocycle_mem_poissonTwoCocycles (isPoissonCocycle_a07PrimeCocycle α₁ α₂ α₃ α₄) φ
  obtain ⟨γ₁, γ₂, γ₃, γ₄, hγ⟩ := (mem_poissonTwoCocycles_a07Prime_iff _).mp hmem
  constructor
  · intro h
    have h12 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₂)
    have h13 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₃)
    have h23 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₂)) CommAssoc4Vec.e₃)
    exact ⟨by simpa [actCocycle_apply] using h12,
           by simpa [actCocycle_apply] using h13,
           by simpa [actCocycle_apply] using h23⟩
  · rintro ⟨h12, h13, h23⟩
    rw [hγ]
    have g12 : a07PrimeCocycle γ₁ γ₂ γ₃ γ₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ =
        ⟨0, 0, β₁, β₂⟩ := by rw [← hγ, actCocycle_apply, h12, φ.symm_apply_apply]
    have g13 : a07PrimeCocycle γ₁ γ₂ γ₃ γ₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ =
        ⟨-β₁, 0, 0, β₃⟩ := by rw [← hγ, actCocycle_apply, h13, φ.symm_apply_apply]
    have g23 : a07PrimeCocycle γ₁ γ₂ γ₃ γ₄ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ =
        ⟨0, β₁, 0, β₄⟩ := by rw [← hγ, actCocycle_apply, h23, φ.symm_apply_apply]
    have e1 : γ₁ = β₁ := by simpa using congrArg CommAssoc4Vec.x₃ g12
    have e2 : γ₂ = β₂ := by simpa using congrArg CommAssoc4Vec.x₄ g12
    have e3 : γ₃ = β₃ := by simpa using congrArg CommAssoc4Vec.x₄ g13
    have e4 : γ₄ = β₄ := by simpa using congrArg CommAssoc4Vec.x₄ g23
    rw [e1, e2, e3, e4]

private theorem actCocycle_a07Prime_zero_one_iff (α₂ α₃ α₄ β₂ β₃ β₄ : ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) (a₄₄ : ℂ)
    (ha₄₄ : a₄₄ ≠ 0) (hA : A.transpose * a07J * A = a₄₄ • a07J) :
    actCocycle (a07PrimeCocycle 0 α₂ α₃ α₄) (autA07Prime A w a₄₄ ha₄₄ hA) =
      a07PrimeCocycle 0 β₂ β₃ β₄ ↔
      A.transpose * a07Skew α₂ α₃ α₄ * A = a₄₄ • a07Skew β₂ β₃ β₄ := by
  set φ := autA07Prime A w a₄₄ ha₄₄ hA
  have hbilin : ∀ p q : A07Prime,
      (a07PrimeCocycle 0 α₂ α₃ α₄ (φ p) (φ q)).x₄ =
        dotProduct (a07Vec3 p) ((A.transpose * a07Skew α₂ α₃ α₄ * A).mulVec (a07Vec3 q)) :=
    fun p q ↦ by
      simp [φ, a07Vec3, a07Skew, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Fin.sum_univ_three]; ring
  constructor
  · intro hact
    rw [actCocycle_a07PrimeCocycle_eq_iff] at hact
    rcases hact with ⟨h12, h13, h23⟩
    set M := A.transpose * a07Skew α₂ α₃ α₄ * A
    have e12 : M 0 1 = a₄₄ * β₂ := by
      have h4 := congrArg CommAssoc4Vec.x₄ h12
      rw [hbilin] at h4
      simpa [φ, a07Vec3, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h4
    have e13 : M 0 2 = a₄₄ * β₃ := by
      have h4 := congrArg CommAssoc4Vec.x₄ h13
      rw [hbilin] at h4
      simpa [φ, a07Vec3, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h4
    have e23 : M 1 2 = a₄₄ * β₄ := by
      have h4 := congrArg CommAssoc4Vec.x₄ h23
      rw [hbilin] at h4
      simpa [φ, a07Vec3, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h4
    have hskew : ∀ i j : Fin 3, M j i = -M i j := fun i j ↦ by
      dsimp only [M]; simp [a07Skew, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hdiag : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
      dsimp only [M]; simp [a07Skew, Matrix.mul_apply, Fin.sum_univ_three]; ring
    ext i j
    fin_cases i <;> fin_cases j
    · exact (hdiag 0).trans (by simp [a07Skew])
    · exact e12.trans (by simp [a07Skew])
    · exact e13.trans (by simp [a07Skew])
    · exact (hskew 0 1).trans (by rw [e12]; simp [a07Skew])
    · exact (hdiag 1).trans (by simp [a07Skew])
    · exact e23.trans (by simp [a07Skew])
    · exact (hskew 0 2).trans (by rw [e13]; simp [a07Skew])
    · exact (hskew 1 2).trans (by rw [e23]; simp [a07Skew])
    · exact (hdiag 2).trans (by simp [a07Skew])
  · intro hmat
    rw [actCocycle_a07PrimeCocycle_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext
      · simp [φ, Matrix.mulVec]
      · simp [φ, Matrix.mulVec]
      · simp [φ, Matrix.mulVec]
      · rw [hbilin, hmat]
        simp [φ, a07Vec3, a07Skew, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    · ext
      · simp [φ, Matrix.mulVec]
      · simp [φ, Matrix.mulVec]
      · simp [φ, Matrix.mulVec]
      · rw [hbilin, hmat]
        simp [φ, a07Vec3, a07Skew, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    · ext
      · simp [φ, Matrix.mulVec]
      · simp [φ, Matrix.mulVec]
      · simp [φ, Matrix.mulVec]
      · rw [hbilin, hmat]
        simp [φ, a07Vec3, a07Skew, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

private theorem a07Prime_alpha1_zero_and_discriminant_invariant
    {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℂ} {φ : A07Prime ≃ₙₐ[ℂ] A07Prime}
    (hact : actCocycle (a07PrimeCocycle α₁ α₂ α₃ α₄) φ = a07PrimeCocycle β₁ β₂ β₃ β₄)
    (hα₁ : α₁ = 0) :
    β₁ = 0 ∧ β₂ ^ 2 - 2 * β₃ * β₄ = α₂ ^ 2 - 2 * α₃ * α₄ := by
  subst hα₁
  obtain ⟨A, w, a₄₄, ha₄₄, hA, rfl⟩ := exists_autA07Prime_eq φ
  have hβ₁ : β₁ = 0 := by
    have hmem := (actCocycle_a07PrimeCocycle_eq_iff 0 α₂ α₃ α₄ β₁ β₂ β₃ β₄
      (autA07Prime A w a₄₄ ha₄₄ hA)).mp hact
    have c1 : (autA07Prime A w a₄₄ ha₄₄ hA ⟨0, 0, β₁, β₂⟩).x₁ = 0 := by
      simpa using (congrArg CommAssoc4Vec.x₁ hmem.1).symm
    have c2 : (autA07Prime A w a₄₄ ha₄₄ hA ⟨0, 0, β₁, β₂⟩).x₂ = 0 := by
      simpa using (congrArg CommAssoc4Vec.x₂ hmem.1).symm
    have c3 : (autA07Prime A w a₄₄ ha₄₄ hA ⟨0, 0, β₁, β₂⟩).x₃ = 0 := by
      simpa using (congrArg CommAssoc4Vec.x₃ hmem.1).symm
    have hmul0 : A.mulVec ![0, 0, β₁] = 0 := by
      ext i; fin_cases i
      · simpa using c1
      · simpa using c2
      · simpa using c3
    let B : Matrix (Fin 3) (Fin 3) ℂ := a₄₄⁻¹ • (a07J * A.transpose * a07J)
    have hBA : B * A = 1 := by
      calc B * A
        _ = a₄₄⁻¹ • (a07J * (A.transpose * a07J * A)) := by
          rw [smul_mul_assoc]; simp only [Matrix.mul_assoc]
        _ = (a₄₄⁻¹ * a₄₄) • (a07J * a07J) := by rw [hA, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [inv_mul_cancel₀ ha₄₄, a07J_mul_self, one_smul]
    have hv0 : (![0, 0, β₁] : Fin 3 → ℂ) = 0 := by
      calc (![0, 0, β₁] : Fin 3 → ℂ)
        _ = (B * A).mulVec ![0, 0, β₁] := by rw [hBA, Matrix.one_mulVec]
        _ = B.mulVec (A.mulVec ![0, 0, β₁]) := (Matrix.mulVec_mulVec _ B A).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    exact congrFun hv0 2
  subst hβ₁
  refine ⟨rfl, ?_⟩
  have hmat := (actCocycle_a07Prime_zero_one_iff α₂ α₃ α₄ β₂ β₃ β₄ A w a₄₄ ha₄₄ hA).mp hact
  let B : Matrix (Fin 3) (Fin 3) ℂ := a₄₄⁻¹ • (a07J * A.transpose * a07J)
  have hBA : B * A = 1 := by
    calc B * A
      _ = a₄₄⁻¹ • (a07J * (A.transpose * a07J * A)) := by
        rw [smul_mul_assoc]; simp only [Matrix.mul_assoc]
      _ = (a₄₄⁻¹ * a₄₄) • (a07J * a07J) := by rw [hA, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ ha₄₄, a07J_mul_self, one_smul]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  let Mα := a07J * a07Skew α₂ α₃ α₄
  let Mβ := a07J * a07Skew β₂ β₃ β₄
  have hsim : Mβ = B * Mα * A := by
    have hΩ : a07Skew β₂ β₃ β₄ = a₄₄⁻¹ • (A.transpose * a07Skew α₂ α₃ α₄ * A) := by
      rw [hmat, smul_smul, inv_mul_cancel₀ ha₄₄, one_smul]
    dsimp only [Mβ, Mα, B]
    rw [hΩ, Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc]
    congr 1
    calc a07J * (A.transpose * a07Skew α₂ α₃ α₄ * A)
      _ = a07J * A.transpose * 1 * a07Skew α₂ α₃ α₄ * A := by simp [Matrix.mul_assoc]
      _ = a07J * A.transpose * (a07J * a07J) * a07Skew α₂ α₃ α₄ * A := by rw [a07J_mul_self]
      _ = a07J * A.transpose * a07J * (a07J * a07Skew α₂ α₃ α₄) * A := by
        simp only [Matrix.mul_assoc]
  have hsq : Mβ * Mβ = B * (Mα * Mα) * A := by
    calc Mβ * Mβ
      _ = (B * Mα * A) * (B * Mα * A) := by rw [hsim]
      _ = B * Mα * (A * B) * Mα * A := by simp only [Matrix.mul_assoc]
      _ = B * (Mα * Mα) * A := by rw [hAB]; simp [Matrix.mul_assoc]
  have htr : Matrix.trace (Mβ * Mβ) = Matrix.trace (Mα * Mα) := by
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have htr_eval : ∀ x₂ x₃ x₄ : ℂ,
      Matrix.trace ((a07J * a07Skew x₂ x₃ x₄) * (a07J * a07Skew x₂ x₃ x₄)) =
        2 * (x₂ ^ 2 - 2 * x₃ * x₄) := fun x₂ x₃ x₄ ↦ by
    simp [Matrix.trace, a07J, a07Skew, Fin.sum_univ_three]; ring
  rw [htr_eval, htr_eval] at htr
  exact mul_left_cancel₀ two_ne_zero htr

/-! ### 3. Orbit Classification, Parameter Criterion for $\mathcal{P}_{4,31}^\alpha$, and
Pairwise Non-Isomorphism -/

private theorem exists_a07_cases {m : PoissonModel4} (hm : m.baseIndex = 6) :
    m = .p4_29 ∨ m = .p4_30 ∨ ∃ α : ℂ, m = .p4_31 α := by
  cases m with
  | p4_29 => exact Or.inl rfl
  | p4_30 => exact Or.inr (Or.inl rfl)
  | p4_31 α => exact Or.inr (Or.inr ⟨α, rfl⟩)
  | _ => cases hm

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{07}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 6` ($\mathcal{P}_{4,29}, \mathcal{P}_{4,30}, \mathcal{P}_{4,31}^\alpha$). -/
theorem exists_poissonModel4_equiv_of_base_a07 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A07) :
    ∃ m : PoissonModel4, m.baseIndex = 6 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ :=
    exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv (e.trans a07EquivA07Prime)
  obtain ⟨α₁, α₂, α₃, α₄, hθ⟩ := (mem_poissonTwoCocycles_a07Prime_iff θ.1).mp θ.2
  by_cases h₁ : α₁ = 0
  · by_cases h₃ : α₃ = 0
    · by_cases h₂ : α₂ = 0
      · by_cases h₄ : α₄ = 0
        · have heq : P ≃ₚₐ[ℂ] P4_31 0 := eP.trans
            (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_31 0)
              (NonUnitalAlgEquiv.refl ℂ A07Prime)
              (by rw [actCocycle_refl, hθ, h₁, h₂, h₃, h₄, cocycleP4_31_val]
                  ext x y <;> simp)).symm
          exact ⟨.p4_31 0, rfl, ⟨heq⟩⟩
        · let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, -α₄ ^ 2, 0; -1, 0, 0; 0, 0, -α₄]
          have hA : A.transpose * a07J * A = (α₄ ^ 2) • a07J := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [A, a07J, Matrix.mul_apply, Fin.sum_univ_three]; ring
          let φ := autA07Prime A 0 (α₄ ^ 2) (pow_ne_zero 2 h₄) hA
          have hc : cocycleP4_30.1 = a07PrimeCocycle 0 0 1 0 := by
            rw [cocycleP4_30_val]; ext x y <;> simp
          have heq : P ≃ₚₐ[ℂ] P4_30 := eP.trans
            (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_30) φ (by
              rw [hθ, h₁, h₂, h₃, hc, actCocycle_a07Prime_zero_one_iff]
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [A, a07Skew, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)).symm
          exact ⟨.p4_30, rfl, ⟨heq⟩⟩
      · let c := 2 * α₂ ^ 2
        have ha₄₄ : c ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 h₂))
        let A : Matrix (Fin 3) (Fin 3) ℂ :=
          !![2 * α₂ ^ 2, -α₄ ^ 2, 2 * α₂ * α₄; 0, 2 * α₂ ^ 2, 0; 0, -2 * α₂ * α₄, 2 * α₂ ^ 2]
        have hA : A.transpose * a07J * A = (c ^ 2) • a07J := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [A, a07J, c, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
        let φ := autA07Prime A 0 (c ^ 2) ha₄₄ hA
        have hc : (cocycleP4_31 α₂).1 = a07PrimeCocycle 0 α₂ 0 0 := by
          rw [cocycleP4_31_val]; ext x y <;> simp
        have heq : P ≃ₚₐ[ℂ] P4_31 α₂ := eP.trans
          (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_31 α₂) φ (by
            rw [hθ, h₁, h₃, hc, actCocycle_a07Prime_zero_one_iff]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero,
                A, a07Skew, c, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)).symm
        exact ⟨.p4_31 α₂, rfl, ⟨heq⟩⟩
    · let lam := α₂ ^ 2 - 2 * α₃ * α₄
      by_cases hlam : lam = 0
      · have hsq_eq : α₂ ^ 2 = 2 * α₃ * α₄ := sub_eq_zero.mp hlam
        let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, -α₃ * α₄, α₂; 0, α₃ ^ 2, 0; 0, -α₂ * α₃, α₃]
        have hA : A.transpose * a07J * A = (α₃ ^ 2) • a07J := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero,
              A, a07J, Matrix.mul_apply, Fin.sum_univ_three] <;>
            ring_nf; simp only [hsq_eq]; ring
        let φ := autA07Prime A 0 (α₃ ^ 2) (pow_ne_zero 2 h₃) hA
        have hc : cocycleP4_30.1 = a07PrimeCocycle 0 0 1 0 := by
          rw [cocycleP4_30_val]; ext x y <;> simp
        have heq : P ≃ₚₐ[ℂ] P4_30 := eP.trans
          (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_30) φ (by
            rw [hθ, h₁, hc, actCocycle_a07Prime_zero_one_iff]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero,
                A, a07Skew, Matrix.mul_apply, Fin.sum_univ_three] <;>
              ring_nf)).symm
        exact ⟨.p4_30, rfl, ⟨heq⟩⟩
      · obtain ⟨s, hs⟩ := exists_complex_sq_eq lam
        have hs_ne : s ≠ 0 := fun h0 ↦ hlam (by rw [← hs, h0, sq, mul_zero])
        let c := 2 * α₃ ^ 2 * s ^ 2
        have hc_ne : c ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h₃)) (pow_ne_zero 2 hs_ne)
        have ha₄₄ : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
        let A : Matrix (Fin 3) (Fin 3) ℂ :=
          !![2 * s ^ 2 * (α₃ * α₄ - α₂ ^ 2 - s * α₂),
             -α₃ ^ 2 * (α₃ * α₄ - α₂ ^ 2 + s * α₂),
             2 * α₃ ^ 2 * s * α₄;
             2 * s ^ 2 * α₃ ^ 2,
             -α₃ ^ 2 * α₃ ^ 2,
             -2 * α₃ ^ 2 * s * α₃;
             -2 * s ^ 2 * α₃ * (α₂ + s),
             α₃ ^ 2 * α₃ * (α₂ - s),
             2 * α₃ ^ 2 * s * α₂]
        have hs2 : s ^ 2 = α₂ ^ 2 - 2 * α₃ * α₄ := hs
        have hs3 : s ^ 3 = s * (α₂ ^ 2 - 2 * α₃ * α₄) := by linear_combination s * hs
        have hs4 : s ^ 4 = (α₂ ^ 2 - 2 * α₃ * α₄) ^ 2 := by
          linear_combination (s ^ 2 + α₂ ^ 2 - 2 * α₃ * α₄) * hs
        have hs5 : s ^ 5 = s * (α₂ ^ 2 - 2 * α₃ * α₄) ^ 2 := by
          linear_combination s * (s ^ 2 + α₂ ^ 2 - 2 * α₃ * α₄) * hs
        have hs6 : s ^ 6 = (α₂ ^ 2 - 2 * α₃ * α₄) ^ 3 := by
          linear_combination
            (s ^ 4 + s ^ 2 * (α₂ ^ 2 - 2 * α₃ * α₄) + (α₂ ^ 2 - 2 * α₃ * α₄) ^ 2) * hs
        have hA : A.transpose * a07J * A = (c ^ 2) • a07J := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero,
              A, a07J, c, Matrix.mul_apply, Fin.sum_univ_three]
          all_goals ring_nf
          all_goals try rw [hs2]
          all_goals try rw [hs4]
          all_goals try rw [hs6]
          all_goals ring
        let φ := autA07Prime A 0 (c ^ 2) ha₄₄ hA
        have hc_coc : (cocycleP4_31 s).1 = a07PrimeCocycle 0 s 0 0 := by
          rw [cocycleP4_31_val]; ext x y <;> simp
        have heq : P ≃ₚₐ[ℂ] P4_31 s := eP.trans
          (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_31 s) φ (by
            rw [hθ, h₁, hc_coc, actCocycle_a07Prime_zero_one_iff]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero,
                A, a07Skew, c, Matrix.mul_apply, Fin.sum_univ_three]
            all_goals ring_nf
            all_goals rw [hs3]
            all_goals rw [hs5]
            all_goals ring)).symm
        exact ⟨.p4_31 s, rfl, ⟨heq⟩⟩
  · have hu : α₁ * α₁⁻¹ = 1 := mul_inv_cancel₀ h₁
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![α₁⁻¹, 0, 0; 0, α₁⁻¹, 0; 0, 0, α₁⁻¹]
    let w : Fin 3 → ℂ := ![-α₃ * (α₁⁻¹) ^ 2, α₄ * (α₁⁻¹) ^ 2, α₂ * (α₁⁻¹) ^ 2]
    have hA : A.transpose * a07J * A = ((α₁⁻¹) ^ 2) • a07J := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, a07J, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    let φ := autA07Prime A w ((α₁⁻¹) ^ 2) (pow_ne_zero 2 (inv_ne_zero h₁)) hA
    have hc : cocycleP4_29.1 = a07PrimeCocycle 1 0 0 0 := by
      rw [cocycleP4_29_val]; ext x y <;> simp
    have heq : P ≃ₚₐ[ℂ] P4_29 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_29) φ (by
        rw [hθ, hc, actCocycle_a07PrimeCocycle_eq_iff]
        refine ⟨?_, ?_, ?_⟩
        · ext
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            linear_combination α₁⁻¹ * hu
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        · ext
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            linear_combination α₁⁻¹ * hu
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        · ext
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            linear_combination α₁⁻¹ * hu
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · simp [φ, A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)).symm
    exact ⟨.p4_29, rfl, ⟨heq⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,31}^\alpha$:
$\mathcal{P}_{4,31}^\alpha \cong \mathcal{P}_{4,31}^\beta$ if and only if
$\alpha^2 = \beta^2$. -/
theorem p4_31_equiv_iff (α β : ℂ) :
    Nonempty (P4_31 α ≃ₚₐ[ℂ] P4_31 β) ↔ α ^ 2 = β ^ 2 := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hc : ∀ γ : ℂ, (cocycleP4_31 γ).1 = a07PrimeCocycle 0 γ 0 0 := fun γ ↦ by
    rw [cocycleP4_31_val]; ext x y <;> simp
  constructor
  · rintro ⟨φ, hφ⟩
    rw [hc α, hc β] at hφ
    have hdisc := (a07Prime_alpha1_zero_and_discriminant_invariant hφ rfl).2
    simpa using hdisc.symm
  · intro hsq
    have hfac : (β - α) * (β + α) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hab : α = β := (sub_eq_zero.mp h1).symm
      subst hab
      exact ⟨NonUnitalAlgEquiv.refl ℂ A07Prime, actCocycle_refl _⟩
    · have hab : β = -α := eq_neg_of_add_eq_zero_left h2
      subst hab
      let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, -1]
      have hA : A.transpose * a07J * A = (1 : ℂ) • a07J := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, a07J, Matrix.mul_apply, Fin.sum_univ_three]
      refine ⟨autA07Prime A 0 1 one_ne_zero hA, ?_⟩
      rw [hc α, hc (-α), actCocycle_a07Prime_zero_one_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, a07Skew, Matrix.mul_apply, Fin.sum_univ_three]

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{07}$ ($\mathcal{P}_{4,29}, \mathcal{P}_{4,30}, \mathcal{P}_{4,31}^\alpha$). -/
theorem poissonModel4_equiv_iff_of_base_a07 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 6) (h₂ : m₂.baseIndex = 6) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_31 α ∧ m₂ = .p4_31 β ∧ α ^ 2 = β ^ 2) := by
  have c29 : cocycleP4_29.1 = a07PrimeCocycle 1 0 0 0 := by
    rw [cocycleP4_29_val]; ext x y <;> simp
  have c30 : cocycleP4_30.1 = a07PrimeCocycle 0 0 1 0 := by
    rw [cocycleP4_30_val]; ext x y <;> simp
  have c31 : ∀ γ : ℂ, (cocycleP4_31 γ).1 = a07PrimeCocycle 0 γ 0 0 := fun γ ↦ by
    rw [cocycleP4_31_val]; ext x y <;> simp
  have not_30_29 : ¬ Nonempty (P4_30 ≃ₚₐ[ℂ] P4_29) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c30, c29] at hφ
    exact (one_ne_zero (α := ℂ)) (a07Prime_alpha1_zero_and_discriminant_invariant hφ rfl).1
  have not_31_29 : ∀ α : ℂ, ¬ Nonempty (P4_31 α ≃ₚₐ[ℂ] P4_29) := fun α h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c31, c29] at hφ
    exact (one_ne_zero (α := ℂ)) (a07Prime_alpha1_zero_and_discriminant_invariant hφ rfl).1
  have not_30_31 : ∀ α : ℂ, ¬ Nonempty (P4_30 ≃ₚₐ[ℂ] P4_31 α) := fun α h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    have hdisc := (a07Prime_alpha1_zero_and_discriminant_invariant
      (by rwa [c30, c31] at hφ) rfl).2
    have hα0 : α = 0 := by
      have hsq : α ^ 2 = 0 := by simpa using hdisc
      rwa [sq, mul_self_eq_zero] at hsq
    subst hα0
    rcases h with ⟨e⟩
    obtain ⟨ψ, hψ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp ⟨e.symm⟩
    have hc0 : (cocycleP4_31 0).1 = 0 := by rw [cocycleP4_31_val]; ext x y <;> simp
    rw [hc0, zero_actCocycle, cocycleP4_30_val] at hψ
    have h13 := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hψ) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₃
    exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₄ h13).symm)
  constructor
  · intro heqv
    rcases exists_a07_cases h₁ with rfl | rfl | ⟨α, rfl⟩ <;>
      rcases exists_a07_cases h₂ with rfl | rfl | ⟨β, rfl⟩
    · exact Or.inl rfl
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ not_30_29
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ (not_31_29 β)
    · exact absurd heqv not_30_29
    · exact Or.inl rfl
    · exact absurd heqv (not_30_31 β)
    · exact absurd heqv (not_31_29 α)
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ (not_30_31 α)
    · exact Or.inr ⟨α, β, rfl, rfl, (p4_31_equiv_iff α β).mp heqv⟩
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩)
    · exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · exact (p4_31_equiv_iff α β).mpr hab

end Papers.arxiv_2410_07957
