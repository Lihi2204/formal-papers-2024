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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Poisson $2$-Cocycles and $\mathrm{Aut}(\mathcal{A}_{02})$-Orbits over $\mathcal{A}_{02}$

This module formalizes the $\mathcal{A}_{02}$ ($e_1^2 = e_2$) branch of the classification of
four-dimensional complex Poisson algebras from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».a02Cocycle`,
  `Papers.«arxiv-2410.07957».isPoissonCocycle_a02Cocycle_iff`, and
  `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a02_iff`: explicit $9$-parameter description
  and quadratic Jacobi characterization of $Z^2(\mathcal{A}_{02}, \mathcal{A}_{02})$.
* `Papers.«arxiv-2410.07957».autA02` and `Papers.«arxiv-2410.07957».exists_autA02_eq`:
  explicit constructor and complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{02})$.
* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a02`: every complex Poisson
  algebra whose associative reduct is isomorphic to $\mathcal{A}_{02}$ is isomorphic to one of
  $\mathcal{P}_{4,1}, \dots, \mathcal{P}_{4,12}$.
* `Papers.«arxiv-2410.07957».p4_4_equiv_iff` and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a02`: complete parameter equivalence
  criterion $(\alpha - \beta)(\alpha \beta - 1) = 0$ for $\mathcal{P}_{4,4}^\alpha$ and pairwise
  non-isomorphism across $\mathcal{P}_{4,1}, \dots, \mathcal{P}_{4,12}$.

## Source correspondence

* Section 4, case $(\mathcal{P}, \cdot) = \mathcal{A}_{02}$ (lines 842–1181 of
  `Poisson_algebras.tex`), applying `\label{[1 0]}` and proving the $\mathcal{A}_{02}$ part of
  `\label{main}` (lines 388–466, 800–801).

## Formalization notes

None in the $\mathcal{A}_{02}$ branch.
-/

public section

namespace Papers.arxiv_2410_07957

private lemma sq_eq_zero {z : ℂ} (h : z ^ 2 = 0) : z = 0 := by
  rw [sq, mul_self_eq_zero] at h
  exact h

/-! ### 1. Characterization of $Z^2(\mathcal{A}_{02}, \mathcal{A}_{02})$ -/

/-- Nine-parameter skew-symmetric bilinear map on $\mathcal{A}_{02}$ corresponding to
$\theta = (0, \alpha_1 \Delta_{1,3} + \alpha_2 \Delta_{1,4} + \alpha_3 \Delta_{3,4},
\alpha_4 \Delta_{1,3} + \alpha_5 \Delta_{1,4} + \alpha_6 \Delta_{3,4},
\alpha_7 \Delta_{1,3} + \alpha_8 \Delta_{1,4} + \alpha_9 \Delta_{3,4})$. -/
def a02Cocycle (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) : A02 →ₗ[ℂ] A02 →ₗ[ℂ] A02 :=
  vec4SkewBilin .a02 0 ⟨0, α₁, α₄, α₇⟩ ⟨0, α₂, α₅, α₈⟩ 0 0 ⟨0, α₃, α₆, α₉⟩

theorem a02Cocycle_apply (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (x y : A02) :
    a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ x y =
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) • (⟨0, α₁, α₄, α₇⟩ : A02) +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) • (⟨0, α₂, α₅, α₈⟩ : A02) +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) • (⟨0, α₃, α₆, α₉⟩ : A02) := by
  change vec4SkewBilin .a02 0 ⟨0, α₁, α₄, α₇⟩ ⟨0, α₂, α₅, α₈⟩ 0 0 ⟨0, α₃, α₆, α₉⟩ x y = _
  rw [vec4SkewBilin_apply]
  simp only [smul_zero, zero_add, add_zero]

@[simp] theorem a02Cocycle_self (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (x : A02) :
    a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ x x = 0 :=
  vec4SkewBilin_self .a02 0 ⟨0, α₁, α₄, α₇⟩ ⟨0, α₂, α₅, α₈⟩ 0 0 ⟨0, α₃, α₆, α₉⟩ x

@[simp] theorem a02Cocycle_x₁ (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (x y : A02) :
    (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ x y).x₁ = 0 := by
  rw [a02Cocycle_apply]; simp

@[simp] theorem a02Cocycle_x₂ (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (x y : A02) :
    (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ x y).x₂ =
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * α₁ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₂ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * α₃ := by
  rw [a02Cocycle_apply]; simp

@[simp] theorem a02Cocycle_x₃ (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (x y : A02) :
    (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ x y).x₃ =
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * α₄ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₅ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * α₆ := by
  rw [a02Cocycle_apply]; simp

@[simp] theorem a02Cocycle_x₄ (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (x y : A02) :
    (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ x y).x₄ =
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * α₇ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₈ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * α₉ := by
  rw [a02Cocycle_apply]; simp

@[simp] theorem coordForm_a02Cocycle_zero (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) :
    coordForm (CommAssoc4Vec.basis .a02) (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉) 0 = 0 := by
  change coordForm (CommAssoc4Vec.basis .a02) (vec4SkewBilin .a02 _ _ _ _ _ _) 0 = 0
  rw [coordForm_vec4SkewBilin_zero]
  ext x y; simp

/-- Necessary and sufficient Jacobi equations for `a02Cocycle α₁ … α₉` to be a Poisson
$2$-cocycle on $\mathcal{A}_{02}$. -/
theorem isPoissonCocycle_a02Cocycle_iff (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) :
    IsPoissonCocycle ℂ (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉) ↔
      α₄ * α₉ - α₆ * α₇ = 0 ∧
      α₅ * α₉ - α₆ * α₈ = 0 ∧
      α₁ * α₆ + α₂ * α₉ - α₃ * α₄ - α₃ * α₈ = 0 := by
  constructor
  · intro hθ
    have hj := hθ.jacobi CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄
    have hx4 := congrArg CommAssoc4Vec.x₄ hj
    have hx3 := congrArg CommAssoc4Vec.x₃ hj
    have hx2 := congrArg CommAssoc4Vec.x₂ hj
    simp only [CommAssoc4Vec.add_x₂, CommAssoc4Vec.add_x₃, CommAssoc4Vec.add_x₄,
      CommAssoc4Vec.zero_x₂, CommAssoc4Vec.zero_x₃, CommAssoc4Vec.zero_x₄,
      a02Cocycle_x₁, a02Cocycle_x₂, a02Cocycle_x₃, a02Cocycle_x₄,
      CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₃, CommAssoc4Vec.e₁_x₄,
      CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄,
      CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₃, CommAssoc4Vec.e₄_x₄] at hx2 hx3 hx4
    exact ⟨by linear_combination hx4, by linear_combination -hx3, by linear_combination -hx2⟩
  · rintro ⟨hq1, hq2, hq3⟩
    change IsPoissonCocycle ℂ (vec4SkewBilin .a02 0 ⟨0, α₁, α₄, α₇⟩ ⟨0, α₂, α₅, α₈⟩ 0 0
      ⟨0, α₃, α₆, α₉⟩)
    refine isPoissonCocycle_vec4SkewBilin ?_ ?_ ?_ ?_
      (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    · ext <;> simp [vec4SkewBilin_right_e₂]
    · ext <;> simp [vec4SkewBilin_right_e₂]
    · ext
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₃, vec4SkewBilin_right_e₄]
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₃, vec4SkewBilin_right_e₄]
        linear_combination -hq3
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₃, vec4SkewBilin_right_e₄]
        linear_combination -hq2
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₃, vec4SkewBilin_right_e₄]
        linear_combination hq1
    · ext <;> simp [vec4SkewBilin_right_e₂]
    · ext <;> simp [vec4SkewBilin_right_e₁]
    · ext <;> simp [vec4SkewBilin_right_e₂]
    · ext <;> simp [vec4SkewBilin_right_e₃]
    · ext <;> simp [vec4SkewBilin_right_e₄]

/-- Complete characterization of $Z^2(\mathcal{A}_{02}, \mathcal{A}_{02})$: every Poisson
$2$-cocycle on $\mathcal{A}_{02}$ has the form `a02Cocycle α₁ … α₉` satisfying the three
quadratic Jacobi identities. -/
theorem mem_poissonTwoCocycles_a02_iff (θ : A02 →ₗ[ℂ] A02 →ₗ[ℂ] A02) :
    θ ∈ poissonTwoCocycles ℂ A02 ↔
      ∃ α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ,
        θ = a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ ∧
        α₄ * α₉ - α₆ * α₇ = 0 ∧
        α₅ * α₉ - α₆ * α₈ = 0 ∧
        α₁ * α₆ + α₂ * α₉ - α₃ * α₄ - α₃ * α₈ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have hx₁_zero : ∀ u z : A02, u.x₁ = 0 → (θ u z).x₁ = 0 := fun u z hu ↦ by
      have hleib := hθ.leibniz_eq CommAssoc4Vec.e₁ u z
      have hm1 : (CommAssoc4Vec.e₁ : A02) * u = 0 := by ext <;> simp [hu]
      have hm2 : θ CommAssoc4Vec.e₁ z * u = 0 := by ext <;> simp [hu]
      rw [hm1, map_zero, LinearMap.zero_apply, hm2, zero_add] at hleib
      have hx2 := congrArg CommAssoc4Vec.x₂ hleib
      simpa using hx2.symm
    have he₁_x₁ : ∀ z : A02, (θ CommAssoc4Vec.e₁ z).x₁ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      simp only [map_add, map_smul, CommAssoc4Vec.add_x₁, CommAssoc4Vec.smul_x₁]
      have h11 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₁).x₁ = 0 := by rw [hθ.map_self]; rfl
      have h12 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁ = 0 := by
        rw [hθ.skew]; simp [hx₁_zero CommAssoc4Vec.e₂ CommAssoc4Vec.e₁ rfl]
      have h13 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₁ = 0 := by
        rw [hθ.skew]; simp [hx₁_zero CommAssoc4Vec.e₃ CommAssoc4Vec.e₁ rfl]
      have h14 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₁ = 0 := by
        rw [hθ.skew]; simp [hx₁_zero CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ rfl]
      simp [h11, h12, h13, h14]
    have he₂_zero : ∀ z : A02, θ CommAssoc4Vec.e₂ z = 0 := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₁ : A02) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp
      have hleib := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rw [hsq] at hleib
      rw [hleib]
      ext <;> simp [he₁_x₁ z]
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = 0 := by
      rw [hθ.skew, he₂_zero, neg_zero]
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = 0 := he₂_zero _
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := he₂_zero _
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ =
        ⟨0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₂, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₃,
         (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₄⟩ := by ext <;> simp [he₁_x₁]
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ =
        ⟨0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₂, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₃,
         (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₄⟩ := by ext <;> simp [he₁_x₁]
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ =
        ⟨0, (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₂, (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃,
         (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄⟩ := by
      ext <;> simp [hx₁_zero CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ rfl]
    have hθ_eq : θ = a02Cocycle (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₂
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₂ (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₂
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₃ (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₃
        (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₃ (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₄
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₄ (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄).x₄ := by
      conv_lhs => rw [hθ.eq_vec4SkewBilin]
      rw [hb12, hb23, hb24, hb13, hb14, hb34]; rfl
    have hjac := (isPoissonCocycle_a02Cocycle_iff _ _ _ _ _ _ _ _ _).mp (hθ_eq ▸ hθ)
    exact ⟨_, _, _, _, _, _, _, _, _, hθ_eq, hjac.1, hjac.2.1, hjac.2.2⟩
  · rintro ⟨α₁, α₂, α₃, α₄, α₅, α₆, α₇, α₈, α₉, rfl, hq1, hq2, hq3⟩
    exact (isPoissonCocycle_a02Cocycle_iff _ _ _ _ _ _ _ _ _).mpr ⟨hq1, hq2, hq3⟩

/-! ### 2. Explicit Constructor and Full Characterization of $\mathrm{Aut}(\mathcal{A}_{02})$ -/

private def autA02ToFun (a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ) (x : A02) : A02 :=
  ⟨a₁₁ * x.x₁,
   a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂ + a₂₃ * x.x₃ + a₂₄ * x.x₄,
   a₃₁ * x.x₁ + a₃₃ * x.x₃ + a₃₄ * x.x₄,
   a₄₁ * x.x₁ + a₄₃ * x.x₃ + a₄₄ * x.x₄⟩

private noncomputable def autA02InvFun (a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ)
    (y : A02) : A02 :=
  let d := a₃₃ * a₄₄ - a₃₄ * a₄₃
  let x₁ := a₁₁⁻¹ * y.x₁
  let y₃ := y.x₃ - a₃₁ * x₁
  let y₄ := y.x₄ - a₄₁ * x₁
  let x₃ := d⁻¹ * (a₄₄ * y₃ - a₃₄ * y₄)
  let x₄ := d⁻¹ * (-a₄₃ * y₃ + a₃₃ * y₄)
  let x₂ := (a₁₁ ^ 2)⁻¹ * (y.x₂ - a₂₁ * x₁ - a₂₃ * x₃ - a₂₄ * x₄)
  ⟨x₁, x₂, x₃, x₄⟩

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{02}$ given by the matrix
entries $(a_{11}, a_{21}, a_{31}, a_{41}, a_{23}, a_{24}, a_{33}, a_{34}, a_{43}, a_{44})$ with
$a_{11} \neq 0$ and $a_{33} a_{44} - a_{34} a_{43} \neq 0$. -/
noncomputable def autA02 (a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) : A02 ≃ₙₐ[ℂ] A02 :=
  mkNonUnitalAlgEquivOfLinear
    (autA02ToFun a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄)
    (autA02InvFun a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄)
    (fun x ↦ by
      dsimp only [autA02ToFun, autA02InvFun]
      have hx₁ : a₁₁⁻¹ * (a₁₁ * x.x₁) = x.x₁ := inv_mul_cancel_left₀ ha₁₁ x.x₁
      have hy₃ : a₃₁ * x.x₁ + a₃₃ * x.x₃ + a₃₄ * x.x₄ - a₃₁ * (a₁₁⁻¹ * (a₁₁ * x.x₁)) =
          a₃₃ * x.x₃ + a₃₄ * x.x₄ := by rw [hx₁]; ring
      have hy₄ : a₄₁ * x.x₁ + a₄₃ * x.x₃ + a₄₄ * x.x₄ - a₄₁ * (a₁₁⁻¹ * (a₁₁ * x.x₁)) =
          a₄₃ * x.x₃ + a₄₄ * x.x₄ := by rw [hx₁]; ring
      have hx₃ : (a₃₃ * a₄₄ - a₃₄ * a₄₃)⁻¹ *
          (a₄₄ * (a₃₃ * x.x₃ + a₃₄ * x.x₄) - a₃₄ * (a₄₃ * x.x₃ + a₄₄ * x.x₄)) = x.x₃ := by
        have h : a₄₄ * (a₃₃ * x.x₃ + a₃₄ * x.x₄) - a₃₄ * (a₄₃ * x.x₃ + a₄₄ * x.x₄) =
            (a₃₃ * a₄₄ - a₃₄ * a₄₃) * x.x₃ := by ring
        rw [h, inv_mul_cancel_left₀ hdet]
      have hx₄ : (a₃₃ * a₄₄ - a₃₄ * a₄₃)⁻¹ *
          (-a₄₃ * (a₃₃ * x.x₃ + a₃₄ * x.x₄) + a₃₃ * (a₄₃ * x.x₃ + a₄₄ * x.x₄)) = x.x₄ := by
        have h : -a₄₃ * (a₃₃ * x.x₃ + a₃₄ * x.x₄) + a₃₃ * (a₄₃ * x.x₃ + a₄₄ * x.x₄) =
            (a₃₃ * a₄₄ - a₃₄ * a₄₃) * x.x₄ := by ring
        rw [h, inv_mul_cancel_left₀ hdet]
      ext
      · exact hx₁
      · rw [hy₃, hy₄, hx₁, hx₃, hx₄]
        have h2 : a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂ + a₂₃ * x.x₃ + a₂₄ * x.x₄ -
            a₂₁ * x.x₁ - a₂₃ * x.x₃ - a₂₄ * x.x₄ = a₁₁ ^ 2 * x.x₂ := by ring
        rw [h2, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₁₁)]
      · rw [hy₃, hy₄]; exact hx₃
      · rw [hy₃, hy₄]; exact hx₄)
    (fun y ↦ by
      dsimp only [autA02ToFun, autA02InvFun]
      set d := a₃₃ * a₄₄ - a₃₄ * a₄₃
      set x₁ := a₁₁⁻¹ * y.x₁
      set y₃ := y.x₃ - a₃₁ * x₁
      set y₄ := y.x₄ - a₄₁ * x₁
      set x₃ := d⁻¹ * (a₄₄ * y₃ - a₃₄ * y₄)
      set x₄ := d⁻¹ * (-a₄₃ * y₃ + a₃₃ * y₄)
      have hx₁ : a₁₁ * x₁ = y.x₁ := mul_inv_cancel_left₀ ha₁₁ y.x₁
      have hx₂ : a₁₁ ^ 2 * ((a₁₁ ^ 2)⁻¹ * (y.x₂ - a₂₁ * x₁ - a₂₃ * x₃ - a₂₄ * x₄)) =
          y.x₂ - a₂₁ * x₁ - a₂₃ * x₃ - a₂₄ * x₄ :=
        mul_inv_cancel_left₀ (pow_ne_zero 2 ha₁₁) _
      have h34_3 : a₃₃ * x₃ + a₃₄ * x₄ = y₃ := by
        have h : a₃₃ * (d⁻¹ * (a₄₄ * y₃ - a₃₄ * y₄)) + a₃₄ * (d⁻¹ * (-a₄₃ * y₃ + a₃₃ * y₄)) =
            d⁻¹ * (d * y₃) := by dsimp only [d]; ring
        rw [h, inv_mul_cancel_left₀ hdet]
      have h34_4 : a₄₃ * x₃ + a₄₄ * x₄ = y₄ := by
        have h : a₄₃ * (d⁻¹ * (a₄₄ * y₃ - a₃₄ * y₄)) + a₄₄ * (d⁻¹ * (-a₄₃ * y₃ + a₃₃ * y₄)) =
            d⁻¹ * (d * y₄) := by dsimp only [d]; ring
        rw [h, inv_mul_cancel_left₀ hdet]
      ext <;> dsimp only
      · exact hx₁
      · rw [hx₂]; ring
      · dsimp only [y₃] at h34_3; linear_combination h34_3
      · dsimp only [y₄] at h34_4; linear_combination h34_4)
    (fun x y ↦ by ext <;> simp [autA02ToFun] <;> ring)
    (fun c x ↦ by ext <;> simp [autA02ToFun] <;> ring)
    (fun x y ↦ by ext <;> simp [autA02ToFun]; ring)

@[simp] theorem autA02_apply (a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) (x : A02) :
    autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet x =
      ⟨a₁₁ * x.x₁,
       a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂ + a₂₃ * x.x₃ + a₂₄ * x.x₄,
       a₃₁ * x.x₁ + a₃₃ * x.x₃ + a₃₄ * x.x₄,
       a₄₁ * x.x₁ + a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := by
  simp [autA02, autA02ToFun]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{02})$: every automorphism
$\varphi \in \mathrm{Aut}(\mathcal{A}_{02})$ is given by `autA02` for unique entries with
$a_{11} \neq 0$ and $a_{33} a_{44} - a_{34} a_{43} \neq 0$. -/
theorem exists_autA02_eq (φ : A02 ≃ₙₐ[ℂ] A02) :
    ∃ (a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ)
      (ha₁₁ : a₁₁ ≠ 0) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0),
      φ = autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet := by
  let a₁₁ := (φ CommAssoc4Vec.e₁).x₁; let a₂₁ := (φ CommAssoc4Vec.e₁).x₂
  let a₃₁ := (φ CommAssoc4Vec.e₁).x₃; let a₄₁ := (φ CommAssoc4Vec.e₁).x₄
  let a₂₃ := (φ CommAssoc4Vec.e₃).x₂; let a₃₃ := (φ CommAssoc4Vec.e₃).x₃
  let a₄₃ := (φ CommAssoc4Vec.e₃).x₄; let a₂₄ := (φ CommAssoc4Vec.e₄).x₂
  let a₃₄ := (φ CommAssoc4Vec.e₄).x₃; let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he₁ : φ CommAssoc4Vec.e₁ = ⟨a₁₁, a₂₁, a₃₁, a₄₁⟩ := by ext <;> rfl
  have he₂ : φ CommAssoc4Vec.e₂ = ⟨0, a₁₁ ^ 2, 0, 0⟩ := by
    have hsq : (CommAssoc4Vec.e₁ : A02) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp
    rw [← hsq, map_mul]; ext <;> simp [a₁₁, sq]
  have he₃ : φ CommAssoc4Vec.e₃ = ⟨0, a₂₃, a₃₃, a₄₃⟩ := by
    have h0 : (CommAssoc4Vec.e₃ : A02) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₂ (map_mul φ CommAssoc4Vec.e₃ CommAssoc4Vec.e₃)
    rw [h0, map_zero] at hm
    have hx1 : (φ CommAssoc4Vec.e₃).x₁ = 0 := sq_eq_zero (by simpa [sq] using hm.symm)
    ext <;> simp [hx1, a₂₃, a₃₃, a₄₃]
  have he₄ : φ CommAssoc4Vec.e₄ = ⟨0, a₂₄, a₃₄, a₄₄⟩ := by
    have h0 : (CommAssoc4Vec.e₄ : A02) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₂ (map_mul φ CommAssoc4Vec.e₄ CommAssoc4Vec.e₄)
    rw [h0, map_zero] at hm
    have hx1 : (φ CommAssoc4Vec.e₄).x₁ = 0 := sq_eq_zero (by simpa [sq] using hm.symm)
    ext <;> simp [hx1, a₂₄, a₃₄, a₄₄]
  have hφ_apply : ∀ x : A02, φ x =
      ⟨a₁₁ * x.x₁, a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂ + a₂₃ * x.x₃ + a₂₄ * x.x₄,
       a₃₁ * x.x₁ + a₃₃ * x.x₃ + a₃₄ * x.x₄, a₄₁ * x.x₁ + a₄₃ * x.x₃ + a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he₁, he₂, he₃, he₄]
    ext <;> simp <;> ring
  have ha₁₁ : a₁₁ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg CommAssoc4Vec.x₁ (φ.apply_symm_apply CommAssoc4Vec.e₁)
    rw [hφ_apply, h0, zero_mul] at h1; exact zero_ne_one h1
  have hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0 := fun hd ↦ by
    have kill : ∀ c₃ c₄ : ℂ, a₃₃ * c₃ + a₃₄ * c₄ = 0 → a₄₃ * c₃ + a₄₄ * c₄ = 0 →
        c₃ = 0 ∧ c₄ = 0 := fun c₃ c₄ h3 h4 ↦ by
      let c₂ := -(a₁₁ ^ 2)⁻¹ * (a₂₃ * c₃ + a₂₄ * c₄)
      have hv0 : φ ⟨0, c₂, c₃, c₄⟩ = 0 := by
        rw [hφ_apply]
        ext
        · simp
        · dsimp only [c₂]
          have h2 : a₁₁ ^ 2 * (-(a₁₁ ^ 2)⁻¹ * (a₂₃ * c₃ + a₂₄ * c₄)) =
              -(a₂₃ * c₃ + a₂₄ * c₄) := by
            rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 ha₁₁), neg_one_mul]
          simp only [CommAssoc4Vec.zero_x₂, mul_zero, zero_add]
          rw [h2]; ring
        · simpa using h3
        · simpa using h4
      have hv := (nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp hv0
      exact ⟨congrArg CommAssoc4Vec.x₃ hv, congrArg CommAssoc4Vec.x₄ hv⟩
    by_cases ha₃₄ : a₃₄ = 0
    · by_cases ha₄₄ : a₄₄ = 0
      · exact one_ne_zero (kill 0 1 (by simp [ha₃₄]) (by simp [ha₄₄])).2
      · have ha₃₃ : a₃₃ = 0 :=
          (mul_eq_zero.mp (by linear_combination hd + a₄₃ * ha₃₄)).resolve_right ha₄₄
        exact ha₄₄ (kill a₄₄ (-a₄₃) (by simp [ha₃₃, ha₃₄]) (by ring)).1
    · exact ha₃₄ (kill a₃₄ (-a₃₃) (by ring) (by linear_combination -hd)).1
  refine ⟨a₁₁, a₂₁, a₃₁, a₄₁, a₂₃, a₂₄, a₃₃, a₃₄, a₄₃, a₄₄, ha₁₁, hdet, ?_⟩
  ext x <;> rw [hφ_apply x, autA02_apply]

/-! ### 3. Action Formula, $2 \times 2$ Jordan Reduction, and Orbit Classification -/

private theorem actCocycle_a02Cocycle_eq_iff
    (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ : ℂ)
    (a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0) :
    actCocycle (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉)
      (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet) =
      a02Cocycle β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ ↔
      a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet CommAssoc4Vec.e₁)
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet CommAssoc4Vec.e₃) =
        autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet ⟨0, β₁, β₄, β₇⟩ ∧
      a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet CommAssoc4Vec.e₁)
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet CommAssoc4Vec.e₄) =
        autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet ⟨0, β₂, β₅, β₈⟩ ∧
      a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet CommAssoc4Vec.e₃)
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet CommAssoc4Vec.e₄) =
        autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet ⟨0, β₃, β₆, β₉⟩ := by
  set θ := a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉
  set ϑ := a02Cocycle β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉
  set φ := autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet
  have hb13 : ϑ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = ⟨0, β₁, β₄, β₇⟩ := by ext <;> simp [ϑ]
  have hb14 : ϑ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = ⟨0, β₂, β₅, β₈⟩ := by ext <;> simp [ϑ]
  have hb34 : ϑ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = ⟨0, β₃, β₆, β₉⟩ := by ext <;> simp [ϑ]
  constructor
  · intro h
    have h13 := congrArg φ (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁ |>
      fun f ↦ congrFun (congrArg DFunLike.coe f) CommAssoc4Vec.e₃)
    have h14 := congrArg φ (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁ |>
      fun f ↦ congrFun (congrArg DFunLike.coe f) CommAssoc4Vec.e₄)
    have h34 := congrArg φ (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₃ |>
      fun f ↦ congrFun (congrArg DFunLike.coe f) CommAssoc4Vec.e₄)
    simp only [actCocycle_apply, φ.apply_symm_apply, hb13, hb14, hb34] at h13 h14 h34
    exact ⟨h13, h14, h34⟩
  · rintro ⟨h13, h14, h34⟩
    have hself : ∀ x, actCocycle θ φ x x = 0 := fun x ↦ by
      rw [actCocycle_apply, a02Cocycle_self, map_zero]
    rw [eq_vec4SkewBilin_of_map_self (actCocycle θ φ) hself]
    have he2 : ∀ u : A02, θ u (φ CommAssoc4Vec.e₂) = 0 := fun u ↦ by ext <;> simp [θ, φ]
    have he2' : ∀ v : A02, θ (φ CommAssoc4Vec.e₂) v = 0 := fun v ↦ by ext <;> simp [θ, φ]
    have a12 : actCocycle θ φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = 0 := by
      rw [actCocycle_apply, he2, map_zero]
    have a23 : actCocycle θ φ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = 0 := by
      rw [actCocycle_apply, he2', map_zero]
    have a24 : actCocycle θ φ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := by
      rw [actCocycle_apply, he2', map_zero]
    have a13 : actCocycle θ φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = ⟨0, β₁, β₄, β₇⟩ := by
      rw [actCocycle_apply, h13, φ.symm_apply_apply]
    have a14 : actCocycle θ φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = ⟨0, β₂, β₅, β₈⟩ := by
      rw [actCocycle_apply, h14, φ.symm_apply_apply]
    have a34 : actCocycle θ φ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = ⟨0, β₃, β₆, β₉⟩ := by
      rw [actCocycle_apply, h34, φ.symm_apply_apply]
    rw [a12, a13, a14, a23, a24, a34]; rfl

private theorem actCocycle_a02Cocycle_exists
    (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ) (φ : A02 ≃ₙₐ[ℂ] A02) :
    ∃ β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ : ℂ,
      actCocycle (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉) φ =
        a02Cocycle β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ := by
  obtain ⟨a₁₁, a₂₁, a₃₁, a₄₁, a₂₃, a₂₄, a₃₃, a₃₄, a₄₃, a₄₄, ha₁₁, hdet, rfl⟩ :=
    exists_autA02_eq φ
  let θ := a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉
  let ψ := autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet
  let v₁₃ := ψ.symm (θ (ψ CommAssoc4Vec.e₁) (ψ CommAssoc4Vec.e₃))
  let v₁₄ := ψ.symm (θ (ψ CommAssoc4Vec.e₁) (ψ CommAssoc4Vec.e₄))
  let v₃₄ := ψ.symm (θ (ψ CommAssoc4Vec.e₃) (ψ CommAssoc4Vec.e₄))
  have hx₁ : ∀ u w : A02, (ψ.symm (θ u w)).x₁ = 0 := fun u w ↦ by
    have h1 := congrArg CommAssoc4Vec.x₁ (ψ.apply_symm_apply (θ u w))
    simp only [ψ, θ, autA02_apply, a02Cocycle_x₁] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha₁₁
  refine ⟨v₁₃.x₂, v₁₄.x₂, v₃₄.x₂, v₁₃.x₃, v₁₄.x₃, v₃₄.x₃, v₁₃.x₄, v₁₄.x₄, v₃₄.x₄, ?_⟩
  rw [actCocycle_a02Cocycle_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hv : (⟨0, v₁₃.x₂, v₁₃.x₃, v₁₃.x₄⟩ : A02) = v₁₃ := by ext <;> simp [v₁₃, hx₁]
    rw [hv]; exact (ψ.apply_symm_apply _).symm
  · have hv : (⟨0, v₁₄.x₂, v₁₄.x₃, v₁₄.x₄⟩ : A02) = v₁₄ := by ext <;> simp [v₁₄, hx₁]
    rw [hv]; exact (ψ.apply_symm_apply _).symm
  · have hv : (⟨0, v₃₄.x₂, v₃₄.x₃, v₃₄.x₄⟩ : A02) = v₃₄ := by ext <;> simp [v₃₄, hx₁]
    rw [hv]; exact (ψ.apply_symm_apply _).symm

/-- Step 1 (applying `exists_gl2_row_mul_eq_one_zero`): normalize $(\alpha_6, \alpha_9)$ to
$(0, 0)$ or $(1, 0)$. -/
private theorem a02_normalize_six_nine (θ : poissonTwoCocycles ℂ A02) :
    ∃ (φ : A02 ≃ₙₐ[ℂ] A02) (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ : ℂ),
      (α₆ = 0 ∨ α₆ = 1) ∧
      actCocycle θ.1 φ = a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ 0 := by
  obtain ⟨α₁, α₂, α₃, α₄, α₅, α₆, α₇, α₈, α₉, hθ, _, _, _⟩ :=
    (mem_poissonTwoCocycles_a02_iff θ.1).mp θ.2
  by_cases h69 : α₆ = 0 ∧ α₉ = 0
  · rcases h69 with ⟨rfl, rfl⟩
    exact ⟨NonUnitalAlgEquiv.refl ℂ A02, α₁, α₂, α₃, α₄, α₅, 0, α₇, α₈, Or.inl rfl,
      by rw [actCocycle_refl, hθ]⟩
  · let X : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![α₆, -α₉]]
    have hX : X ≠ 0 := fun h0 ↦ h69 ⟨by simpa [X] using congrFun (congrFun h0 0) 0,
      neg_eq_zero.mp (by simpa [X] using congrFun (congrFun h0 0) 1)⟩
    obtain ⟨A, hA⟩ := exists_gl2_row_mul_eq_one_zero X hX
    let a₄₄ := A.1 0 0
    let a₄₃ := A.1 0 1
    let a₃₄ := A.1 1 0
    let a₃₃ := A.1 1 1
    have hdetA : A.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit).ne_zero
    have hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0 := by
      intro hd
      apply hdetA
      rw [Matrix.det_fin_two]
      dsimp only [a₄₄, a₄₃, a₃₄, a₃₃] at hd
      linear_combination hd
    let φ := autA02 1 0 0 0 0 0 a₃₃ a₃₄ a₄₃ a₄₄ one_ne_zero hdet
    obtain ⟨β₁, β₂, β₃, β₄, β₅, β₆, β₇, β₈, β₉, hact⟩ :=
      actCocycle_a02Cocycle_exists α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ φ
    have h34 := ((actCocycle_a02Cocycle_eq_iff α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉
      β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ 1 0 0 0 0 0 a₃₃ a₃₄ a₄₃ a₄₄ one_ne_zero hdet).mp hact).2.2
    have h34_3 := congrArg CommAssoc4Vec.x₃ h34
    have h34_4 := congrArg CommAssoc4Vec.x₄ h34
    simp only [autA02_apply, a02Cocycle_x₃, a02Cocycle_x₄,
      CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₃, CommAssoc4Vec.e₃_x₄,
      CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₃, CommAssoc4Vec.e₄_x₄] at h34_3 h34_4
    have hc0 : α₆ * a₄₄ - α₉ * a₃₄ = 1 := by
      have h0 := congrFun (congrFun hA 0) 0
      simpa [X, Matrix.mul_apply, Fin.sum_univ_two, a₄₄, a₃₄, sub_eq_add_neg] using h0
    have hc1 : α₆ * a₄₃ - α₉ * a₃₃ = 0 := by
      have h1 := congrFun (congrFun hA 0) 1
      simpa [X, Matrix.mul_apply, Fin.sum_univ_two, a₄₃, a₃₃, sub_eq_add_neg] using h1
    have hβ9 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * β₉ = 0 := by
      linear_combination a₄₃ * h34_3 - a₃₃ * h34_4 - (a₃₃ * a₄₄ - a₃₄ * a₄₃) * hc1
    have hβ9' : β₉ = 0 := (mul_eq_zero.mp hβ9).resolve_left hdet
    have hβ6 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * (β₆ - 1) = 0 := by
      linear_combination -a₄₄ * h34_3 + a₃₄ * h34_4 + (a₃₃ * a₄₄ - a₃₄ * a₄₃) * hc0
    have hβ6' : β₆ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hβ6).resolve_left hdet)
    subst hβ9' hβ6'
    exact ⟨φ, β₁, β₂, β₃, β₄, β₅, 1, β₇, β₈, Or.inr rfl, hθ ▸ hact⟩

private lemma exists_complex_sq_eq (c : ℂ) : ∃ z : ℂ, z * z = c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < 2)
  exact ⟨z, by simpa [sq] using hz⟩

private inductive Jordan2Case : Type
  | zero | diag (α : ℂ) | jordanOne | jordanZero

private def Jordan2Case.b₄ : Jordan2Case → ℂ
  | .zero | .jordanZero => 0
  | .diag _ | .jordanOne => 1

private def Jordan2Case.b₅ : Jordan2Case → ℂ
  | .zero | .diag _ => 0
  | .jordanOne | .jordanZero => 1

private def Jordan2Case.b₇ : Jordan2Case → ℂ := fun _ ↦ 0

private def Jordan2Case.b₈ : Jordan2Case → ℂ
  | .zero | .jordanZero => 0
  | .diag α => α
  | .jordanOne => 1

/-- $2 \times 2$ Jordan canonical form up to nonzero scaling $a_{11} \in \mathbb{C}^\times$. -/
private theorem exists_jordan2_up_to_scale (α₄ α₅ α₇ α₈ : ℂ) :
    ∃ (j : Jordan2Case) (a₁₁ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ),
      a₁₁ ≠ 0 ∧ a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0 ∧
      a₁₁ * (α₄ * a₃₃ + α₅ * a₄₃) = a₃₃ * j.b₄ + a₃₄ * j.b₇ ∧
      a₁₁ * (α₇ * a₃₃ + α₈ * a₄₃) = a₄₃ * j.b₄ + a₄₄ * j.b₇ ∧
      a₁₁ * (α₄ * a₃₄ + α₅ * a₄₄) = a₃₃ * j.b₅ + a₃₄ * j.b₈ ∧
      a₁₁ * (α₇ * a₃₄ + α₈ * a₄₄) = a₄₃ * j.b₅ + a₄₄ * j.b₈ := by
  let t := α₄ + α₈
  let δ := α₄ * α₈ - α₅ * α₇
  obtain ⟨r, hr⟩ := exists_complex_sq_eq (t ^ 2 - 4 * δ)
  by_cases hr0 : r = 0
  · let lam := t / 2
    let u := α₄ - lam
    have hsum : α₄ + α₈ = 2 * lam := by dsimp only [lam, t]; ring
    have hu_sq : u ^ 2 + α₅ * α₇ = 0 := by
      have hr' : t ^ 2 - 4 * δ = 0 := by rw [← hr, hr0, mul_zero]
      dsimp only [u, lam, t, δ] at hr' ⊢; linear_combination hr' / 4
    by_cases hN : u = 0 ∧ α₅ = 0 ∧ α₇ = 0
    · rcases hN with ⟨hu0, h5, h7⟩
      have hα4 : α₄ = lam := sub_eq_zero.mp hu0
      have hα8 : α₈ = lam := by linear_combination hsum - hα4
      by_cases hlam : lam = 0
      · refine ⟨.zero, 1, 1, 0, 0, 1, one_ne_zero, by norm_num, ?_⟩
        simp [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈,
          hα4, hα8, h5, h7, hlam]
      · refine ⟨.diag 1, lam⁻¹, 1, 0, 0, 1, inv_ne_zero hlam, by norm_num, ?_⟩
        simp [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈,
          hα4, hα8, h5, h7, inv_mul_cancel₀ hlam]
    · by_cases hlam : lam = 0
      · have hsum0 : α₄ + α₈ = 0 := by rw [hsum, hlam, mul_zero]
        have hα8 : α₈ = -α₄ := eq_neg_of_add_eq_zero_right hsum0
        have hu' : u = α₄ := by dsimp only [u]; rw [hlam, sub_zero]
        have hsq : α₄ ^ 2 + α₅ * α₇ = 0 := by rwa [hu'] at hu_sq
        by_cases h5 : α₅ = 0
        · have hα4 : α₄ = 0 := sq_eq_zero (by rw [h5, zero_mul, add_zero] at hsq; exact hsq)
          have h7 : α₇ ≠ 0 := fun h70 ↦ hN ⟨by rw [hu', hα4], h5, h70⟩
          refine ⟨.jordanZero, 1, 0, 1, α₇, 0, one_ne_zero, by simp [h7], ?_⟩
          simp [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈, hα4, hα8, h5]
        · refine ⟨.jordanZero, 1, α₅, 0, -α₄, 1, one_ne_zero, by simpa using h5, ?_⟩
          dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈]
          refine ⟨by ring, ?_, by ring, by rw [hα8]; ring⟩
          rw [hα8]; linear_combination hsq
      · by_cases h5 : α₅ = 0
        · have hu0 : u = 0 := sq_eq_zero (by rw [h5, zero_mul, add_zero] at hu_sq; exact hu_sq)
          have hα4 : α₄ = lam := sub_eq_zero.mp hu0
          have hα8 : α₈ = lam := by linear_combination hsum - hα4
          have h7 : α₇ ≠ 0 := fun h70 ↦ hN ⟨hu0, h5, h70⟩
          refine ⟨.jordanOne, lam⁻¹, 0, lam, α₇, 0, inv_ne_zero hlam, by simp [hlam, h7], ?_⟩
          dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈]
          rw [hα4, hα8, h5]
          refine ⟨by simp, by simp [inv_mul_cancel_left₀ hlam],
            by simp [inv_mul_cancel_left₀ hlam], ?_⟩
          have h : α₇ * lam + lam * 0 = lam * α₇ := by ring
          rw [h, inv_mul_cancel_left₀ hlam]; ring
        · refine ⟨.jordanOne, lam⁻¹, α₅, 0, -u, lam, inv_ne_zero hlam, ?_, ?_⟩
          · simpa using mul_ne_zero h5 hlam
          · have hα4 : α₄ = lam + u := by dsimp only [u]; ring
            have hα8 : α₈ = lam - u := by linear_combination hsum - hα4
            dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈]
            refine ⟨?_, ?_, ?_, ?_⟩
            · have h1 : α₄ * α₅ + α₅ * -u = lam * α₅ := by rw [hα4]; ring
              rw [h1, inv_mul_cancel_left₀ hlam]; ring
            · have h2 : α₇ * α₅ + α₈ * -u = lam * (-u) := by
                rw [hα8]; linear_combination hu_sq
              rw [h2, inv_mul_cancel_left₀ hlam]; ring
            · have h3 : α₄ * 0 + α₅ * lam = lam * α₅ := by ring
              rw [h3, inv_mul_cancel_left₀ hlam]; ring
            · have h4 : α₇ * 0 + α₈ * lam = lam * (lam - u) := by rw [hα8]; ring
              rw [h4, inv_mul_cancel_left₀ hlam]; ring
  · let l1 := (t + r) / 2
    let l2 := (t - r) / 2
    have hdiff : l1 - l2 = r := by dsimp only [l1, l2]; ring
    have hex_eigs : ∃ μ₁ μ₂ : ℂ, μ₁ ≠ 0 ∧ μ₁ ≠ μ₂ ∧
        μ₁ + μ₂ = α₄ + α₈ ∧ μ₁ * μ₂ = α₄ * α₈ - α₅ * α₇ := by
      have hs : l1 + l2 = α₄ + α₈ := by dsimp only [l1, l2, t]; ring
      have hp : l1 * l2 = α₄ * α₈ - α₅ * α₇ := by
        dsimp only [l1, l2, t, δ] at hr ⊢
        linear_combination -hr / 4
      have hne : l1 ≠ l2 := fun heq ↦ hr0 (by rw [← hdiff, heq, sub_self])
      by_cases hl1 : l1 = 0
      · have hl2 : l2 ≠ 0 := fun hl20 ↦ hne (hl1.trans hl20.symm)
        exact ⟨l2, l1, hl2, hne.symm, by rw [add_comm, hs], by rw [mul_comm, hp]⟩
      · exact ⟨l1, l2, hl1, hne, hs, hp⟩
    obtain ⟨μ₁, μ₂, hμ₁, hμ₁₂, hsum, hprod⟩ := hex_eigs
    by_cases h5 : α₅ = 0
    · subst h5
      by_cases h7 : α₇ = 0
      · subst h7
        have hroots : (μ₁ - α₄) * (μ₁ - α₈) = 0 := by
          linear_combination -hprod + μ₁ * hsum
        rcases mul_eq_zero.mp hroots with h14 | h18
        · have hμ1_eq : μ₁ = α₄ := sub_eq_zero.mp h14
          have hμ2_eq : μ₂ = α₈ := by linear_combination hsum - hμ1_eq
          subst hμ1_eq hμ2_eq
          refine ⟨.diag (μ₁⁻¹ * μ₂), μ₁⁻¹, 1, 0, 0, 1, inv_ne_zero hμ₁, by norm_num, ?_⟩
          simp [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈,
            inv_mul_cancel₀ hμ₁]
        · have hμ1_eq : μ₁ = α₈ := sub_eq_zero.mp h18
          have hμ2_eq : μ₂ = α₄ := by linear_combination hsum - hμ1_eq
          subst hμ1_eq hμ2_eq
          refine ⟨.diag (μ₁⁻¹ * μ₂), μ₁⁻¹, 0, 1, 1, 0, inv_ne_zero hμ₁, by norm_num, ?_⟩
          simp [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈,
            inv_mul_cancel₀ hμ₁]
      · refine ⟨.diag (μ₁⁻¹ * μ₂), μ₁⁻¹, μ₁ - α₈, μ₂ - α₈, α₇, α₇, inv_ne_zero hμ₁, ?_, ?_⟩
        · have hd : (μ₁ - α₈) * α₇ - (μ₂ - α₈) * α₇ = (μ₁ - μ₂) * α₇ := by ring
          rw [hd]; exact mul_ne_zero (sub_ne_zero.mpr hμ₁₂) h7
        · have hc1 : α₄ * (μ₁ - α₈) + 0 * α₇ = μ₁ * (μ₁ - α₈) := by
            linear_combination hprod - μ₁ * hsum
          have hc2 : α₄ * (μ₂ - α₈) + 0 * α₇ = μ₂ * (μ₂ - α₈) := by
            linear_combination hprod - μ₂ * hsum
          dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hc1, inv_mul_cancel_left₀ hμ₁]; ring
          · have h : α₇ * (μ₁ - α₈) + α₈ * α₇ = μ₁ * α₇ := by ring
            rw [h, inv_mul_cancel_left₀ hμ₁]; ring
          · rw [hc2]; ring
          · have h : α₇ * (μ₂ - α₈) + α₈ * α₇ = μ₂ * α₇ := by ring
            rw [h]; ring
    · refine ⟨.diag (μ₁⁻¹ * μ₂), μ₁⁻¹, α₅, α₅, μ₁ - α₄, μ₂ - α₄, inv_ne_zero hμ₁, ?_, ?_⟩
      · have hd : α₅ * (μ₂ - α₄) - α₅ * (μ₁ - α₄) = α₅ * (μ₂ - μ₁) := by ring
        rw [hd]; exact mul_ne_zero h5 (sub_ne_zero.mpr hμ₁₂.symm)
      · dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h : α₄ * α₅ + α₅ * (μ₁ - α₄) = μ₁ * α₅ := by ring
          rw [h, inv_mul_cancel_left₀ hμ₁]; ring
        · have h : α₇ * α₅ + α₈ * (μ₁ - α₄) = μ₁ * (μ₁ - α₄) := by
            linear_combination hprod - μ₁ * hsum
          rw [h, inv_mul_cancel_left₀ hμ₁]; ring
        · have h : α₄ * α₅ + α₅ * (μ₂ - α₄) = μ₂ * α₅ := by ring
          rw [h]; ring
        · have h : α₇ * α₅ + α₈ * (μ₂ - α₄) = μ₂ * (μ₂ - α₄) := by
            linear_combination hprod - μ₂ * hsum
          rw [h]; ring

private inductive A02Model : Type
  | p1 | p2 | p3 | p4 (α : ℂ) | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12

private def A02Model.toPoissonModel4 : A02Model → PoissonModel4
  | .p1 => .p4_1 | .p2 => .p4_2 | .p3 => .p4_3 | .p4 α => .p4_4 α
  | .p5 => .p4_5 | .p6 => .p4_6 | .p7 => .p4_7 | .p8 => .p4_8
  | .p9 => .p4_9 | .p10 => .p4_10 | .p11 => .p4_11 | .p12 => .p4_12

private def A02Model.cocycle : A02Model → poissonTwoCocycles ℂ A02
  | .p1 => cocycleP4_1 | .p2 => cocycleP4_2 | .p3 => cocycleP4_3 | .p4 α => cocycleP4_4 α
  | .p5 => cocycleP4_5 | .p6 => cocycleP4_6 | .p7 => cocycleP4_7 | .p8 => cocycleP4_8
  | .p9 => cocycleP4_9 | .p10 => cocycleP4_10 | .p11 => cocycleP4_11 | .p12 => cocycleP4_12

private theorem A02Model.baseIndex_eq_one (k : A02Model) :
    k.toPoissonModel4.baseIndex = 1 := by
  cases k <;> rfl

private def A02Model.equivToAlg (k : A02Model) :
    WithPoissonBracket k.cocycle ≃ₚₐ[ℂ] k.toPoissonModel4.toAlg := by
  cases k <;> exact PoissonAlgEquiv.refl ℂ _

private theorem A02Model.toPoissonModel4_inj {k₁ k₂ : A02Model}
    (h : k₁.toPoissonModel4 = k₂.toPoissonModel4) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> cases h <;> rfl

private theorem exists_a02Model_of_baseIndex_eq_one {m : PoissonModel4} (hm : m.baseIndex = 1) :
    ∃ k : A02Model, m = k.toPoissonModel4 := by
  cases m with
  | p4_1 => exact ⟨.p1, rfl⟩
  | p4_2 => exact ⟨.p2, rfl⟩
  | p4_3 => exact ⟨.p3, rfl⟩
  | p4_4 α => exact ⟨.p4 α, rfl⟩
  | p4_5 => exact ⟨.p5, rfl⟩
  | p4_6 => exact ⟨.p6, rfl⟩
  | p4_7 => exact ⟨.p7, rfl⟩
  | p4_8 => exact ⟨.p8, rfl⟩
  | p4_9 => exact ⟨.p9, rfl⟩
  | p4_10 => exact ⟨.p10, rfl⟩
  | p4_11 => exact ⟨.p11, rfl⟩
  | p4_12 => exact ⟨.p12, rfl⟩
  | _ => cases hm

private structure A02Params where
  (α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ : ℂ)

private def A02Model.params : A02Model → A02Params
  | .p1 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .p2 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .p3 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | .p4 α => ⟨0, 0, 0, 1, 0, 0, 0, α, 0⟩
  | .p5 => ⟨0, 1, 0, 1, 0, 0, 0, 0, 0⟩
  | .p6 => ⟨0, 0, 1, 1, 0, 0, 0, -1, 0⟩
  | .p7 => ⟨0, 0, 0, 1, 1, 0, 0, 1, 0⟩
  | .p8 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | .p9 => ⟨1, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | .p10 => ⟨0, 0, 1, 0, 1, 0, 0, 0, 0⟩
  | .p11 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | .p12 => ⟨0, 1, 0, 0, 0, 1, 0, 0, 0⟩

private theorem A02Model.cocycle_eq_a02Cocycle (k : A02Model) :
    k.cocycle.1 = a02Cocycle k.params.α₁ k.params.α₂ k.params.α₃ k.params.α₄ k.params.α₅
      k.params.α₆ k.params.α₇ k.params.α₈ k.params.α₉ := by
  cases k <;> dsimp only [A02Model.params, A02Model.cocycle]
  all_goals
    (try rw [cocycleP4_1_val]); (try rw [cocycleP4_2_val]); (try rw [cocycleP4_3_val])
    (try rw [cocycleP4_4_val]); (try rw [cocycleP4_5_val]); (try rw [cocycleP4_6_val])
    (try rw [cocycleP4_7_val]); (try rw [cocycleP4_8_val]); (try rw [cocycleP4_9_val])
    (try rw [cocycleP4_10_val]); (try rw [cocycleP4_11_val]); (try rw [cocycleP4_12_val])
    ext x y <;> simp [a02Cocycle_apply]

private theorem a02_jordan_reduce_cocycle (α₁ α₂ α₃ α₄ α₅ α₇ α₈ : ℂ) :
    ∃ (φ : A02 ≃ₙₐ[ℂ] A02) (j : Jordan2Case) (γ₁ γ₂ γ₃ : ℂ),
      actCocycle (a02Cocycle α₁ α₂ α₃ α₄ α₅ 0 α₇ α₈ 0) φ =
        a02Cocycle γ₁ γ₂ γ₃ j.b₄ j.b₅ 0 j.b₇ j.b₈ 0 := by
  obtain ⟨j, a₁₁, a₃₃, a₃₄, a₄₃, a₄₄, ha₁₁, hdet, hm1, hm2, hm3, hm4⟩ :=
    exists_jordan2_up_to_scale α₄ α₅ α₇ α₈
  let φ := autA02 a₁₁ 0 0 0 0 0 a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet
  obtain ⟨γ₁, γ₂, γ₃, γ₄, γ₅, γ₆, γ₇, γ₈, γ₉, hact⟩ :=
    actCocycle_a02Cocycle_exists α₁ α₂ α₃ α₄ α₅ 0 α₇ α₈ 0 φ
  obtain ⟨h13, h14, h34⟩ := (actCocycle_a02Cocycle_eq_iff α₁ α₂ α₃ α₄ α₅ 0 α₇ α₈ 0
    γ₁ γ₂ γ₃ γ₄ γ₅ γ₆ γ₇ γ₈ γ₉ a₁₁ 0 0 0 0 0 a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet).mp hact
  refine ⟨φ, j, γ₁, γ₂, γ₃, ?_⟩
  rw [actCocycle_a02Cocycle_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext
    · simp
    · simpa [φ] using congrArg CommAssoc4Vec.x₂ h13
    · simpa [mul_assoc, mul_left_comm, mul_comm, mul_add] using hm1
    · simpa [mul_assoc, mul_left_comm, mul_comm, mul_add] using hm2
  · ext
    · simp
    · simpa [φ] using congrArg CommAssoc4Vec.x₂ h14
    · simpa [mul_assoc, mul_left_comm, mul_comm, mul_add] using hm3
    · simpa [mul_assoc, mul_left_comm, mul_comm, mul_add] using hm4
  · ext <;> [simp; simpa [φ] using congrArg CommAssoc4Vec.x₂ h34; simp; simp]

private theorem a02_orbit_of_six_nine_zero (j : Jordan2Case) (α₁ α₂ α₃ : ℂ)
    (hθ : IsPoissonCocycle ℂ (a02Cocycle α₁ α₂ α₃ j.b₄ j.b₅ 0 j.b₇ j.b₈ 0)) :
    ∃ (k : A02Model) (φ : A02 ≃ₙₐ[ℂ] A02),
      actCocycle (a02Cocycle α₁ α₂ α₃ j.b₄ j.b₅ 0 j.b₇ j.b₈ 0) φ = k.cocycle.1 := by
  cases j with
  | zero =>
    dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈] at hθ ⊢
    by_cases h3 : α₃ = 0
    · subst h3
      by_cases h2 : α₂ = 0
      · subst h2
        by_cases h1 : α₁ = 0
        · subst h1
          refine ⟨.p1, NonUnitalAlgEquiv.refl ℂ A02, ?_⟩
          rw [actCocycle_refl, A02Model.cocycle_eq_a02Cocycle]; rfl
        · refine ⟨.p2, autA02 α₁ 0 0 0 0 0 1 0 0 1 h1 (by norm_num), ?_⟩
          rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
          rw [actCocycle_a02Cocycle_eq_iff]
          refine ⟨by ext <;> simp; ring, by ext <;> simp, by ext <;> simp⟩
      · refine ⟨.p2, autA02 1 0 0 0 0 0 0 1 α₂⁻¹ (-α₁ * α₂⁻¹) one_ne_zero (by simp [h2]), ?_⟩
        rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
        rw [actCocycle_a02Cocycle_eq_iff]
        refine ⟨by ext <;> simp [inv_mul_cancel₀ h2], ?_, by ext <;> simp⟩
        ext <;> simp; linear_combination -α₁ * mul_inv_cancel₀ h2
    · refine ⟨.p3, autA02 1 0 (-α₂ * α₃⁻¹) (α₁ * α₃⁻¹) 0 0 1 0 0 α₃⁻¹ one_ne_zero (by simp [h3]),
        ?_⟩
      rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
      rw [actCocycle_a02Cocycle_eq_iff]
      refine ⟨?_, ?_, by ext <;> simp [inv_mul_cancel₀ h3]⟩
      · ext <;> simp; linear_combination -α₁ * inv_mul_cancel₀ h3
      · ext <;> simp; linear_combination -α₂ * α₃⁻¹ * inv_mul_cancel₀ h3
  | diag α =>
    dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈] at hθ ⊢
    have hjac := ((isPoissonCocycle_a02Cocycle_iff α₁ α₂ α₃ 1 0 0 0 α 0).mp hθ).2.2
    by_cases h3 : α₃ = 0
    · subst h3
      by_cases hα : α = 0
      · subst hα
        by_cases h2 : α₂ = 0
        · subst h2
          refine ⟨.p4 0, autA02 1 0 0 0 α₁ 0 1 0 0 1 one_ne_zero (by norm_num), ?_⟩
          rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
          rw [actCocycle_a02Cocycle_eq_iff]; refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)
        · refine ⟨.p5, autA02 1 0 0 0 α₁ 0 1 0 0 α₂⁻¹ one_ne_zero (by simp [h2]), ?_⟩
          rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
          rw [actCocycle_a02Cocycle_eq_iff]
          refine ⟨by ext <;> simp, by ext <;> simp [inv_mul_cancel₀ h2], by ext <;> simp⟩
      · refine ⟨.p4 α, autA02 1 0 0 0 α₁ (α₂ * α⁻¹) 1 0 0 1 one_ne_zero (by norm_num), ?_⟩
        rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
        rw [actCocycle_a02Cocycle_eq_iff]
        refine ⟨by ext <;> simp, ?_, by ext <;> simp⟩
        ext <;> simp; linear_combination -α₂ * inv_mul_cancel₀ hα
    · have hα : α = -1 := eq_neg_of_add_eq_zero_right
        ((mul_eq_zero.mp (by linear_combination -hjac : α₃ * (1 + α) = 0)).resolve_left h3)
      subst hα
      refine ⟨.p6, autA02 1 0 (-α₂ * α₃⁻¹) (α₁ * α₃⁻¹) 0 0 1 0 0 α₃⁻¹ one_ne_zero (by simp [h3]),
        ?_⟩
      rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
      rw [actCocycle_a02Cocycle_eq_iff]
      refine ⟨?_, ?_, by ext <;> simp [inv_mul_cancel₀ h3]⟩
      · ext <;> simp; linear_combination -α₁ * inv_mul_cancel₀ h3
      · ext <;> simp; linear_combination -α₂ * α₃⁻¹ * inv_mul_cancel₀ h3
  | jordanOne =>
    dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈] at hθ ⊢
    have hjac := ((isPoissonCocycle_a02Cocycle_iff α₁ α₂ α₃ 1 1 0 0 1 0).mp hθ).2.2
    have h3 : α₃ = 0 :=
      (mul_eq_zero.mp (by linear_combination -hjac : (2 : ℂ) * α₃ = 0)).resolve_left two_ne_zero
    subst h3
    refine ⟨.p7, autA02 1 0 0 0 α₁ (α₂ - α₁) 1 0 0 1 one_ne_zero (by norm_num), ?_⟩
    rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
    rw [actCocycle_a02Cocycle_eq_iff]; refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)
  | jordanZero =>
    dsimp only [Jordan2Case.b₄, Jordan2Case.b₅, Jordan2Case.b₇, Jordan2Case.b₈] at hθ ⊢
    by_cases h3 : α₃ = 0
    · subst h3
      by_cases h1 : α₁ = 0
      · subst h1
        refine ⟨.p8, autA02 1 0 0 0 α₂ 0 1 0 0 1 one_ne_zero (by norm_num), ?_⟩
        rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
        rw [actCocycle_a02Cocycle_eq_iff]; refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)
      · refine ⟨.p9, autA02 α₁ 0 0 0 α₂ 0 1 0 0 α₁⁻¹ h1 (by simp [h1]), ?_⟩
        rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
        rw [actCocycle_a02Cocycle_eq_iff]
        refine ⟨by ext <;> simp; ring, by ext <;> simp [mul_inv_cancel₀ h1], by ext <;> simp⟩
    · refine ⟨.p10, autA02 α₃ 0 0 α₁ (α₂ * α₃) 0 α₃ 0 0 1 h3 (by simpa using h3), ?_⟩
      rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
      rw [actCocycle_a02Cocycle_eq_iff]; refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp; ring)

private theorem a02_orbit_of_six_one (α₁ α₂ α₃ α₄ α₅ α₇ α₈ : ℂ)
    (hθ : IsPoissonCocycle ℂ (a02Cocycle α₁ α₂ α₃ α₄ α₅ 1 α₇ α₈ 0)) :
    ∃ (k : A02Model) (φ : A02 ≃ₙₐ[ℂ] A02),
      actCocycle (a02Cocycle α₁ α₂ α₃ α₄ α₅ 1 α₇ α₈ 0) φ = k.cocycle.1 := by
  obtain ⟨hq1, hq2, hq3⟩ :=
    (isPoissonCocycle_a02Cocycle_iff α₁ α₂ α₃ α₄ α₅ 1 α₇ α₈ 0).mp hθ
  have h7 : α₇ = 0 := by linear_combination -hq1
  have h8 : α₈ = 0 := by linear_combination -hq2
  subst h7 h8
  have h1 : α₁ = α₃ * α₄ := by linear_combination hq3
  subst h1
  let lam := α₂ - α₃ * α₅
  by_cases hlam : lam = 0
  · have h2 : α₂ = α₃ * α₅ := sub_eq_zero.mp hlam
    subst h2
    refine ⟨.p11, autA02 1 0 (-α₅) α₄ α₃ 0 1 0 0 1 one_ne_zero (by norm_num), ?_⟩
    rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
    rw [actCocycle_a02Cocycle_eq_iff]
    refine ⟨by ext <;> simp; ring, by ext <;> simp; ring, by ext <;> simp⟩
  · refine ⟨.p12, autA02 lam 0 (-lam * α₅) (lam * α₄) α₃ 0 1 0 0 1 hlam (by norm_num), ?_⟩
    rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]
    rw [actCocycle_a02Cocycle_eq_iff]
    refine ⟨by ext <;> simp; ring, by ext <;> simp; dsimp only [lam]; ring, by ext <;> simp⟩

private theorem exists_a02Model_actCocycle (θ : poissonTwoCocycles ℂ A02) :
    ∃ (k : A02Model) (φ : A02 ≃ₙₐ[ℂ] A02), actCocycle θ.1 φ = k.cocycle.1 := by
  obtain ⟨φ₁, α₁, α₂, α₃, α₄, α₅, α₆, α₇, α₈, h6, hact₁⟩ := a02_normalize_six_nine θ
  have hcoc₁ : IsPoissonCocycle ℂ (a02Cocycle α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ 0) :=
    hact₁ ▸ actCocycle_mem_poissonTwoCocycles θ.2 φ₁
  rcases h6 with rfl | rfl
  · obtain ⟨φ₂, j, γ₁, γ₂, γ₃, hact₂⟩ := a02_jordan_reduce_cocycle α₁ α₂ α₃ α₄ α₅ α₇ α₈
    have hcoc₂ : IsPoissonCocycle ℂ (a02Cocycle γ₁ γ₂ γ₃ j.b₄ j.b₅ 0 j.b₇ j.b₈ 0) :=
      hact₂ ▸ actCocycle_mem_poissonTwoCocycles hcoc₁ φ₂
    obtain ⟨k, φ₃, hact₃⟩ := a02_orbit_of_six_nine_zero j γ₁ γ₂ γ₃ hcoc₂
    refine ⟨k, φ₃.trans (φ₂.trans φ₁), ?_⟩
    rw [← actCocycle_trans, ← actCocycle_trans, hact₁, hact₂, hact₃]
  · obtain ⟨k, φ₂, hact₂⟩ := a02_orbit_of_six_one α₁ α₂ α₃ α₄ α₅ α₇ α₈ hcoc₁
    refine ⟨k, φ₂.trans φ₁, ?_⟩
    rw [← actCocycle_trans, hact₁, hact₂]

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{02}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 1` ($\mathcal{P}_{4,1}, \dots, \mathcal{P}_{4,12}$). -/
theorem exists_poissonModel4_equiv_of_base_a02 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A02) :
    ∃ m : PoissonModel4, m.baseIndex = 1 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨k, φ, hφ⟩ := exists_a02Model_actCocycle θ
  have heq : Nonempty (WithPoissonBracket θ ≃ₚₐ[ℂ] WithPoissonBracket k.cocycle) :=
    (nonempty_withPoissonBracket_equiv_iff θ k.cocycle).mpr ⟨φ, hφ⟩
  rcases heq with ⟨eθ⟩
  exact ⟨k.toPoissonModel4, k.baseIndex_eq_one, ⟨eP.trans (eθ.trans k.equivToAlg)⟩⟩

/-! ### 4. Orbit Invariants, Parameter Equivalence for $\mathcal{P}_{4,4}^\alpha$, and Pairwise
Non-Isomorphism -/

private def HasMulInBracket (P : Type*) [PoissonRing P] : Prop :=
  ∃ a u v : P, a * a ≠ 0 ∧ a * a = ⁅u, v⁆

private theorem hasMulInBracket_iff_of_equiv {P₁ P₂ : Type*}
    [PoissonRing P₁] [PoissonAlgebra ℂ P₁] [PoissonRing P₂] [PoissonAlgebra ℂ P₂]
    (e : P₁ ≃ₚₐ[ℂ] P₂) : HasMulInBracket P₁ ↔ HasMulInBracket P₂ := by
  constructor
  · rintro ⟨a, u, v, ha, huv⟩
    refine ⟨e a, e u, e v, ?_, ?_⟩
    · rw [← e.map_mul]; intro h0; exact ha ((nonUnitalAlgEquiv_apply_eq_zero_iff
        e.toNonUnitalAlgEquiv).mp h0)
    · rw [← e.map_mul, ← e.map_lie, huv]
  · rintro ⟨a, u, v, ha, huv⟩
    refine ⟨e.symm a, e.symm u, e.symm v, ?_, ?_⟩
    · rw [← e.symm.map_mul]; intro h0; exact ha ((nonUnitalAlgEquiv_apply_eq_zero_iff
        e.symm.toNonUnitalAlgEquiv).mp h0)
    · rw [← e.symm.map_mul, ← e.symm.map_lie, huv]

private theorem hasMulInBracket_false_of_x₂_zero {θ : poissonTwoCocycles ℂ A02}
    (hx₂ : ∀ u v : A02, (θ.1 u v).x₂ = 0) : ¬ HasMulInBracket (WithPoissonBracket θ) := by
  rintro ⟨a, u, v, ha, huv⟩
  have h2 := congrArg (fun z ↦ z.val.x₂) huv
  simp only [WithPoissonBracket.mul_val, WithPoissonBracket.lie_val,
    CommAssoc4Vec.mul_a02, hx₂] at h2
  apply ha
  apply WithPoissonBracket.ext
  ext <;> simp [h2]

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,4}^\alpha$:
$\mathcal{P}_{4,4}^\alpha \cong \mathcal{P}_{4,4}^\beta$ if and only if
$(\alpha - \beta)(\alpha \beta - 1) = 0$. -/
theorem p4_4_equiv_iff (α β : ℂ) :
    Nonempty (P4_4 α ≃ₚₐ[ℂ] P4_4 β) ↔ (α - β) * (α * β - 1) = 0 := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hcα : (cocycleP4_4 α).1 = a02Cocycle 0 0 0 1 0 0 0 α 0 :=
    (A02Model.p4 α).cocycle_eq_a02Cocycle
  have hcβ : (cocycleP4_4 β).1 = a02Cocycle 0 0 0 1 0 0 0 β 0 :=
    (A02Model.p4 β).cocycle_eq_a02Cocycle
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨a₁₁, a₂₁, a₃₁, a₄₁, a₂₃, a₂₄, a₃₃, a₃₄, a₄₃, a₄₄, ha₁₁, hdet, rfl⟩ :=
      exists_autA02_eq φ
    rw [hcα, hcβ, actCocycle_a02Cocycle_eq_iff] at hφ
    rcases hφ with ⟨h13, h14, _⟩
    have e13_3 : a₁₁ * a₃₃ = a₃₃ := by simpa using congrArg CommAssoc4Vec.x₃ h13
    have e13_4 : a₁₁ * a₄₃ * α = a₄₃ := by simpa using congrArg CommAssoc4Vec.x₄ h13
    have e14_3 : a₁₁ * a₃₄ = a₃₄ * β := by simpa using congrArg CommAssoc4Vec.x₃ h14
    have e14_4 : a₁₁ * a₄₄ * α = a₄₄ * β := by simpa using congrArg CommAssoc4Vec.x₄ h14
    by_cases hd1 : a₃₃ * a₄₄ = 0
    · have hd2 : a₃₄ * a₄₃ ≠ 0 := fun h0 ↦ hdet (by rw [hd1, h0, sub_self])
      have ha₃₄ : a₃₄ ≠ 0 := left_ne_zero_of_mul hd2
      have ha₄₃ : a₄₃ ≠ 0 := right_ne_zero_of_mul hd2
      have hb : a₁₁ = β := mul_right_cancel₀ ha₃₄ (by linear_combination e14_3)
      have ha : a₁₁ * α = 1 := mul_right_cancel₀ ha₄₃ (by linear_combination e13_4)
      have hab : α * β - 1 = 0 := by linear_combination ha - α * hb
      rw [hab, mul_zero]
    · have ha₃₃ : a₃₃ ≠ 0 := left_ne_zero_of_mul hd1
      have ha₄₄ : a₄₄ ≠ 0 := right_ne_zero_of_mul hd1
      have h1 : a₁₁ = 1 := mul_right_cancel₀ ha₃₃ (by linear_combination e13_3)
      have hab : α - β = 0 := mul_right_cancel₀ ha₄₄ (by linear_combination e14_4 - α * a₄₄ * h1)
      rw [hab, zero_mul]
  · intro h
    rcases mul_eq_zero.mp h with hab | hab
    · have hαβ : α = β := sub_eq_zero.mp hab
      subst hαβ
      exact ⟨NonUnitalAlgEquiv.refl ℂ A02, actCocycle_refl _⟩
    · have hprod : α * β = 1 := sub_eq_zero.mp hab
      have hβ : β ≠ 0 := right_ne_zero_of_mul_eq_one hprod
      refine ⟨autA02 β 0 0 0 0 0 0 1 1 0 hβ (by norm_num), ?_⟩
      rw [hcα, hcβ, actCocycle_a02Cocycle_eq_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp; linear_combination hprod
      · ext <;> simp
      · ext <;> simp

private theorem a02Cocycle_matrix_rel
    {α₁ α₂ α₃ α₄ α₅ α₇ α₈ β₁ β₂ β₃ β₄ β₅ β₇ β₈ : ℂ}
    {a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ : ℂ}
    (ha₁₁ : a₁₁ ≠ 0) (hdet : a₃₃ * a₄₄ - a₃₄ * a₄₃ ≠ 0)
    (h : actCocycle (a02Cocycle α₁ α₂ α₃ α₄ α₅ 0 α₇ α₈ 0)
           (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet) =
         a02Cocycle β₁ β₂ β₃ β₄ β₅ 0 β₇ β₈ 0) :
    (a₃₃ * a₄₄ - a₃₄ * a₄₃) * α₃ = a₁₁ ^ 2 * β₃ ∧
    a₁₁ * (α₄ * a₃₃ + α₅ * a₄₃) = a₃₃ * β₄ + a₃₄ * β₇ ∧
    a₁₁ * (α₇ * a₃₃ + α₈ * a₄₃) = a₄₃ * β₄ + a₄₄ * β₇ ∧
    a₁₁ * (α₄ * a₃₄ + α₅ * a₄₄) = a₃₃ * β₅ + a₃₄ * β₈ ∧
    a₁₁ * (α₇ * a₃₄ + α₈ * a₄₄) = a₄₃ * β₅ + a₄₄ * β₈ ∧
    β₄ + β₈ = a₁₁ * (α₄ + α₈) ∧
    β₄ * β₈ - β₅ * β₇ = a₁₁ ^ 2 * (α₄ * α₈ - α₅ * α₇) := by
  rw [actCocycle_a02Cocycle_eq_iff] at h
  rcases h with ⟨h13, h14, h34⟩
  have e34_2 : (a₃₃ * a₄₄ - a₄₃ * a₃₄) * α₃ = a₁₁ ^ 2 * β₃ := by
    simpa using congrArg CommAssoc4Vec.x₂ h34
  have m1 : a₁₁ * a₃₃ * α₄ + a₁₁ * a₄₃ * α₅ = a₃₃ * β₄ + a₃₄ * β₇ := by
    simpa using congrArg CommAssoc4Vec.x₃ h13
  have m2 : a₁₁ * a₃₃ * α₇ + a₁₁ * a₄₃ * α₈ = a₄₃ * β₄ + a₄₄ * β₇ := by
    simpa using congrArg CommAssoc4Vec.x₄ h13
  have m3 : a₁₁ * a₃₄ * α₄ + a₁₁ * a₄₄ * α₅ = a₃₃ * β₅ + a₃₄ * β₈ := by
    simpa using congrArg CommAssoc4Vec.x₃ h14
  have m4 : a₁₁ * a₃₄ * α₇ + a₁₁ * a₄₄ * α₈ = a₄₃ * β₅ + a₄₄ * β₈ := by
    simpa using congrArg CommAssoc4Vec.x₄ h14
  have htr : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * (β₄ + β₈ - a₁₁ * (α₄ + α₈)) = 0 := by
    linear_combination -a₄₄ * m1 + a₃₄ * m2 + a₄₃ * m3 - a₃₃ * m4
  have hdt : (a₃₃ * a₄₄ - a₃₄ * a₄₃) *
      (β₄ * β₈ - β₅ * β₇ - a₁₁ ^ 2 * (α₄ * α₈ - α₅ * α₇)) = 0 := by
    linear_combination
      -(a₁₁ * a₃₄ * α₇ + a₁₁ * a₄₄ * α₈) * m1 +
      (a₁₁ * a₃₄ * α₄ + a₁₁ * a₄₄ * α₅) * m2 +
      (a₄₃ * β₄ + a₄₄ * β₇) * m3 -
      (a₃₃ * β₄ + a₃₄ * β₇) * m4
  exact ⟨by linear_combination e34_2,
    by linear_combination m1, by linear_combination m2,
    by linear_combination m3, by linear_combination m4,
    sub_eq_zero.mp ((mul_eq_zero.mp htr).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hdt).resolve_left hdet)⟩

private def A02Model.hasMulFlag : A02Model → Prop
  | .p2 | .p3 | .p5 | .p6 | .p9 | .p10 | .p12 => True
  | .p1 | .p4 _ | .p7 | .p8 | .p11 => False

private theorem A02Model.hasMulInBracket_iff (k : A02Model) :
    HasMulInBracket (WithPoissonBracket k.cocycle) ↔ k.hasMulFlag := by
  have he₁_sq :
      (⟨CommAssoc4Vec.e₁⟩ : WithPoissonBracket k.cocycle) * ⟨CommAssoc4Vec.e₁⟩ ≠ 0 := by
    intro h0
    have h2 := congrArg (fun z ↦ z.val.x₂) h0
    simp only [WithPoissonBracket.mul_val, WithPoissonBracket.zero_val,
      CommAssoc4Vec.mul_a02, CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.zero_x₂, mul_one] at h2
    exact one_ne_zero h2
  cases k with
  | p1 | p4 _ | p7 | p8 | p11 =>
    dsimp only [A02Model.hasMulFlag]; simp only [iff_false]
    refine hasMulInBracket_false_of_x₂_zero fun u v ↦ ?_
    rw [A02Model.cocycle_eq_a02Cocycle]; dsimp only [A02Model.params]; simp
  | p2 | p9 =>
    dsimp only [A02Model.hasMulFlag]; simp only [iff_true]
    refine ⟨⟨CommAssoc4Vec.e₁⟩, ⟨CommAssoc4Vec.e₁⟩, ⟨CommAssoc4Vec.e₃⟩, he₁_sq, ?_⟩
    apply WithPoissonBracket.ext
    rw [WithPoissonBracket.mul_val, WithPoissonBracket.lie_val, A02Model.cocycle_eq_a02Cocycle]
    ext <;> simp [A02Model.params]
  | p3 | p6 | p10 =>
    dsimp only [A02Model.hasMulFlag]; simp only [iff_true]
    refine ⟨⟨CommAssoc4Vec.e₁⟩, ⟨CommAssoc4Vec.e₃⟩, ⟨CommAssoc4Vec.e₄⟩, he₁_sq, ?_⟩
    apply WithPoissonBracket.ext
    rw [WithPoissonBracket.mul_val, WithPoissonBracket.lie_val, A02Model.cocycle_eq_a02Cocycle]
    ext <;> simp [A02Model.params]
  | p5 | p12 =>
    dsimp only [A02Model.hasMulFlag]; simp only [iff_true]
    refine ⟨⟨CommAssoc4Vec.e₁⟩, ⟨CommAssoc4Vec.e₁⟩, ⟨CommAssoc4Vec.e₄⟩, he₁_sq, ?_⟩
    apply WithPoissonBracket.ext
    rw [WithPoissonBracket.mul_val, WithPoissonBracket.lie_val, A02Model.cocycle_eq_a02Cocycle]
    ext <;> simp [A02Model.params]

private theorem a02Model_inv_preserve {k₁ k₂ : A02Model}
    (h : Nonempty (WithPoissonBracket k₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket k₂.cocycle)) :
    ((k₁.params.α₆ = 0 ∧ k₁.params.α₉ = 0) ↔ (k₂.params.α₆ = 0 ∧ k₂.params.α₉ = 0)) ∧
    ((k₁.params.α₆ = 0 ∧ k₁.params.α₉ = 0 ∧ k₁.params.α₃ = 0) ↔
      (k₂.params.α₆ = 0 ∧ k₂.params.α₉ = 0 ∧ k₂.params.α₃ = 0)) ∧
    ((k₁.params.α₆ = 0 ∧ k₁.params.α₉ = 0 ∧ k₁.params.α₄ = 0 ∧ k₁.params.α₅ = 0 ∧
        k₁.params.α₇ = 0 ∧ k₁.params.α₈ = 0) ↔
      (k₂.params.α₆ = 0 ∧ k₂.params.α₉ = 0 ∧ k₂.params.α₄ = 0 ∧ k₂.params.α₅ = 0 ∧
        k₂.params.α₇ = 0 ∧ k₂.params.α₈ = 0)) ∧
    ((k₁.params.α₆ = 0 ∧ k₁.params.α₉ = 0 ∧ k₁.params.α₄ + k₁.params.α₈ = 0) ↔
      (k₂.params.α₆ = 0 ∧ k₂.params.α₉ = 0 ∧ k₂.params.α₄ + k₂.params.α₈ = 0)) ∧
    ((k₁.params.α₆ = 0 ∧ k₁.params.α₉ = 0 ∧
        k₁.params.α₄ * k₁.params.α₈ - k₁.params.α₅ * k₁.params.α₇ = 0) ↔
      (k₂.params.α₆ = 0 ∧ k₂.params.α₉ = 0 ∧
        k₂.params.α₄ * k₂.params.α₈ - k₂.params.α₅ * k₂.params.α₇ = 0)) ∧
    (k₁.cocycle.1 = 0 ↔ k₂.cocycle.1 = 0) ∧
    (k₁.hasMulFlag ↔ k₂.hasMulFlag) := by
  have imp_dir : ∀ {m₁ m₂ : A02Model},
      Nonempty (WithPoissonBracket m₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket m₂.cocycle) →
      ((m₁.params.α₆ = 0 ∧ m₁.params.α₉ = 0) → (m₂.params.α₆ = 0 ∧ m₂.params.α₉ = 0)) ∧
      ((m₁.params.α₆ = 0 ∧ m₁.params.α₉ = 0 ∧ m₁.params.α₃ = 0) →
        (m₂.params.α₆ = 0 ∧ m₂.params.α₉ = 0 ∧ m₂.params.α₃ = 0)) ∧
      ((m₁.params.α₆ = 0 ∧ m₁.params.α₉ = 0 ∧ m₁.params.α₄ = 0 ∧ m₁.params.α₅ = 0 ∧
          m₁.params.α₇ = 0 ∧ m₁.params.α₈ = 0) →
        (m₂.params.α₆ = 0 ∧ m₂.params.α₉ = 0 ∧ m₂.params.α₄ = 0 ∧ m₂.params.α₅ = 0 ∧
          m₂.params.α₇ = 0 ∧ m₂.params.α₈ = 0)) ∧
      ((m₁.params.α₆ = 0 ∧ m₁.params.α₉ = 0 ∧ m₁.params.α₄ + m₁.params.α₈ = 0) →
        (m₂.params.α₆ = 0 ∧ m₂.params.α₉ = 0 ∧ m₂.params.α₄ + m₂.params.α₈ = 0)) ∧
      ((m₁.params.α₆ = 0 ∧ m₁.params.α₉ = 0 ∧
          m₁.params.α₄ * m₁.params.α₈ - m₁.params.α₅ * m₁.params.α₇ = 0) →
        (m₂.params.α₆ = 0 ∧ m₂.params.α₉ = 0 ∧
          m₂.params.α₄ * m₂.params.α₈ - m₂.params.α₅ * m₂.params.α₇ = 0)) ∧
      (m₁.cocycle.1 = 0 → m₂.cocycle.1 = 0) := by
    intro m₁ m₂ ⟨e⟩
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff m₁.cocycle m₂.cocycle).mp ⟨e⟩
    obtain ⟨a₁₁, a₂₁, a₃₁, a₄₁, a₂₃, a₂₄, a₃₃, a₃₄, a₄₃, a₄₄, ha₁₁, hdet, rfl⟩ :=
      exists_autA02_eq φ
    set p₁ := m₁.params; set p₂ := m₂.params
    have hact : actCocycle
        (a02Cocycle p₁.α₁ p₁.α₂ p₁.α₃ p₁.α₄ p₁.α₅ p₁.α₆ p₁.α₇ p₁.α₈ p₁.α₉)
        (autA02 a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet) =
        a02Cocycle p₂.α₁ p₂.α₂ p₂.α₃ p₂.α₄ p₂.α₅ p₂.α₆ p₂.α₇ p₂.α₈ p₂.α₉ := by
      rw [← m₁.cocycle_eq_a02Cocycle, ← m₂.cocycle_eq_a02Cocycle, hφ]
    have h69 : p₁.α₆ = 0 ∧ p₁.α₉ = 0 → p₂.α₆ = 0 ∧ p₂.α₉ = 0 := by
      rintro ⟨h6, h9⟩
      have hact0 := hact; rw [h6, h9] at hact0
      have h34 := ((actCocycle_a02Cocycle_eq_iff _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ a₁₁ a₂₁ a₃₁ a₄₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ a₄₄ ha₁₁ hdet).mp hact0).2.2
      have h3 : (0 : ℂ) = a₃₃ * p₂.α₆ + a₃₄ * p₂.α₉ := by simpa using congrArg CommAssoc4Vec.x₃ h34
      have h4 : (0 : ℂ) = a₄₃ * p₂.α₆ + a₄₄ * p₂.α₉ := by simpa using congrArg CommAssoc4Vec.x₄ h34
      have hb6 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₂.α₆ = 0 := by linear_combination -a₄₄ * h3 + a₃₄ * h4
      have hb9 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₂.α₉ = 0 := by linear_combination a₄₃ * h3 - a₃₃ * h4
      exact ⟨(mul_eq_zero.mp hb6).resolve_left hdet, (mul_eq_zero.mp hb9).resolve_left hdet⟩
    have hrel0 : p₁.α₆ = 0 → p₁.α₉ = 0 →
        (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₁.α₃ = a₁₁ ^ 2 * p₂.α₃ ∧
        a₁₁ * (p₁.α₄ * a₃₃ + p₁.α₅ * a₄₃) = a₃₃ * p₂.α₄ + a₃₄ * p₂.α₇ ∧
        a₁₁ * (p₁.α₇ * a₃₃ + p₁.α₈ * a₄₃) = a₄₃ * p₂.α₄ + a₄₄ * p₂.α₇ ∧
        a₁₁ * (p₁.α₄ * a₃₄ + p₁.α₅ * a₄₄) = a₃₃ * p₂.α₅ + a₃₄ * p₂.α₈ ∧
        a₁₁ * (p₁.α₇ * a₃₄ + p₁.α₈ * a₄₄) = a₄₃ * p₂.α₅ + a₄₄ * p₂.α₈ ∧
        p₂.α₄ + p₂.α₈ = a₁₁ * (p₁.α₄ + p₁.α₈) ∧
        p₂.α₄ * p₂.α₈ - p₂.α₅ * p₂.α₇ = a₁₁ ^ 2 * (p₁.α₄ * p₁.α₈ - p₁.α₅ * p₁.α₇) := by
      intro h6 h9
      obtain ⟨hb6, hb9⟩ := h69 ⟨h6, h9⟩
      have hact0 := hact; rw [h6, h9, hb6, hb9] at hact0
      exact a02Cocycle_matrix_rel ha₁₁ hdet hact0
    refine ⟨h69, ?_, ?_, ?_, ?_, fun hz ↦ by rw [← hφ, hz, zero_actCocycle]⟩
    · rintro ⟨h6, h9, h30⟩
      obtain ⟨hb6, hb9⟩ := h69 ⟨h6, h9⟩
      have r1 := (hrel0 h6 h9).1; rw [h30, mul_zero] at r1
      exact ⟨hb6, hb9, (mul_eq_zero.mp r1.symm).resolve_left (pow_ne_zero 2 ha₁₁)⟩
    · rintro ⟨h6, h9, hm4, hm5, hm7, hm8⟩
      obtain ⟨hb6, hb9⟩ := h69 ⟨h6, h9⟩
      obtain ⟨_, m1, m2, m3, m4, _, _⟩ := hrel0 h6 h9
      simp only [hm4, hm5, hm7, hm8, zero_mul, mul_zero, add_zero] at m1 m2 m3 m4
      have hb4 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₂.α₄ = 0 := by linear_combination -a₄₄ * m1 + a₃₄ * m2
      have hb7 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₂.α₇ = 0 := by linear_combination a₄₃ * m1 - a₃₃ * m2
      have hb5 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₂.α₅ = 0 := by linear_combination -a₄₄ * m3 + a₃₄ * m4
      have hb8 : (a₃₃ * a₄₄ - a₃₄ * a₄₃) * p₂.α₈ = 0 := by linear_combination a₄₃ * m3 - a₃₃ * m4
      exact ⟨hb6, hb9,
        (mul_eq_zero.mp hb4).resolve_left hdet, (mul_eq_zero.mp hb5).resolve_left hdet,
        (mul_eq_zero.mp hb7).resolve_left hdet, (mul_eq_zero.mp hb8).resolve_left hdet⟩
    · rintro ⟨h6, h9, htr⟩
      exact ⟨(h69 ⟨h6, h9⟩).1, (h69 ⟨h6, h9⟩).2, by rw [(hrel0 h6 h9).2.2.2.2.2.1, htr, mul_zero]⟩
    · rintro ⟨h6, h9, hdt⟩
      exact ⟨(h69 ⟨h6, h9⟩).1, (h69 ⟨h6, h9⟩).2, by rw [(hrel0 h6 h9).2.2.2.2.2.2, hdt, mul_zero]⟩
  rcases h with ⟨e⟩
  have h12 := imp_dir ⟨e⟩; have h21 := imp_dir ⟨e.symm⟩
  have hmul : k₁.hasMulFlag ↔ k₂.hasMulFlag := by
    rw [← k₁.hasMulInBracket_iff, ← k₂.hasMulInBracket_iff]
    exact hasMulInBracket_iff_of_equiv e
  exact ⟨⟨h12.1, h21.1⟩, ⟨h12.2.1, h21.2.1⟩, ⟨h12.2.2.1, h21.2.2.1⟩,
    ⟨h12.2.2.2.1, h21.2.2.2.1⟩, ⟨h12.2.2.2.2.1, h21.2.2.2.2.1⟩,
    ⟨h12.2.2.2.2.2, h21.2.2.2.2.2⟩, hmul⟩

private theorem not_equiv_p4_4_p4_7 (α : ℂ) : ¬ Nonempty (P4_4 α ≃ₚₐ[ℂ] P4_7) := by
  intro ⟨e⟩
  obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff (cocycleP4_4 α) cocycleP4_7).mp ⟨e⟩
  obtain ⟨a₁₁, a₂₁, a₃₁, a₄₁, a₂₃, a₂₄, a₃₃, a₃₄, a₄₃, a₄₄, ha₁₁, hdet, rfl⟩ :=
    exists_autA02_eq φ
  have hm1 := (A02Model.p4 α).cocycle_eq_a02Cocycle
  have hm2 := A02Model.p7.cocycle_eq_a02Cocycle
  dsimp only [A02Model.params, A02Model.cocycle] at hm1 hm2
  rw [hm1, hm2] at hφ
  obtain ⟨_, _, _, m3, m4, htr, hdt⟩ := a02Cocycle_matrix_rel ha₁₁ hdet hφ
  have hdisc : (a₁₁ * (1 - α)) ^ 2 = 0 := by
    linear_combination -(2 + a₁₁ * (1 + α)) * htr + 4 * hdt
  have hα1 : α = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero hdisc)).resolve_left ha₁₁)).symm
  subst hα1
  have ha11_1 : a₁₁ = 1 := mul_right_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination -htr)
  subst ha11_1
  have ha33 : a₃₃ = 0 := by linear_combination -m3
  have ha43 : a₄₃ = 0 := by linear_combination -m4
  exact hdet (by simp [ha33, ha43])

private theorem A02Model.cocycle_eq_zero_iff (k : A02Model) :
    k.cocycle.1 = 0 ↔ k = .p1 := by
  cases k with
  | p1 => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ =>
    refine ⟨fun hz ↦ ?_, fun h ↦ by cases h⟩
    exfalso
    rw [A02Model.cocycle_eq_a02Cocycle] at hz; dsimp only [A02Model.params] at hz
    have h13 := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hz) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₃
    have h14 := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hz) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₄
    have h34 := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hz) CommAssoc4Vec.e₃)) CommAssoc4Vec.e₄
    first
    | simpa using congrArg CommAssoc4Vec.x₂ h13
    | simpa using congrArg CommAssoc4Vec.x₂ h14
    | simpa using congrArg CommAssoc4Vec.x₂ h34
    | simpa using congrArg CommAssoc4Vec.x₃ h13
    | simpa using congrArg CommAssoc4Vec.x₃ h14
    | simpa using congrArg CommAssoc4Vec.x₃ h34

private theorem a02Model_equiv_iff (k₁ k₂ : A02Model) :
    Nonempty (WithPoissonBracket k₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket k₂.cocycle) ↔
      (k₁ = k₂ ∨ ∃ α β : ℂ, k₁ = .p4 α ∧ k₂ = .p4 β ∧ (α - β) * (α * β - 1) = 0) := by
  constructor
  · intro h
    obtain ⟨i1, i2, i3, i4, i5, i6, hmul⟩ := a02Model_inv_preserve h
    rw [k₁.cocycle_eq_zero_iff, k₂.cocycle_eq_zero_iff] at i6
    cases k₁ <;> cases k₂
    all_goals try exact Or.inl rfl
    all_goals try (exfalso; cases (i6.mp rfl))
    all_goals try (exfalso; cases (i6.mpr rfl))
    all_goals try (simp [A02Model.params, A02Model.hasMulFlag] at i1 i2 i3 i4 i5 hmul; done)
    · exact Or.inr ⟨_, _, rfl, rfl, (p4_4_equiv_iff _ _).mp h⟩
    · exfalso; exact not_equiv_p4_4_p4_7 _ h
    · exfalso; dsimp only [A02Model.params] at i4 i5
      have htr := (i4.mpr ⟨rfl, rfl, zero_add 0⟩).2.2
      have hdt := (i5.mpr ⟨rfl, rfl, by ring⟩).2.2
      exact one_ne_zero (by linear_combination htr - hdt)
    · exfalso; rcases h with ⟨e⟩; exact not_equiv_p4_4_p4_7 _ ⟨e.symm⟩
    · exfalso; dsimp only [A02Model.params] at i4 i5
      have htr := (i4.mp ⟨rfl, rfl, zero_add 0⟩).2.2
      have hdt := (i5.mp ⟨rfl, rfl, by ring⟩).2.2
      exact one_ne_zero (by linear_combination htr - hdt)
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩)
    · exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · exact (p4_4_equiv_iff α β).mpr hab

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{02}$ ($\mathcal{P}_{4,1}, \dots, \mathcal{P}_{4,12}$). -/
theorem poissonModel4_equiv_iff_of_base_a02 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 1) (h₂ : m₂.baseIndex = 1) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_4 α ∧ m₂ = .p4_4 β ∧ (α - β) * (α * β - 1) = 0) := by
  obtain ⟨k₁, rfl⟩ := exists_a02Model_of_baseIndex_eq_one h₁
  obtain ⟨k₂, rfl⟩ := exists_a02Model_of_baseIndex_eq_one h₂
  have heq : Nonempty (k₁.toPoissonModel4.toAlg ≃ₚₐ[ℂ] k₂.toPoissonModel4.toAlg) ↔
      Nonempty (WithPoissonBracket k₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket k₂.cocycle) :=
    ⟨fun ⟨e⟩ ↦ ⟨k₁.equivToAlg.trans (e.trans k₂.equivToAlg.symm)⟩,
     fun ⟨e⟩ ↦ ⟨k₁.equivToAlg.symm.trans (e.trans k₂.equivToAlg)⟩⟩
  rw [heq, a02Model_equiv_iff]
  constructor
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨α, β, rfl, rfl, hab⟩
  · rintro (hm | ⟨α, β, hm1, hm2, hab⟩)
    · exact Or.inl (A02Model.toPoissonModel4_inj hm)
    · have hk1 : k₁ = .p4 α := A02Model.toPoissonModel4_inj hm1
      have hk2 : k₂ = .p4 β := A02Model.toPoissonModel4_inj hm2
      exact Or.inr ⟨α, β, hk1, hk2, hab⟩

end Papers.arxiv_2410_07957
