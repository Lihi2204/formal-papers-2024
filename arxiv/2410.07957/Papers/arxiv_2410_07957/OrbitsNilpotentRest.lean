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
public import Papers.arxiv_2410_07957.OrbitsA07
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Poisson $2$-Cocycles and Automorphism Orbits over $\mathcal{A}_{04}$–$\mathcal{A}_{09}$

This module formalizes the nilpotent commutative associative branches $\mathcal{A}_{04}$,
$\mathcal{A}_{05}$, $\mathcal{A}_{06}$, $\mathcal{A}_{08}$, and $\mathcal{A}_{09}$ (and re-exports
$\mathcal{A}_{07}$ from `OrbitsA07.lean`, covering $\mathcal{P}_{4,21}$–$\mathcal{P}_{4,34}$) of
Abdelwahab and Sánchez, *Classification of $4$-dimensional complex Poisson algebras*
(`arXiv:2410.07957`), Section 4 (lines 1574–1901 of `Poisson_algebras.tex`) and Theorem 3.2
(`\label{main}`, lines 526–607, 812–820), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a04`,
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a04`: $\mathcal{A}_{04}$
  ($\mathcal{P}_{4,21}$–$\mathcal{P}_{4,23}$).
* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a05`,
  `Papers.«arxiv-2410.07957».p4_25_equiv_iff`,
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a05`: $\mathcal{A}_{05}$ via
  $\mathcal{A}_{05}'$ ($\mathcal{P}_{4,24}, \mathcal{P}_{4,25}^\alpha$, criterion $\alpha = \beta$).
* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a06`,
  `Papers.«arxiv-2410.07957».p4_28_equiv_iff`,
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a06`: $\mathcal{A}_{06}$
  ($\mathcal{P}_{4,26}$–$\mathcal{P}_{4,28}^\alpha$, criterion $\alpha = \beta$).
* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a08`,
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a08`,
  `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a09`,
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a09`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_nilpotentRest`: $\mathcal{A}_{08}$
  ($\mathcal{P}_{4,32}, \mathcal{P}_{4,33}$), $\mathcal{A}_{09}$ ($\mathcal{P}_{4,34}$), and
  unified equivalence across $\mathcal{A}_{04}$–$\mathcal{A}_{09}$.

## Formalization notes

None in the $\mathcal{A}_{04}$–$\mathcal{A}_{09}$ branches.
-/

public section

namespace Papers.arxiv_2410_07957

private lemma sq_eq_zero {z : ℂ} (h : z ^ 2 = 0) : z = 0 := by
  rwa [sq, mul_self_eq_zero] at h

/-! ### 1. Branch $\mathcal{A}_{04}$ ($e_1^2 = e_2, e_1 \cdot e_2 = e_3$):
$\mathcal{P}_{4,21}$–$\mathcal{P}_{4,23}$ -/

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{04}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{1,4}, \alpha_2 \Delta_{1,4})$. -/
def a04Cocycle (α₁ α₂ : ℂ) : A04 →ₗ[ℂ] A04 →ₗ[ℂ] A04 :=
  vec4SkewBilin .a04 0 0 ⟨0, 0, α₁, α₂⟩ 0 0 0

theorem a04Cocycle_apply (α₁ α₂ : ℂ) (x y : A04) :
    a04Cocycle α₁ α₂ x y = (x.x₁ * y.x₄ - x.x₄ * y.x₁) • (⟨0, 0, α₁, α₂⟩ : A04) := by
  change vec4SkewBilin .a04 0 0 ⟨0, 0, α₁, α₂⟩ 0 0 0 x y = _
  rw [vec4SkewBilin_apply]; simp only [smul_zero, zero_add, add_zero]

@[simp] theorem a04Cocycle_self (α₁ α₂ : ℂ) (x : A04) : a04Cocycle α₁ α₂ x x = 0 :=
  vec4SkewBilin_self .a04 0 0 ⟨0, 0, α₁, α₂⟩ 0 0 0 x
@[simp] theorem a04Cocycle_e₁_e₄ (α₁ α₂ : ℂ) :
    a04Cocycle α₁ α₂ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = ⟨0, 0, α₁, α₂⟩ := by
  ext <;> simp [a04Cocycle_apply]
@[simp] theorem a04Cocycle_x₁ (α₁ α₂ : ℂ) (x y : A04) :
    (a04Cocycle α₁ α₂ x y).x₁ = 0 := by rw [a04Cocycle_apply]; simp
@[simp] theorem a04Cocycle_x₂ (α₁ α₂ : ℂ) (x y : A04) :
    (a04Cocycle α₁ α₂ x y).x₂ = 0 := by rw [a04Cocycle_apply]; simp
@[simp] theorem a04Cocycle_x₃ (α₁ α₂ : ℂ) (x y : A04) :
    (a04Cocycle α₁ α₂ x y).x₃ = (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₁ := by rw [a04Cocycle_apply]; simp
@[simp] theorem a04Cocycle_x₄ (α₁ α₂ : ℂ) (x y : A04) :
    (a04Cocycle α₁ α₂ x y).x₄ = (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₂ := by rw [a04Cocycle_apply]; simp

/-- Every `a04Cocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{04}$. -/
theorem isPoissonCocycle_a04Cocycle (α₁ α₂ : ℂ) :
    IsPoissonCocycle ℂ (a04Cocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a04 0 0 ⟨0, 0, α₁, α₂⟩ 0 0 0)
  refine isPoissonCocycle_vec4SkewBilin (by ext <;> simp)
    (by ext <;> simp [vec4SkewBilin_right_e₂]) (by ext <;> simp [vec4SkewBilin_right_e₃])
    (by ext <;> simp) (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{04}, \mathcal{A}_{04})$: every Poisson
$2$-cocycle on $\mathcal{A}_{04}$ has the form `a04Cocycle α₁ α₂`. -/
theorem mem_poissonTwoCocycles_a04_iff (θ : A04 →ₗ[ℂ] A04 →ₗ[ℂ] A04) :
    θ ∈ poissonTwoCocycles ℂ A04 ↔ ∃ α₁ α₂ : ℂ, θ = a04Cocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have hann_x12 : ∀ u z : A04, u.x₁ = 0 → u.x₂ = 0 →
        (θ u z).x₁ = 0 ∧ (θ u z).x₂ = 0 := fun u z hu1 hu2 ↦ by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ u z
      have hm1 : (CommAssoc4Vec.e₁ : A04) * u = 0 := by ext <;> simp [hu1, hu2]
      have hm2 : θ CommAssoc4Vec.e₁ z * u = 0 := by ext <;> simp [hu1, hu2]
      rw [hm1, map_zero, LinearMap.zero_apply, hm2, zero_add] at hl
      exact ⟨by simpa using (congrArg CommAssoc4Vec.x₂ hl).symm,
             by simpa using (congrArg CommAssoc4Vec.x₃ hl).symm⟩
    have he₂_eq : ∀ z : A04,
        θ CommAssoc4Vec.e₂ z =
          ⟨0, 2 * (θ CommAssoc4Vec.e₁ z).x₁, 2 * (θ CommAssoc4Vec.e₁ z).x₂, 0⟩ := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₁ : A04) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rw [hsq] at hl; rw [hl]; ext <;> simp <;> ring
    have hb12_x1 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁ = 0 := by
      have h21 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁).x₁ = 0 := by rw [he₂_eq]
      rw [hθ.skew]; simp [h21]
    have hb12_x2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₂ = 0 := by
      have h22 := congrArg CommAssoc4Vec.x₃ (he₂_eq CommAssoc4Vec.e₂)
      rw [hθ.map_self] at h22
      exact (mul_eq_zero.mp (by simpa using h22.symm)).resolve_left two_ne_zero
    have he₁_x12 : ∀ z : A04,
        (θ CommAssoc4Vec.e₁ z).x₁ = 0 ∧ (θ CommAssoc4Vec.e₁ z).x₂ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      have h11 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ = 0 := hθ.map_self _
      have h31 := hann_x12 CommAssoc4Vec.e₃ CommAssoc4Vec.e₁ rfl rfl
      have h41 := hann_x12 CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ rfl rfl
      have h13_1 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₁ = 0 := by rw [hθ.skew]; simp [h31.1]
      have h13_2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₂ = 0 := by rw [hθ.skew]; simp [h31.2]
      have h14_1 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₁ = 0 := by rw [hθ.skew]; simp [h41.1]
      have h14_2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₂ = 0 := by rw [hθ.skew]; simp [h41.2]
      simp [map_add, map_smul, h11, hb12_x1, hb12_x2, h13_1, h13_2, h14_1, h14_2]
    have he₂_zero : ∀ z : A04, θ CommAssoc4Vec.e₂ z = 0 := fun z ↦ by
      rw [he₂_eq z, (he₁_x12 z).1, (he₁_x12 z).2]; ext <;> simp
    have he₃_zero : ∀ z : A04, θ CommAssoc4Vec.e₃ z = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₁ : A04) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ z
      rw [hm, he₂_zero z, mul_zero, add_zero] at hl
      rw [hl]; ext <;> simp [(he₁_x12 z).1]
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = 0 := by rw [hθ.skew, he₂_zero, neg_zero]
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = 0 := by rw [hθ.skew, he₃_zero, neg_zero]
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₄⟩ := by
      ext <;> simp [(he₁_x12 CommAssoc4Vec.e₄).1, (he₁_x12 CommAssoc4Vec.e₄).2]
    refine ⟨(θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₃,
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [hb12, hb13, hb14, he₂_zero, he₂_zero, he₃_zero]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a04Cocycle α₁ α₂

private def autA04ToFun (a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ : ℂ) (x : A04) : A04 :=
  ⟨a₁₁ * x.x₁, a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂,
   a₃₁ * x.x₁ + 2 * a₁₁ * a₂₁ * x.x₂ + a₁₁ ^ 3 * x.x₃ + a₃₄ * x.x₄, a₄₁ * x.x₁ + a₄₄ * x.x₄⟩

private noncomputable def autA04InvFun (a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ : ℂ) (y : A04) : A04 :=
  let x₁ := a₁₁⁻¹ * y.x₁
  let x₂ := (a₁₁ ^ 2)⁻¹ * (y.x₂ - a₂₁ * x₁)
  let x₄ := a₄₄⁻¹ * (y.x₄ - a₄₁ * x₁)
  ⟨x₁, x₂, (a₁₁ ^ 3)⁻¹ * (y.x₃ - a₃₁ * x₁ - 2 * a₁₁ * a₂₁ * x₂ - a₃₄ * x₄), x₄⟩

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{04}$ with $a_{11} \neq 0$
and $a_{44} \neq 0$. -/
noncomputable def autA04 (a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) : A04 ≃ₙₐ[ℂ] A04 :=
  mkNonUnitalAlgEquivOfLinear
    (autA04ToFun a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄) (autA04InvFun a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄)
    (fun x ↦ by
      dsimp only [autA04ToFun, autA04InvFun]
      have hx₁ : a₁₁⁻¹ * (a₁₁ * x.x₁) = x.x₁ := inv_mul_cancel_left₀ ha₁₁ x.x₁
      have hx₂ : (a₁₁ ^ 2)⁻¹ * (a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂ - a₂₁ * x.x₁) = x.x₂ := by
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₁₁)]
      have hx₄ : a₄₄⁻¹ * (a₄₁ * x.x₁ + a₄₄ * x.x₄ - a₄₁ * x.x₁) = x.x₄ := by
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha₄₄]
      ext <;> dsimp only
      · exact hx₁
      · rw [hx₁]; exact hx₂
      · rw [hx₁, hx₂, hx₄, show a₃₁ * x.x₁ + 2 * a₁₁ * a₂₁ * x.x₂ + a₁₁ ^ 3 * x.x₃ + a₃₄ * x.x₄ -
          a₃₁ * x.x₁ - 2 * a₁₁ * a₂₁ * x.x₂ - a₃₄ * x.x₄ = a₁₁ ^ 3 * x.x₃ by ring,
          inv_mul_cancel_left₀ (pow_ne_zero 3 ha₁₁)]
      · rw [hx₁]; exact hx₄)
    (fun y ↦ by
      dsimp only [autA04ToFun, autA04InvFun]; ext <;> dsimp only
      · exact mul_inv_cancel_left₀ ha₁₁ y.x₁
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₁₁)]; ring
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 3 ha₁₁)]; ring
      · rw [mul_inv_cancel_left₀ ha₄₄]; ring)
    (fun _ _ ↦ by ext <;> simp [autA04ToFun] <;> ring)
    (fun _ _ ↦ by ext <;> simp [autA04ToFun] <;> ring)
    (fun _ _ ↦ by ext <;> simp [autA04ToFun] <;> ring)

@[simp] theorem autA04_apply (a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) (x : A04) :
    autA04 a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ ha₁₁ ha₄₄ x =
      ⟨a₁₁ * x.x₁, a₂₁ * x.x₁ + a₁₁ ^ 2 * x.x₂,
       a₃₁ * x.x₁ + 2 * a₁₁ * a₂₁ * x.x₂ + a₁₁ ^ 3 * x.x₃ + a₃₄ * x.x₄,
       a₄₁ * x.x₁ + a₄₄ * x.x₄⟩ := by
  simp [autA04, autA04ToFun]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{04})$. -/
theorem exists_autA04_eq (φ : A04 ≃ₙₐ[ℂ] A04) :
    ∃ (a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ : ℂ) (ha₁₁ : a₁₁ ≠ 0) (ha₄₄ : a₄₄ ≠ 0),
      φ = autA04 a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ ha₁₁ ha₄₄ := by
  let a₁₁ := (φ CommAssoc4Vec.e₁).x₁; let a₂₁ := (φ CommAssoc4Vec.e₁).x₂
  let a₃₁ := (φ CommAssoc4Vec.e₁).x₃; let a₄₁ := (φ CommAssoc4Vec.e₁).x₄
  let a₃₄ := (φ CommAssoc4Vec.e₄).x₃; let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  have he₂ : φ CommAssoc4Vec.e₂ = ⟨0, a₁₁ ^ 2, 2 * a₁₁ * a₂₁, 0⟩ := by
    have hsq : (CommAssoc4Vec.e₁ : A04) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp
    rw [← hsq, map_mul]; ext <;> simp [a₁₁, a₂₁] <;> ring
  have he₃ : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₁₁ ^ 3, 0⟩ := by
    have hm : (CommAssoc4Vec.e₁ : A04) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
    rw [← hm, map_mul, he₂]; ext <;> simp [a₁₁]; ring
  have ha₁₁ : a₁₁ ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg CommAssoc4Vec.x₃
      ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp (by rw [he₃, h0]; ext <;> simp)))
  have he₄_mul : φ CommAssoc4Vec.e₄ * CommAssoc4Vec.e₁ = 0 := by
    have h0 : (CommAssoc4Vec.e₄ : A04) * φ.symm CommAssoc4Vec.e₁ = 0 := by ext <;> simp
    rw [← φ.apply_symm_apply CommAssoc4Vec.e₁, ← map_mul, h0, map_zero]
  have he₄ : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₃₄, a₄₄⟩ := by
    have hx1 : (φ CommAssoc4Vec.e₄).x₁ = 0 := by simpa using congrArg CommAssoc4Vec.x₂ he₄_mul
    have hx2 : (φ CommAssoc4Vec.e₄).x₂ = 0 := by simpa using congrArg CommAssoc4Vec.x₃ he₄_mul
    ext <;> simp [hx1, hx2, a₃₄, a₄₄]
  have hφ_apply : ∀ x : A04, φ x = autA04ToFun a₁₁ a₂₁ a₃₁ a₃₄ a₄₁ a₄₄ x := fun x ↦ by
    have he₁ : φ CommAssoc4Vec.e₁ = ⟨a₁₁, a₂₁, a₃₁, a₄₁⟩ := by ext <;> rfl
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he₁, he₂, he₃, he₄]
    ext <;> simp [autA04ToFun] <;> ring
  have ha₄₄ : a₄₄ ≠ 0 := fun h0 ↦ by
    have hv0 : φ ⟨0, 0, -((a₁₁ ^ 3)⁻¹ * a₃₄), 1⟩ = 0 := by
      rw [hφ_apply]; ext <;> simp [autA04ToFun, h0, mul_inv_cancel_left₀ (pow_ne_zero 3 ha₁₁)]
    exact one_ne_zero (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp hv0))
  refine ⟨a₁₁, a₂₁, a₃₁, a₃₄, a₄₁, a₄₄, ha₁₁, ha₄₄, ?_⟩
  ext x <;> rw [hφ_apply x, autA04_apply] <;> rfl

private theorem actCocycle_a04Cocycle_eq_iff (α₁ α₂ β₁ β₂ : ℂ) (φ : A04 ≃ₙₐ[ℂ] A04) :
    actCocycle (a04Cocycle α₁ α₂) φ = a04Cocycle β₁ β₂ ↔
      a04Cocycle α₁ α₂ (φ CommAssoc4Vec.e₁) (φ CommAssoc4Vec.e₄) = φ ⟨0, 0, β₁, β₂⟩ := by
  have hmem : actCocycle (a04Cocycle α₁ α₂) φ ∈ poissonTwoCocycles ℂ A04 :=
    actCocycle_mem_poissonTwoCocycles (isPoissonCocycle_a04Cocycle α₁ α₂) φ
  obtain ⟨γ₁, γ₂, hγ⟩ := (mem_poissonTwoCocycles_a04_iff _).mp hmem
  constructor
  · intro h
    have h14 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₄)
    simpa [actCocycle_apply] using h14
  · intro h14
    rw [hγ]
    have hγ14 : a04Cocycle γ₁ γ₂ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = ⟨0, 0, β₁, β₂⟩ := by
      rw [← hγ, actCocycle_apply, h14, φ.symm_apply_apply]
    rw [show γ₁ = β₁ by simpa using congrArg CommAssoc4Vec.x₃ hγ14,
        show γ₂ = β₂ by simpa using congrArg CommAssoc4Vec.x₄ hγ14]

private theorem exists_a04_cases {m : PoissonModel4} (hm : m.baseIndex = 3) :
    m = .p4_21 ∨ m = .p4_22 ∨ m = .p4_23 := by
  cases m <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr rfl) | cases hm

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{04}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 3` ($\mathcal{P}_{4,21}, \mathcal{P}_{4,22}, \mathcal{P}_{4,23}$). -/
theorem exists_poissonModel4_equiv_of_base_a04 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A04) :
    ∃ m : PoissonModel4, m.baseIndex = 3 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a04_iff θ.1).mp θ.2
  by_cases h₂ : α₂ = 0
  · by_cases h₁ : α₁ = 0
    · have heq : P ≃ₚₐ[ℂ] P4_21 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_21) (NonUnitalAlgEquiv.refl ℂ A04)
          (by rw [actCocycle_refl, hθ, h₁, h₂, cocycleP4_21_val]; ext x y <;> simp)).symm
      exact ⟨.p4_21, rfl, ⟨heq⟩⟩
    · let φ := autA04 1 0 0 0 0 α₁⁻¹ one_ne_zero (inv_ne_zero h₁)
      have hc : cocycleP4_23.1 = a04Cocycle 1 0 := by
        rw [cocycleP4_23_val]; ext x y <;> simp [a04Cocycle_apply]
      have heq : P ≃ₚₐ[ℂ] P4_23 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_23) φ (by
          rw [hθ, h₂, hc, actCocycle_a04Cocycle_eq_iff]
          ext <;> simp [φ, inv_mul_cancel₀ h₁])).symm
      exact ⟨.p4_23, rfl, ⟨heq⟩⟩
  · let φ := autA04 α₂⁻¹ 0 0 (α₁ * α₂⁻¹) 0 1 (inv_ne_zero h₂) one_ne_zero
    have hc : cocycleP4_22.1 = a04Cocycle 0 1 := by
      rw [cocycleP4_22_val]; ext x y <;> simp [a04Cocycle_apply]
    have heq : P ≃ₚₐ[ℂ] P4_22 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_22) φ (by
        rw [hθ, hc, actCocycle_a04Cocycle_eq_iff]
        ext <;> simp [φ, inv_mul_cancel₀ h₂, mul_comm])).symm
    exact ⟨.p4_22, rfl, ⟨heq⟩⟩

/-- Pairwise non-isomorphism theorem across all models over $\mathcal{A}_{04}$
($\mathcal{P}_{4,21}, \mathcal{P}_{4,22}, \mathcal{P}_{4,23}$). -/
theorem poissonModel4_equiv_iff_of_base_a04 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 3) (h₂ : m₂.baseIndex = 3) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have rel : ∀ {α₁ α₂ β₁ β₂ : ℂ} (φ : A04 ≃ₙₐ[ℂ] A04),
      actCocycle (a04Cocycle α₁ α₂) φ = a04Cocycle β₁ β₂ →
      (α₂ = 0 ↔ β₂ = 0) ∧ ((α₁ = 0 ∧ α₂ = 0) ↔ (β₁ = 0 ∧ β₂ = 0)) := by
    intro α₁ α₂ β₁ β₂ φ hact
    obtain ⟨a₁₁, a₂₁, a₃₁, a₃₄, a₄₁, a₄₄, ha₁₁, ha₄₄, rfl⟩ := exists_autA04_eq φ
    rw [actCocycle_a04Cocycle_eq_iff] at hact
    have hx4 : a₁₁ * a₄₄ * α₂ = a₄₄ * β₂ := by simpa using congrArg CommAssoc4Vec.x₄ hact
    have hx3 : a₁₁ * a₄₄ * α₁ = a₁₁ ^ 3 * β₁ + a₃₄ * β₂ := by
      simpa using congrArg CommAssoc4Vec.x₃ hact
    have hb2 : β₂ = a₁₁ * α₂ := mul_left_cancel₀ ha₄₄ (by linear_combination -hx4)
    have h2_iff : α₂ = 0 ↔ β₂ = 0 := by
      rw [hb2]; exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_left ha₁₁⟩
    refine ⟨h2_iff, ?_⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      have hb20 : β₂ = 0 := h2_iff.mp rfl
      have h0 : a₁₁ ^ 3 * β₁ = 0 := by linear_combination -hx3 - a₃₄ * hb20
      exact ⟨(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 ha₁₁), hb20⟩
    · rintro ⟨rfl, rfl⟩
      have ha20 : α₂ = 0 := h2_iff.mpr rfl
      have h0 : (a₁₁ * a₄₄) * α₁ = 0 := by linear_combination hx3
      exact ⟨(mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha₁₁ ha₄₄), ha20⟩
  have c21 : cocycleP4_21.1 = a04Cocycle 0 0 := by rw [cocycleP4_21_val]; ext x y <;> simp
  have c22 : cocycleP4_22.1 = a04Cocycle 0 1 := by
    rw [cocycleP4_22_val]; ext x y <;> simp [a04Cocycle_apply]
  have c23 : cocycleP4_23.1 = a04Cocycle 1 0 := by
    rw [cocycleP4_23_val]; ext x y <;> simp [a04Cocycle_apply]
  have not_21_22 : ¬ Nonempty (P4_21 ≃ₚₐ[ℂ] P4_22) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c21, c22] at hφ; exact (one_ne_zero (α := ℂ)) ((rel φ hφ).1.mp rfl)
  have not_21_23 : ¬ Nonempty (P4_21 ≃ₚₐ[ℂ] P4_23) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c21, c23] at hφ; exact (one_ne_zero (α := ℂ)) ((rel φ hφ).2.mp ⟨rfl, rfl⟩).1
  have not_22_23 : ¬ Nonempty (P4_22 ≃ₚₐ[ℂ] P4_23) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c22, c23] at hφ; exact (one_ne_zero (α := ℂ)) ((rel φ hφ).1.mpr rfl)
  constructor
  · intro heqv
    rcases exists_a04_cases h₁ with rfl | rfl | rfl <;>
      rcases exists_a04_cases h₂ with rfl | rfl | rfl
    · rfl
    · exact absurd heqv not_21_22
    · exact absurd heqv not_21_23
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ not_21_22
    · rfl
    · exact absurd heqv not_22_23
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ not_21_23
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ not_22_23
    · rfl
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

/-! ### 2. Branch $\mathcal{A}_{05}$ via $\mathcal{A}_{05}'$ ($e_1^2 = e_3, e_2^2 = e_4$):
$\mathcal{P}_{4,24}$–$\mathcal{P}_{4,25}^\alpha$ -/

/-- Two-parameter skew-symmetric bilinear map on $\mathcal{A}_{05}'$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{1,2}, \alpha_2 \Delta_{1,2})$. -/
def a05PrimeCocycle (α₁ α₂ : ℂ) : A05Prime →ₗ[ℂ] A05Prime →ₗ[ℂ] A05Prime :=
  vec4SkewBilin .a05Prime ⟨0, 0, α₁, α₂⟩ 0 0 0 0 0

theorem a05PrimeCocycle_apply (α₁ α₂ : ℂ) (x y : A05Prime) :
    a05PrimeCocycle α₁ α₂ x y =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) • (⟨0, 0, α₁, α₂⟩ : A05Prime) := by
  change vec4SkewBilin .a05Prime ⟨0, 0, α₁, α₂⟩ 0 0 0 0 0 x y = _
  rw [vec4SkewBilin_apply]; simp only [smul_zero, add_zero]

@[simp] theorem a05PrimeCocycle_self (α₁ α₂ : ℂ) (x : A05Prime) :
    a05PrimeCocycle α₁ α₂ x x = 0 :=
  vec4SkewBilin_self .a05Prime ⟨0, 0, α₁, α₂⟩ 0 0 0 0 0 x
@[simp] theorem a05PrimeCocycle_e₁_e₂ (α₁ α₂ : ℂ) :
    a05PrimeCocycle α₁ α₂ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨0, 0, α₁, α₂⟩ := by
  ext <;> simp [a05PrimeCocycle_apply]
@[simp] theorem a05PrimeCocycle_x₁ (α₁ α₂ : ℂ) (x y : A05Prime) :
    (a05PrimeCocycle α₁ α₂ x y).x₁ = 0 := by rw [a05PrimeCocycle_apply]; simp
@[simp] theorem a05PrimeCocycle_x₂ (α₁ α₂ : ℂ) (x y : A05Prime) :
    (a05PrimeCocycle α₁ α₂ x y).x₂ = 0 := by rw [a05PrimeCocycle_apply]; simp
@[simp] theorem a05PrimeCocycle_x₃ (α₁ α₂ : ℂ) (x y : A05Prime) :
    (a05PrimeCocycle α₁ α₂ x y).x₃ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₁ := by
  rw [a05PrimeCocycle_apply]; simp
@[simp] theorem a05PrimeCocycle_x₄ (α₁ α₂ : ℂ) (x y : A05Prime) :
    (a05PrimeCocycle α₁ α₂ x y).x₄ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₂ := by
  rw [a05PrimeCocycle_apply]; simp

/-- Every `a05PrimeCocycle α₁ α₂` is a Poisson $2$-cocycle on $\mathcal{A}_{05}'$. -/
theorem isPoissonCocycle_a05PrimeCocycle (α₁ α₂ : ℂ) :
    IsPoissonCocycle ℂ (a05PrimeCocycle α₁ α₂) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a05Prime ⟨0, 0, α₁, α₂⟩ 0 0 0 0 0)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp [vec4SkewBilin_right_e₃]) (by ext <;> simp [vec4SkewBilin_right_e₄])
    (by ext <;> simp) (by ext <;> simp)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{05}', \mathcal{A}_{05}')$: every Poisson
$2$-cocycle on $\mathcal{A}_{05}'$ has the form `a05PrimeCocycle α₁ α₂`. -/
theorem mem_poissonTwoCocycles_a05Prime_iff (θ : A05Prime →ₗ[ℂ] A05Prime →ₗ[ℂ] A05Prime) :
    θ ∈ poissonTwoCocycles ℂ A05Prime ↔ ∃ α₁ α₂ : ℂ, θ = a05PrimeCocycle α₁ α₂ := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have hann : ∀ u z : A05Prime, u.x₁ = 0 → u.x₂ = 0 →
        (θ u z).x₁ = 0 ∧ (θ u z).x₂ = 0 := fun u z hu1 hu2 ↦ by
      have hl1 := hθ.leibniz_eq CommAssoc4Vec.e₁ u z
      have hl2 := hθ.leibniz_eq CommAssoc4Vec.e₂ u z
      have hm1 : (CommAssoc4Vec.e₁ : A05Prime) * u = 0 := by ext <;> simp [hu1]
      have hm2 : (CommAssoc4Vec.e₂ : A05Prime) * u = 0 := by ext <;> simp [hu2]
      have hn1 : θ CommAssoc4Vec.e₁ z * u = 0 := by ext <;> simp [hu1, hu2]
      have hn2 : θ CommAssoc4Vec.e₂ z * u = 0 := by ext <;> simp [hu1, hu2]
      rw [hm1, map_zero, LinearMap.zero_apply, hn1, zero_add] at hl1
      rw [hm2, map_zero, LinearMap.zero_apply, hn2, zero_add] at hl2
      exact ⟨by simpa using (congrArg CommAssoc4Vec.x₃ hl1).symm,
             by simpa using (congrArg CommAssoc4Vec.x₄ hl2).symm⟩
    have hb12_x12 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁ = 0 ∧
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₂ = 0 := by
      have hm : (CommAssoc4Vec.e₁ : A05Prime) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      have hl1 := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁
      have hl2 := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ CommAssoc4Vec.e₂
      rw [hm, map_zero, LinearMap.zero_apply, hθ.map_self, zero_mul, zero_add] at hl1
      rw [hm, map_zero, LinearMap.zero_apply, hθ.map_self, mul_zero, add_zero] at hl2
      have h21 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁).x₁ = 0 := by
        simpa using (congrArg CommAssoc4Vec.x₃ hl1).symm
      exact ⟨by rw [hθ.skew]; simp [h21], by simpa using (congrArg CommAssoc4Vec.x₄ hl2).symm⟩
    have he₁_x1 : ∀ z : A05Prime, (θ CommAssoc4Vec.e₁ z).x₁ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      have h31 := (hann CommAssoc4Vec.e₃ CommAssoc4Vec.e₁ rfl rfl).1
      have h41 := (hann CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ rfl rfl).1
      have h13 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₁ = 0 := by rw [hθ.skew]; simp [h31]
      have h14 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₁ = 0 := by rw [hθ.skew]; simp [h41]
      simp [map_add, map_smul, hθ.map_self, hb12_x12.1, h13, h14]
    have he₂_x2 : ∀ z : A05Prime, (θ CommAssoc4Vec.e₂ z).x₂ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      have h32 := (hann CommAssoc4Vec.e₃ CommAssoc4Vec.e₂ rfl rfl).2
      have h42 := (hann CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ rfl rfl).2
      have h21 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁).x₂ = 0 := by rw [hθ.skew]; simp [hb12_x12.2]
      have h23 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂ = 0 := by rw [hθ.skew]; simp [h32]
      have h24 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₂ = 0 := by rw [hθ.skew]; simp [h42]
      simp [map_add, map_smul, hθ.map_self, h21, h23, h24]
    have he₃_zero : ∀ z : A05Prime, θ CommAssoc4Vec.e₃ z = 0 := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₁ : A05Prime) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₃ := by
        ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rw [hsq] at hl; rw [hl]; ext <;> simp [he₁_x1 z]
    have he₄_zero : ∀ z : A05Prime, θ CommAssoc4Vec.e₄ z = 0 := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₂ : A05Prime) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₄ := by
        ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ z
      rw [hsq] at hl; rw [hl]; ext <;> simp [he₂_x2 z]
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = 0 := by rw [hθ.skew, he₃_zero, neg_zero]
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, he₄_zero, neg_zero]
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = 0 := by rw [hθ.skew, he₃_zero, neg_zero]
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, he₄_zero, neg_zero]
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ =
        ⟨0, 0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₃,
               (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₄⟩ := by
      ext <;> simp [hb12_x12.1, hb12_x12.2]
    refine ⟨(θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₃,
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [hb12, hb13, hb14, hb23, hb24, he₃_zero]; rfl
  · rintro ⟨α₁, α₂, rfl⟩; exact isPoissonCocycle_a05PrimeCocycle α₁ α₂

/-- Diagonal-branch ($\epsilon = 1$) algebra automorphism of $\mathcal{A}_{05}'$. -/
noncomputable def autA05PrimeDiag (a₁₁ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) : A05Prime ≃ₙₐ[ℂ] A05Prime :=
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨a₁₁ * x.x₁, a₂₂ * x.x₂, a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₁₁ ^ 2 * x.x₃,
      a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₂₂ ^ 2 * x.x₄⟩)
    (fun y ↦ let x₁ := a₁₁⁻¹ * y.x₁; let x₂ := a₂₂⁻¹ * y.x₂
      ⟨x₁, x₂, (a₁₁ ^ 2)⁻¹ * (y.x₃ - a₃₁ * x₁ - a₃₂ * x₂),
       (a₂₂ ^ 2)⁻¹ * (y.x₄ - a₄₁ * x₁ - a₄₂ * x₂)⟩)
    (fun x ↦ by
      ext <;> simp only [inv_mul_cancel_left₀ ha₁₁, inv_mul_cancel_left₀ ha₂₂]
      · rw [show a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₁₁ ^ 2 * x.x₃ - a₃₁ * x.x₁ - a₃₂ * x.x₂ =
          a₁₁ ^ 2 * x.x₃ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₁₁)]
      · rw [show a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₂₂ ^ 2 * x.x₄ - a₄₁ * x.x₁ - a₄₂ * x.x₂ =
          a₂₂ ^ 2 * x.x₄ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₂₂)])
    (fun y ↦ by
      ext <;> dsimp only
      · exact mul_inv_cancel_left₀ ha₁₁ y.x₁
      · exact mul_inv_cancel_left₀ ha₂₂ y.x₂
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₁₁)]; ring
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₂₂)]; ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)

/-- Swapped-branch ($\epsilon = 0$) algebra automorphism of $\mathcal{A}_{05}'$. -/
noncomputable def autA05PrimeSwap (a₁₂ a₂₁ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ)
    (ha₁₂ : a₁₂ ≠ 0) (ha₂₁ : a₂₁ ≠ 0) : A05Prime ≃ₙₐ[ℂ] A05Prime :=
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨a₁₂ * x.x₂, a₂₁ * x.x₁, a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₁₂ ^ 2 * x.x₄,
      a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₂₁ ^ 2 * x.x₃⟩)
    (fun y ↦ let x₁ := a₂₁⁻¹ * y.x₂; let x₂ := a₁₂⁻¹ * y.x₁
      ⟨x₁, x₂, (a₂₁ ^ 2)⁻¹ * (y.x₄ - a₄₁ * x₁ - a₄₂ * x₂),
       (a₁₂ ^ 2)⁻¹ * (y.x₃ - a₃₁ * x₁ - a₃₂ * x₂)⟩)
    (fun x ↦ by
      ext <;> simp only [inv_mul_cancel_left₀ ha₂₁, inv_mul_cancel_left₀ ha₁₂]
      · rw [show a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₂₁ ^ 2 * x.x₃ - a₄₁ * x.x₁ - a₄₂ * x.x₂ =
          a₂₁ ^ 2 * x.x₃ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₂₁)]
      · rw [show a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₁₂ ^ 2 * x.x₄ - a₃₁ * x.x₁ - a₃₂ * x.x₂ =
          a₁₂ ^ 2 * x.x₄ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₁₂)])
    (fun y ↦ by
      ext <;> dsimp only
      · exact mul_inv_cancel_left₀ ha₁₂ y.x₁
      · exact mul_inv_cancel_left₀ ha₂₁ y.x₂
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₁₂)]; ring
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₂₁)]; ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)

/-- Complete characterization of $\mathrm{Aut}(\mathcal{A}_{05}')$ into diagonal ($\epsilon = 1$)
and swapped ($\epsilon = 0$) branches. -/
theorem exists_autA05Prime_eq (φ : A05Prime ≃ₙₐ[ℂ] A05Prime) :
    (∃ (a₁₁ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ) (ha₁₁ : a₁₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0),
      φ = autA05PrimeDiag a₁₁ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ ha₁₁ ha₂₂) ∨
    (∃ (a₁₂ a₂₁ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ) (ha₁₂ : a₁₂ ≠ 0) (ha₂₁ : a₂₁ ≠ 0),
      φ = autA05PrimeSwap a₁₂ a₂₁ a₃₁ a₃₂ a₄₁ a₄₂ ha₁₂ ha₂₁) := by
  let a₁₁ := (φ CommAssoc4Vec.e₁).x₁; let a₂₁ := (φ CommAssoc4Vec.e₁).x₂
  let a₃₁ := (φ CommAssoc4Vec.e₁).x₃; let a₄₁ := (φ CommAssoc4Vec.e₁).x₄
  let a₁₂ := (φ CommAssoc4Vec.e₂).x₁; let a₂₂ := (φ CommAssoc4Vec.e₂).x₂
  let a₃₂ := (φ CommAssoc4Vec.e₂).x₃; let a₄₂ := (φ CommAssoc4Vec.e₂).x₄
  have he₁_full : φ CommAssoc4Vec.e₁ = ⟨a₁₁, a₂₁, a₃₁, a₄₁⟩ := by ext <;> rfl
  have he₂_full : φ CommAssoc4Vec.e₂ = ⟨a₁₂, a₂₂, a₃₂, a₄₂⟩ := by ext <;> rfl
  have he₃ : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₁₁ ^ 2, a₂₁ ^ 2⟩ := by
    have hsq : (CommAssoc4Vec.e₁ : A05Prime) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₃ := by
      ext <;> simp
    rw [← hsq, map_mul]; ext <;> simp [a₁₁, a₂₁, sq]
  have he₄ : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₁₂ ^ 2, a₂₂ ^ 2⟩ := by
    have hsq : (CommAssoc4Vec.e₂ : A05Prime) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₄ := by
      ext <;> simp
    rw [← hsq, map_mul]; ext <;> simp [a₁₂, a₂₂, sq]
  have he₁₂ : φ CommAssoc4Vec.e₁ * φ CommAssoc4Vec.e₂ = 0 := by
    have h0 : (CommAssoc4Vec.e₁ : A05Prime) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
    rw [← map_mul, h0, map_zero]
  have hp1 : a₁₁ * a₁₂ = 0 := by simpa [a₁₁, a₁₂] using congrArg CommAssoc4Vec.x₃ he₁₂
  have hp2 : a₂₁ * a₂₂ = 0 := by simpa [a₂₁, a₂₂] using congrArg CommAssoc4Vec.x₄ he₁₂
  have he₃_ne : φ CommAssoc4Vec.e₃ ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg CommAssoc4Vec.x₃ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp h0))
  have he₄_ne : φ CommAssoc4Vec.e₄ ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp h0))
  by_cases ha₁₁ : a₁₁ = 0
  · right
    have ha₂₁ : a₂₁ ≠ 0 := fun h0 ↦ he₃_ne (by rw [he₃, ha₁₁, h0]; ext <;> simp)
    have ha₂₂ : a₂₂ = 0 := (mul_eq_zero.mp hp2).resolve_left ha₂₁
    have ha₁₂ : a₁₂ ≠ 0 := fun h0 ↦ he₄_ne (by rw [he₄, h0, ha₂₂]; ext <;> simp)
    refine ⟨a₁₂, a₂₁, a₃₁, a₃₂, a₄₁, a₄₂, ha₁₂, ha₂₁, ?_⟩
    ext x <;> (conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]) <;>
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        he₁_full, he₂_full, he₃, he₄] <;>
      simp [autA05PrimeSwap, ha₁₁, ha₂₂] <;> ring
  · left
    have ha₁₂ : a₁₂ = 0 := (mul_eq_zero.mp hp1).resolve_left ha₁₁
    have ha₂₂ : a₂₂ ≠ 0 := fun h0 ↦ he₄_ne (by rw [he₄, ha₁₂, h0]; ext <;> simp)
    have ha₂₁ : a₂₁ = 0 := (mul_eq_zero.mp hp2).resolve_right ha₂₂
    refine ⟨a₁₁, a₂₂, a₃₁, a₃₂, a₄₁, a₄₂, ha₁₁, ha₂₂, ?_⟩
    ext x <;> (conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]) <;>
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        he₁_full, he₂_full, he₃, he₄] <;>
      simp [autA05PrimeDiag, ha₁₂, ha₂₁] <;> ring

private theorem actCocycle_a05PrimeCocycle_eq_iff (α₁ α₂ β₁ β₂ : ℂ)
    (φ : A05Prime ≃ₙₐ[ℂ] A05Prime) :
    actCocycle (a05PrimeCocycle α₁ α₂) φ = a05PrimeCocycle β₁ β₂ ↔
      a05PrimeCocycle α₁ α₂ (φ CommAssoc4Vec.e₁) (φ CommAssoc4Vec.e₂) = φ ⟨0, 0, β₁, β₂⟩ := by
  have hmem : actCocycle (a05PrimeCocycle α₁ α₂) φ ∈ poissonTwoCocycles ℂ A05Prime :=
    actCocycle_mem_poissonTwoCocycles (isPoissonCocycle_a05PrimeCocycle α₁ α₂) φ
  obtain ⟨γ₁, γ₂, hγ⟩ := (mem_poissonTwoCocycles_a05Prime_iff _).mp hmem
  constructor
  · intro h
    have h12 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₂)
    simpa [actCocycle_apply] using h12
  · intro h12
    rw [hγ]
    have hγ12 : a05PrimeCocycle γ₁ γ₂ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨0, 0, β₁, β₂⟩ := by
      rw [← hγ, actCocycle_apply, h12, φ.symm_apply_apply]
    rw [show γ₁ = β₁ by simpa using congrArg CommAssoc4Vec.x₃ hγ12,
        show γ₂ = β₂ by simpa using congrArg CommAssoc4Vec.x₄ hγ12]

private theorem actCocycle_a05PrimeCocycle_mul_invariant {α₁ α₂ β₁ β₂ : ℂ}
    {φ : A05Prime ≃ₙₐ[ℂ] A05Prime}
    (h : actCocycle (a05PrimeCocycle α₁ α₂) φ = a05PrimeCocycle β₁ β₂) :
    β₁ * β₂ = α₁ * α₂ := by
  rw [actCocycle_a05PrimeCocycle_eq_iff] at h
  rcases exists_autA05Prime_eq φ with
    ⟨a₁₁, a₂₂, a₃₁, a₃₂, a₄₁, a₄₂, ha₁₁, ha₂₂, rfl⟩ |
    ⟨a₁₂, a₂₁, a₃₁, a₃₂, a₄₁, a₄₂, ha₁₂, ha₂₁, rfl⟩
  · have hx3 : a₁₁ * a₂₂ * α₁ = a₁₁ ^ 2 * β₁ := by
      simpa [autA05PrimeDiag] using congrArg CommAssoc4Vec.x₃ h
    have hx4 : a₁₁ * a₂₂ * α₂ = a₂₂ ^ 2 * β₂ := by
      simpa [autA05PrimeDiag] using congrArg CommAssoc4Vec.x₄ h
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha₁₁) (pow_ne_zero 2 ha₂₂))
    linear_combination -(a₁₁ * a₂₂ * α₂) * hx3 - (a₁₁ ^ 2 * β₁) * hx4
  · have hx3 : -(a₂₁ * a₁₂) * α₁ = a₁₂ ^ 2 * β₂ := by
      simpa [autA05PrimeSwap] using congrArg CommAssoc4Vec.x₃ h
    have hx4 : -(a₂₁ * a₁₂) * α₂ = a₂₁ ^ 2 * β₁ := by
      simpa [autA05PrimeSwap] using congrArg CommAssoc4Vec.x₄ h
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha₁₂) (pow_ne_zero 2 ha₂₁))
    linear_combination -(a₂₁ ^ 2 * β₁) * hx3 + (a₁₂ * a₂₁ * α₁) * hx4

private theorem exists_a05_cases {m : PoissonModel4} (hm : m.baseIndex = 4) :
    m = .p4_24 ∨ ∃ α : ℂ, m = .p4_25 α := by
  cases m <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩ | cases hm

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{05}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 4` ($\mathcal{P}_{4,24}, \mathcal{P}_{4,25}^\alpha$). -/
theorem exists_poissonModel4_equiv_of_base_a05 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A05) :
    ∃ m : PoissonModel4, m.baseIndex = 4 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ :=
    exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv (e.trans a05EquivA05Prime)
  obtain ⟨α₁, α₂, hθ⟩ := (mem_poissonTwoCocycles_a05Prime_iff θ.1).mp θ.2
  by_cases h₁ : α₁ = 0
  · by_cases h₂ : α₂ = 0
    · have heq : P ≃ₚₐ[ℂ] P4_24 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_24)
          (NonUnitalAlgEquiv.refl ℂ A05Prime)
          (by rw [actCocycle_refl, hθ, h₁, h₂, cocycleP4_24_val]; ext x y <;> simp)).symm
      exact ⟨.p4_24, rfl, ⟨heq⟩⟩
    · let φ := autA05PrimeSwap 1 (-α₂) 0 0 0 0 one_ne_zero (neg_ne_zero.mpr h₂)
      have hc : (cocycleP4_25 0).1 = a05PrimeCocycle 1 0 := by
        rw [cocycleP4_25_val]; ext x y <;> simp [a05PrimeCocycle_apply]
      have heq : P ≃ₚₐ[ℂ] P4_25 0 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_25 0) φ (by
          rw [hθ, h₁, hc, actCocycle_a05PrimeCocycle_eq_iff]
          ext <;> simp [φ, autA05PrimeSwap]; ring)).symm
      exact ⟨.p4_25 0, rfl, ⟨heq⟩⟩
  · let φ := autA05PrimeDiag α₁ 1 0 0 0 0 h₁ one_ne_zero
    have hc : (cocycleP4_25 (α₁ * α₂)).1 = a05PrimeCocycle 1 (α₁ * α₂) := by
      rw [cocycleP4_25_val]; ext x y <;> simp [a05PrimeCocycle_apply]
    have heq : P ≃ₚₐ[ℂ] P4_25 (α₁ * α₂) := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_25 (α₁ * α₂)) φ (by
        rw [hθ, hc, actCocycle_a05PrimeCocycle_eq_iff]
        ext <;> simp [φ, autA05PrimeDiag]; ring)).symm
    exact ⟨.p4_25 (α₁ * α₂), rfl, ⟨heq⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,25}^\alpha$:
$\mathcal{P}_{4,25}^\alpha \cong \mathcal{P}_{4,25}^\beta$ if and only if $\alpha = \beta$. -/
theorem p4_25_equiv_iff (α β : ℂ) :
    Nonempty (P4_25 α ≃ₚₐ[ℂ] P4_25 β) ↔ α = β := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hc : ∀ γ : ℂ, (cocycleP4_25 γ).1 = a05PrimeCocycle 1 γ := fun γ ↦ by
    rw [cocycleP4_25_val]; ext x y <;> simp [a05PrimeCocycle_apply]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [hc α, hc β] at hφ
    simpa using (actCocycle_a05PrimeCocycle_mul_invariant hφ).symm
  · rintro rfl; exact ⟨NonUnitalAlgEquiv.refl ℂ A05Prime, actCocycle_refl _⟩

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{05}$ ($\mathcal{P}_{4,24}, \mathcal{P}_{4,25}^\alpha$). -/
theorem poissonModel4_equiv_iff_of_base_a05 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 4) (h₂ : m₂.baseIndex = 4) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have not_24_25 : ∀ α : ℂ, ¬ Nonempty (P4_24 ≃ₚₐ[ℂ] P4_25 α) := fun α h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [cocycleP4_24_val, zero_actCocycle, cocycleP4_25_val] at hφ
    have h12 := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₂
    exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₃ h12).symm)
  constructor
  · intro heqv
    rcases exists_a05_cases h₁ with rfl | ⟨α, rfl⟩ <;>
      rcases exists_a05_cases h₂ with rfl | ⟨β, rfl⟩
    · rfl
    · exact absurd heqv (not_24_25 β)
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ (not_24_25 α)
    · exact congrArg PoissonModel4.p4_25 ((p4_25_equiv_iff α β).mp heqv)
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

/-! ### 3. Branch $\mathcal{A}_{06}$ ($e_1 \cdot e_2 = e_4, e_2^2 = e_3$):
$\mathcal{P}_{4,26}$–$\mathcal{P}_{4,28}^\alpha$ -/

/-- Three-parameter skew-symmetric bilinear map on $\mathcal{A}_{06}$ corresponding to
$\theta = (\alpha_1 \Delta_{1,2}, 0, \alpha_2 \Delta_{1,2},
\alpha_3 \Delta_{1,2} + 2\alpha_1 \Delta_{1,3} - \alpha_1 \Delta_{2,4})$. -/
def a06Cocycle (α₁ α₂ α₃ : ℂ) : A06 →ₗ[ℂ] A06 →ₗ[ℂ] A06 :=
  vec4SkewBilin .a06 ⟨α₁, 0, α₂, α₃⟩ ⟨0, 0, 0, 2 * α₁⟩ 0 0 ⟨0, 0, 0, -α₁⟩ 0

@[simp] theorem a06Cocycle_self (α₁ α₂ α₃ : ℂ) (x : A06) : a06Cocycle α₁ α₂ α₃ x x = 0 :=
  vec4SkewBilin_self .a06 _ _ _ _ _ _ x
@[simp] theorem a06Cocycle_e₁_e₂ (α₁ α₂ α₃ : ℂ) :
    a06Cocycle α₁ α₂ α₃ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨α₁, 0, α₂, α₃⟩ := by
  change vec4SkewBilin .a06 _ _ _ _ _ _ _ _ = _; simp
@[simp] theorem a06Cocycle_x₁ (α₁ α₂ α₃ : ℂ) (x y : A06) :
    (a06Cocycle α₁ α₂ α₃ x y).x₁ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₁ := by
  change (vec4SkewBilin .a06 _ _ _ _ _ _ x y).x₁ = _; simp
@[simp] theorem a06Cocycle_x₂ (α₁ α₂ α₃ : ℂ) (x y : A06) :
    (a06Cocycle α₁ α₂ α₃ x y).x₂ = 0 := by change (vec4SkewBilin .a06 _ _ _ _ _ _ x y).x₂ = _; simp
@[simp] theorem a06Cocycle_x₃ (α₁ α₂ α₃ : ℂ) (x y : A06) :
    (a06Cocycle α₁ α₂ α₃ x y).x₃ = (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₂ := by
  change (vec4SkewBilin .a06 _ _ _ _ _ _ x y).x₃ = _; simp
@[simp] theorem a06Cocycle_x₄ (α₁ α₂ α₃ : ℂ) (x y : A06) :
    (a06Cocycle α₁ α₂ α₃ x y).x₄ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₃ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * (2 * α₁) -
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₁ := by
  change (vec4SkewBilin .a06 _ _ _ _ _ _ x y).x₄ = _; simp; ring

/-- Every `a06Cocycle α₁ α₂ α₃` is a Poisson $2$-cocycle on $\mathcal{A}_{06}$. -/
theorem isPoissonCocycle_a06Cocycle (α₁ α₂ α₃ : ℂ) :
    IsPoissonCocycle ℂ (a06Cocycle α₁ α₂ α₃) := by
  change IsPoissonCocycle ℂ
    (vec4SkewBilin .a06 ⟨α₁, 0, α₂, α₃⟩ ⟨0, 0, 0, 2 * α₁⟩ 0 0 ⟨0, 0, 0, -α₁⟩ 0)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp [vec4SkewBilin_right_e₂, vec4SkewBilin_right_e₃]; ring)
    (by ext <;> simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₄])
    (by ext <;> simp [vec4SkewBilin_right_e₄])
    (by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁]; ring)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂]; ring)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{06}, \mathcal{A}_{06})$: every Poisson
$2$-cocycle on $\mathcal{A}_{06}$ has the form `a06Cocycle α₁ α₂ α₃`. -/
theorem mem_poissonTwoCocycles_a06_iff (θ : A06 →ₗ[ℂ] A06 →ₗ[ℂ] A06) :
    θ ∈ poissonTwoCocycles ℂ A06 ↔ ∃ α₁ α₂ α₃ : ℂ, θ = a06Cocycle α₁ α₂ α₃ := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have hann : ∀ u z : A06, u.x₁ = 0 → u.x₂ = 0 →
        (θ u z).x₁ = 0 ∧ (θ u z).x₂ = 0 := fun u z hu1 hu2 ↦ by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ u z
      have hm1 : (CommAssoc4Vec.e₂ : A06) * u = 0 := by ext <;> simp [hu1, hu2]
      have hm2 : θ CommAssoc4Vec.e₂ z * u = 0 := by ext <;> simp [hu1, hu2]
      rw [hm1, map_zero, LinearMap.zero_apply, hm2, zero_add] at hl
      exact ⟨by simpa using (congrArg CommAssoc4Vec.x₄ hl).symm,
             by simpa using (congrArg CommAssoc4Vec.x₃ hl).symm⟩
    have he₁_x2 : ∀ z : A06, (θ CommAssoc4Vec.e₁ z).x₂ = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₁ : A06) * CommAssoc4Vec.e₁ = 0 := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      have hx4 : 2 * (θ CommAssoc4Vec.e₁ z).x₂ = 0 := by
        have raw := congrArg CommAssoc4Vec.x₄ hl
        simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a06, CommAssoc4Vec.zero_x₄,
          CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂] at raw
        linear_combination -raw
      exact (mul_eq_zero.mp hx4).resolve_left two_ne_zero
    have he₂_x2 : ∀ z : A06, (θ CommAssoc4Vec.e₂ z).x₂ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      have h21 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁).x₂ = 0 := by
        rw [hθ.skew]; simp [he₁_x2 CommAssoc4Vec.e₂]
      have h22 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ = 0 := hθ.map_self _
      have h23 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃).x₂ = 0 := by
        rw [hθ.skew]; simp [(hann CommAssoc4Vec.e₃ CommAssoc4Vec.e₂ rfl rfl).2]
      have h24 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₂ = 0 := by
        rw [hθ.skew]; simp [(hann CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ rfl rfl).2]
      simp [map_add, map_smul, h21, h22, h23, h24]
    have he₃_eq : ∀ z : A06,
        θ CommAssoc4Vec.e₃ z = ⟨0, 0, 0, 2 * (θ CommAssoc4Vec.e₂ z).x₁⟩ := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₂ : A06) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ z
      rw [hsq] at hl; rw [hl]; ext <;> simp [he₂_x2 z]; ring
    have he₄_eq : ∀ z : A06,
        θ CommAssoc4Vec.e₄ z = ⟨0, 0, 0, (θ CommAssoc4Vec.e₁ z).x₁⟩ := fun z ↦ by
      have hm : (CommAssoc4Vec.e₁ : A06) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₄ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ z
      rw [hm] at hl; rw [hl]; ext <;> simp [he₁_x2 z, he₂_x2 z]
    let α₁ := (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁
    let α₂ := (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₃
    let α₃ := (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₄
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨α₁, 0, α₂, α₃⟩ := by
      ext <;> simp [α₁, α₂, α₃, he₁_x2 CommAssoc4Vec.e₂]
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = ⟨0, 0, 0, 2 * α₁⟩ := by
      rw [hθ.skew, he₃_eq, hθ.skew CommAssoc4Vec.e₂ CommAssoc4Vec.e₁]; ext <;> simp [α₁]
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = 0 := by
      rw [hθ.skew, he₄_eq, hθ.map_self]; ext <;> simp
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = 0 := by
      rw [hθ.skew, he₃_eq, hθ.map_self]; ext <;> simp
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, 0, -α₁⟩ := by
      rw [hθ.skew, he₄_eq]; ext <;> simp [α₁]
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
      rw [he₃_eq]; have h24 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₁ = 0 := by rw [hb24]
      ext <;> simp [h24]
    refine ⟨α₁, α₂, α₃, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [hb12, hb13, hb14, hb23, hb24, hb34]; rfl
  · rintro ⟨α₁, α₂, α₃, rfl⟩; exact isPoissonCocycle_a06Cocycle α₁ α₂ α₃

private def autA06ToFun (a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ) (x : A06) : A06 :=
  ⟨a₁₁ * x.x₁ + a₁₂ * x.x₂, a₂₂ * x.x₂,
   a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃,
   a₄₁ * x.x₁ + a₄₂ * x.x₂ + 2 * a₁₂ * a₂₂ * x.x₃ + a₁₁ * a₂₂ * x.x₄⟩

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{06}$ with $a_{11} \neq 0$
and $a_{22} \neq 0$. -/
noncomputable def autA06 (a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) : A06 ≃ₙₐ[ℂ] A06 :=
  mkNonUnitalAlgEquivOfLinear
    (autA06ToFun a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂)
    (fun y ↦
      let x₂ := a₂₂⁻¹ * y.x₂; let x₁ := a₁₁⁻¹ * (y.x₁ - a₁₂ * x₂)
      let x₃ := (a₂₂ ^ 2)⁻¹ * (y.x₃ - a₃₁ * x₁ - a₃₂ * x₂)
      ⟨x₁, x₂, x₃, (a₁₁ * a₂₂)⁻¹ * (y.x₄ - a₄₁ * x₁ - a₄₂ * x₂ - 2 * a₁₂ * a₂₂ * x₃)⟩)
    (fun x ↦ by
      dsimp only [autA06ToFun]
      have hx₂ : a₂₂⁻¹ * (a₂₂ * x.x₂) = x.x₂ := inv_mul_cancel_left₀ ha₂₂ x.x₂
      have hx₁ : a₁₁⁻¹ * (a₁₁ * x.x₁ + a₁₂ * x.x₂ - a₁₂ * x.x₂) = x.x₁ := by
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha₁₁]
      ext <;> dsimp only
      · rw [hx₂]; exact hx₁
      · exact hx₂
      · rw [hx₂, hx₁, show a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ - a₃₁ * x.x₁ - a₃₂ * x.x₂ =
          a₂₂ ^ 2 * x.x₃ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₂₂)]
      · rw [hx₂, hx₁, show a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃ - a₃₁ * x.x₁ - a₃₂ * x.x₂ =
          a₂₂ ^ 2 * x.x₃ by ring, inv_mul_cancel_left₀ (pow_ne_zero 2 ha₂₂),
          show a₄₁ * x.x₁ + a₄₂ * x.x₂ + 2 * a₁₂ * a₂₂ * x.x₃ + a₁₁ * a₂₂ * x.x₄ -
            a₄₁ * x.x₁ - a₄₂ * x.x₂ - 2 * a₁₂ * a₂₂ * x.x₃ = (a₁₁ * a₂₂) * x.x₄ by ring,
          inv_mul_cancel_left₀ (mul_ne_zero ha₁₁ ha₂₂)])
    (fun y ↦ by
      dsimp only [autA06ToFun]; ext <;> dsimp only
      · rw [mul_inv_cancel_left₀ ha₁₁]; ring
      · exact mul_inv_cancel_left₀ ha₂₂ y.x₂
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha₂₂)]; ring
      · rw [mul_inv_cancel_left₀ (mul_ne_zero ha₁₁ ha₂₂)]; ring)
    (fun _ _ ↦ by ext <;> simp [autA06ToFun] <;> ring)
    (fun _ _ ↦ by ext <;> simp [autA06ToFun] <;> ring)
    (fun _ _ ↦ by ext <;> simp [autA06ToFun] <;> ring)

@[simp] theorem autA06_apply (a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ)
    (ha₁₁ : a₁₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (x : A06) :
    autA06 a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ ha₁₁ ha₂₂ x =
      ⟨a₁₁ * x.x₁ + a₁₂ * x.x₂, a₂₂ * x.x₂,
       a₃₁ * x.x₁ + a₃₂ * x.x₂ + a₂₂ ^ 2 * x.x₃,
       a₄₁ * x.x₁ + a₄₂ * x.x₂ + 2 * a₁₂ * a₂₂ * x.x₃ + a₁₁ * a₂₂ * x.x₄⟩ := by
  simp [autA06, autA06ToFun]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{06})$. -/
theorem exists_autA06_eq (φ : A06 ≃ₙₐ[ℂ] A06) :
    ∃ (a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ : ℂ) (ha₁₁ : a₁₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0),
      φ = autA06 a₁₁ a₁₂ a₂₂ a₃₁ a₃₂ a₄₁ a₄₂ ha₁₁ ha₂₂ := by
  let a₁₁ := (φ CommAssoc4Vec.e₁).x₁; let a₃₁ := (φ CommAssoc4Vec.e₁).x₃
  let a₄₁ := (φ CommAssoc4Vec.e₁).x₄; let a₁₂ := (φ CommAssoc4Vec.e₂).x₁
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂; let a₃₂ := (φ CommAssoc4Vec.e₂).x₃
  let a₄₂ := (φ CommAssoc4Vec.e₂).x₄
  have ha₂₁ : (φ CommAssoc4Vec.e₁).x₂ = 0 := by
    have h0 : (CommAssoc4Vec.e₁ : A06) * CommAssoc4Vec.e₁ = 0 := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₃ (map_mul φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₁)
    rw [h0, map_zero] at hm; exact sq_eq_zero (by simpa [sq] using hm.symm)
  have he₁ : φ CommAssoc4Vec.e₁ = ⟨a₁₁, 0, a₃₁, a₄₁⟩ := by ext <;> simp [a₁₁, a₃₁, a₄₁, ha₂₁]
  have he₂ : φ CommAssoc4Vec.e₂ = ⟨a₁₂, a₂₂, a₃₂, a₄₂⟩ := by ext <;> rfl
  have he₃ : φ CommAssoc4Vec.e₃ = ⟨0, 0, a₂₂ ^ 2, 2 * a₁₂ * a₂₂⟩ := by
    have hsq : (CommAssoc4Vec.e₂ : A06) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
    rw [← hsq, map_mul]; ext <;> simp [a₁₂, a₂₂] <;> ring
  have he₄ : φ CommAssoc4Vec.e₄ = ⟨0, 0, 0, a₁₁ * a₂₂⟩ := by
    have hm : (CommAssoc4Vec.e₁ : A06) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₄ := by ext <;> simp
    rw [← hm, map_mul]; ext <;> simp [a₁₁, a₂₂, ha₂₁]
  have he₄_ne : φ CommAssoc4Vec.e₄ ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg CommAssoc4Vec.x₄ ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp h0))
  have hprod_ne : a₁₁ * a₂₂ ≠ 0 := fun h0 ↦ he₄_ne (by rw [he₄, h0]; ext <;> simp)
  refine ⟨a₁₁, a₁₂, a₂₂, a₃₁, a₃₂, a₄₁, a₄₂, left_ne_zero_of_mul hprod_ne,
    right_ne_zero_of_mul hprod_ne, ?_⟩
  ext x <;> (conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]) <;>
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he₁, he₂, he₃, he₄] <;>
    simp <;> ring

private theorem actCocycle_a06Cocycle_eq_iff (α₁ α₂ α₃ β₁ β₂ β₃ : ℂ) (φ : A06 ≃ₙₐ[ℂ] A06) :
    actCocycle (a06Cocycle α₁ α₂ α₃) φ = a06Cocycle β₁ β₂ β₃ ↔
      a06Cocycle α₁ α₂ α₃ (φ CommAssoc4Vec.e₁) (φ CommAssoc4Vec.e₂) = φ ⟨β₁, 0, β₂, β₃⟩ := by
  have hmem : actCocycle (a06Cocycle α₁ α₂ α₃) φ ∈ poissonTwoCocycles ℂ A06 :=
    actCocycle_mem_poissonTwoCocycles (isPoissonCocycle_a06Cocycle α₁ α₂ α₃) φ
  obtain ⟨γ₁, γ₂, γ₃, hγ⟩ := (mem_poissonTwoCocycles_a06_iff _).mp hmem
  constructor
  · intro h
    have h12 := congrArg φ (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₂)
    simpa [actCocycle_apply] using h12
  · intro h12
    rw [hγ]
    have hγ12 : a06Cocycle γ₁ γ₂ γ₃ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨β₁, 0, β₂, β₃⟩ := by
      rw [← hγ, actCocycle_apply, h12, φ.symm_apply_apply]
    rw [show γ₁ = β₁ by simpa using congrArg CommAssoc4Vec.x₁ hγ12,
        show γ₂ = β₂ by simpa using congrArg CommAssoc4Vec.x₃ hγ12,
        show γ₃ = β₃ by simpa using congrArg CommAssoc4Vec.x₄ hγ12]

private theorem exists_a06_cases {m : PoissonModel4} (hm : m.baseIndex = 5) :
    m = .p4_26 ∨ m = .p4_27 ∨ ∃ α : ℂ, m = .p4_28 α := by
  cases m <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr ⟨_, rfl⟩) | cases hm

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{06}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 5` ($\mathcal{P}_{4,26}, \mathcal{P}_{4,27}, \mathcal{P}_{4,28}^\alpha$). -/
theorem exists_poissonModel4_equiv_of_base_a06 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A06) :
    ∃ m : PoissonModel4, m.baseIndex = 5 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α₁, α₂, α₃, hθ⟩ := (mem_poissonTwoCocycles_a06_iff θ.1).mp θ.2
  by_cases h₁ : α₁ = 0
  · by_cases h₂ : α₂ = 0
    · have heq : P ≃ₚₐ[ℂ] P4_28 α₃ := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_28 α₃)
          (NonUnitalAlgEquiv.refl ℂ A06)
          (by rw [actCocycle_refl, hθ, h₁, h₂, cocycleP4_28_val]; ext x y <;> simp)).symm
      exact ⟨.p4_28 α₃, rfl, ⟨heq⟩⟩
    · let φ := autA06 1 (2⁻¹ * α₃) α₂ 0 0 0 0 one_ne_zero h₂
      have hc : cocycleP4_27.1 = a06Cocycle 0 1 0 := by
        rw [cocycleP4_27_val]; ext x y <;> simp
      have heq : P ≃ₚₐ[ℂ] P4_27 := eP.trans
        (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_27) φ (by
          rw [hθ, h₁, hc, actCocycle_a06Cocycle_eq_iff]
          ext <;> simp [φ] <;> ring)).symm
      exact ⟨.p4_27, rfl, ⟨heq⟩⟩
  · let φ := autA06 1 0 α₁⁻¹ (α₂ * α₁⁻¹) (-(2⁻¹ * α₃ * (α₁⁻¹) ^ 2)) 0 0
      one_ne_zero (inv_ne_zero h₁)
    have hc : cocycleP4_26.1 = a06Cocycle 1 0 0 := by
      rw [cocycleP4_26_val]; ext x y <;> simp; ring
    have heq : P ≃ₚₐ[ℂ] P4_26 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_26) φ (by
        rw [hθ, hc, actCocycle_a06Cocycle_eq_iff]
        ext <;> simp [φ, inv_mul_cancel₀ h₁] <;> field_simp [h₁]; simp)).symm
    exact ⟨.p4_26, rfl, ⟨heq⟩⟩

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,28}^\alpha$:
$\mathcal{P}_{4,28}^\alpha \cong \mathcal{P}_{4,28}^\beta$ if and only if $\alpha = \beta$. -/
theorem p4_28_equiv_iff (α β : ℂ) :
    Nonempty (P4_28 α ≃ₚₐ[ℂ] P4_28 β) ↔ α = β := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hc : ∀ γ : ℂ, (cocycleP4_28 γ).1 = a06Cocycle 0 0 γ := fun γ ↦ by
    rw [cocycleP4_28_val]; ext x y <;> simp
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨a₁₁, a₁₂, a₂₂, a₃₁, a₃₂, a₄₁, a₄₂, ha₁₁, ha₂₂, rfl⟩ := exists_autA06_eq φ
    rw [hc α, hc β, actCocycle_a06Cocycle_eq_iff] at hφ
    have hx4 : (a₁₁ * a₂₂) * α = (a₁₁ * a₂₂) * β := by
      simpa using congrArg CommAssoc4Vec.x₄ hφ
    exact mul_left_cancel₀ (mul_ne_zero ha₁₁ ha₂₂) hx4
  · rintro rfl; exact ⟨NonUnitalAlgEquiv.refl ℂ A06, actCocycle_refl _⟩

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{06}$ ($\mathcal{P}_{4,26}, \mathcal{P}_{4,27}, \mathcal{P}_{4,28}^\alpha$). -/
theorem poissonModel4_equiv_iff_of_base_a06 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 5) (h₂ : m₂.baseIndex = 5) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have rel : ∀ {α₁ α₂ α₃ β₁ β₂ β₃ : ℂ} (φ : A06 ≃ₙₐ[ℂ] A06),
      actCocycle (a06Cocycle α₁ α₂ α₃) φ = a06Cocycle β₁ β₂ β₃ →
      (α₁ = 0 ↔ β₁ = 0) ∧ ((α₁ = 0 ∧ α₂ = 0) ↔ (β₁ = 0 ∧ β₂ = 0)) := by
    intro α₁ α₂ α₃ β₁ β₂ β₃ φ hact
    obtain ⟨a₁₁, a₁₂, a₂₂, a₃₁, a₃₂, a₄₁, a₄₂, ha₁₁, ha₂₂, rfl⟩ := exists_autA06_eq φ
    rw [actCocycle_a06Cocycle_eq_iff] at hact
    have hx1 : a₁₁ * a₂₂ * α₁ = a₁₁ * β₁ := by simpa using congrArg CommAssoc4Vec.x₁ hact
    have hx3 : a₁₁ * a₂₂ * α₂ = a₃₁ * β₁ + a₂₂ ^ 2 * β₂ := by
      simpa using congrArg CommAssoc4Vec.x₃ hact
    have hb1 : β₁ = a₂₂ * α₁ := mul_left_cancel₀ ha₁₁ (by linear_combination -hx1)
    have h1_iff : α₁ = 0 ↔ β₁ = 0 := by
      rw [hb1]; exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_left ha₂₂⟩
    refine ⟨h1_iff, ?_⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      have hb10 : β₁ = 0 := h1_iff.mp rfl
      have h0 : a₂₂ ^ 2 * β₂ = 0 := by linear_combination -hx3 - a₃₁ * hb10
      exact ⟨hb10, (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 ha₂₂)⟩
    · rintro ⟨rfl, rfl⟩
      have ha10 : α₁ = 0 := h1_iff.mpr rfl
      have h0 : (a₁₁ * a₂₂) * α₂ = 0 := by linear_combination hx3
      exact ⟨ha10, (mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha₁₁ ha₂₂)⟩
  have c26 : cocycleP4_26.1 = a06Cocycle 1 0 0 := by rw [cocycleP4_26_val]; ext x y <;> simp; ring
  have c27 : cocycleP4_27.1 = a06Cocycle 0 1 0 := by rw [cocycleP4_27_val]; ext x y <;> simp
  have c28 : ∀ γ : ℂ, (cocycleP4_28 γ).1 = a06Cocycle 0 0 γ := fun γ ↦ by
    rw [cocycleP4_28_val]; ext x y <;> simp
  have not_26_27 : ¬ Nonempty (P4_26 ≃ₚₐ[ℂ] P4_27) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c26, c27] at hφ; exact (one_ne_zero (α := ℂ)) ((rel φ hφ).1.mpr rfl)
  have not_26_28 : ∀ β : ℂ, ¬ Nonempty (P4_26 ≃ₚₐ[ℂ] P4_28 β) := fun β h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c26, c28] at hφ; exact (one_ne_zero (α := ℂ)) ((rel φ hφ).1.mpr rfl)
  have not_27_28 : ∀ β : ℂ, ¬ Nonempty (P4_27 ≃ₚₐ[ℂ] P4_28 β) := fun β h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [c27, c28] at hφ; exact (one_ne_zero (α := ℂ)) ((rel φ hφ).2.mpr ⟨rfl, rfl⟩).2
  constructor
  · intro heqv
    rcases exists_a06_cases h₁ with rfl | rfl | ⟨α, rfl⟩ <;>
      rcases exists_a06_cases h₂ with rfl | rfl | ⟨β, rfl⟩
    · rfl
    · exact absurd heqv not_26_27
    · exact absurd heqv (not_26_28 β)
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ not_26_27
    · rfl
    · exact absurd heqv (not_27_28 β)
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ (not_26_28 α)
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ (not_27_28 α)
    · exact congrArg PoissonModel4.p4_28 ((p4_28_equiv_iff α β).mp heqv)
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

/-! ### 4. Branch $\mathcal{A}_{08}$ ($e_1^2 = e_2, e_1 \cdot e_2 = e_4, e_3^2 = e_4$):
$\mathcal{P}_{4,32}$–$\mathcal{P}_{4,33}$ -/

/-- One-parameter skew-symmetric bilinear map on $\mathcal{A}_{08}$ corresponding to
$\theta = (0, 0, 0, \alpha \Delta_{1,3})$. -/
def a08Cocycle (α : ℂ) : A08 →ₗ[ℂ] A08 →ₗ[ℂ] A08 :=
  vec4SkewBilin .a08 0 ⟨0, 0, 0, α⟩ 0 0 0 0

@[simp] theorem a08Cocycle_self (α : ℂ) (x : A08) : a08Cocycle α x x = 0 :=
  vec4SkewBilin_self .a08 0 ⟨0, 0, 0, α⟩ 0 0 0 0 x
@[simp] theorem a08Cocycle_x₁ (α : ℂ) (x y : A08) :
    (a08Cocycle α x y).x₁ = 0 := by change (vec4SkewBilin .a08 _ _ _ _ _ _ x y).x₁ = _; simp
@[simp] theorem a08Cocycle_x₂ (α : ℂ) (x y : A08) :
    (a08Cocycle α x y).x₂ = 0 := by change (vec4SkewBilin .a08 _ _ _ _ _ _ x y).x₂ = _; simp
@[simp] theorem a08Cocycle_x₃ (α : ℂ) (x y : A08) :
    (a08Cocycle α x y).x₃ = 0 := by change (vec4SkewBilin .a08 _ _ _ _ _ _ x y).x₃ = _; simp
@[simp] theorem a08Cocycle_x₄ (α : ℂ) (x y : A08) :
    (a08Cocycle α x y).x₄ = (x.x₁ * y.x₃ - x.x₃ * y.x₁) * α := by
  change (vec4SkewBilin .a08 _ _ _ _ _ _ x y).x₄ = _; simp

/-- Every `a08Cocycle α` is a Poisson $2$-cocycle on $\mathcal{A}_{08}$. -/
theorem isPoissonCocycle_a08Cocycle (α : ℂ) : IsPoissonCocycle ℂ (a08Cocycle α) := by
  change IsPoissonCocycle ℂ (vec4SkewBilin .a08 0 ⟨0, 0, 0, α⟩ 0 0 0 0)
  refine isPoissonCocycle_vec4SkewBilin
    (by ext <;> simp [vec4SkewBilin_right_e₂]) (by ext <;> simp)
    (by ext <;> simp [vec4SkewBilin_right_e₄]) (by ext <;> simp)
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₁])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₂])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₃])
    (fun x y ↦ by ext <;> simp [vec4SkewBilin_right_e₄])

/-- Complete characterization of $Z^2(\mathcal{A}_{08}, \mathcal{A}_{08})$: every Poisson
$2$-cocycle on $\mathcal{A}_{08}$ has the form `a08Cocycle α`. -/
theorem mem_poissonTwoCocycles_a08_iff (θ : A08 →ₗ[ℂ] A08 →ₗ[ℂ] A08) :
    θ ∈ poissonTwoCocycles ℂ A08 ↔ ∃ α : ℂ, θ = a08Cocycle α := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have he₄_123 : ∀ z : A08, (θ CommAssoc4Vec.e₄ z).x₁ = 0 ∧
        (θ CommAssoc4Vec.e₄ z).x₂ = 0 ∧ (θ CommAssoc4Vec.e₄ z).x₃ = 0 := fun z ↦ by
      have hl1 := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ z
      have hl3 := hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ z
      have hm1 : (CommAssoc4Vec.e₁ : A08) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hm3 : (CommAssoc4Vec.e₃ : A08) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hn1 : θ CommAssoc4Vec.e₁ z * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      have hn3 : θ CommAssoc4Vec.e₃ z * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
      rw [hm1, map_zero, LinearMap.zero_apply, hn1, zero_add] at hl1
      rw [hm3, map_zero, LinearMap.zero_apply, hn3, zero_add] at hl3
      exact ⟨by simpa using (congrArg CommAssoc4Vec.x₂ hl1).symm,
             by simpa using (congrArg CommAssoc4Vec.x₄ hl1).symm,
             by simpa using (congrArg CommAssoc4Vec.x₄ hl3).symm⟩
    have he₂_x1 : ∀ z : A08, (θ CommAssoc4Vec.e₂ z).x₁ = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₂ : A08) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₂ z)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a08, CommAssoc4Vec.zero_x₄,
        CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl : 2 * (θ CommAssoc4Vec.e₂ z).x₁ = 0))
        |>.resolve_left two_ne_zero
    have he₂_eq : ∀ z : A08,
        θ CommAssoc4Vec.e₂ z =
          ⟨0, 2 * (θ CommAssoc4Vec.e₁ z).x₁, 0, 2 * (θ CommAssoc4Vec.e₁ z).x₂⟩ := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₁ : A08) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rw [hsq] at hl; rw [hl]; ext <;> simp <;> ring
    have he₃_x1 : ∀ z : A08, (θ CommAssoc4Vec.e₃ z).x₁ = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₂ : A08) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ z)
      rw [hm, map_zero, LinearMap.zero_apply] at hl
      have hx3 : (θ CommAssoc4Vec.e₂ z).x₃ = 0 := by rw [he₂_eq]
      simpa [hx3] using hl.symm
    have he₁_x1 : ∀ z : A08, (θ CommAssoc4Vec.e₁ z).x₁ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      have h12 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁ = 0 := by
        rw [hθ.skew]; simp [he₂_x1 CommAssoc4Vec.e₁]
      have h13 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₁ = 0 := by
        rw [hθ.skew]; simp [he₃_x1 CommAssoc4Vec.e₁]
      have h14 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₁ = 0 := by
        rw [hθ.skew]; simp [(he₄_123 CommAssoc4Vec.e₁).1]
      simp [map_add, map_smul, hθ.map_self, h12, h13, h14]
    have he₂_x2 : ∀ z : A08, (θ CommAssoc4Vec.e₂ z).x₂ = 0 := fun z ↦ by
      rw [he₂_eq, he₁_x1 z, mul_zero]
    have he₄_zero : ∀ z : A08, θ CommAssoc4Vec.e₄ z = 0 := fun z ↦ by
      have hm : (CommAssoc4Vec.e₁ : A08) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₄ := by ext <;> simp
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ z
      rw [hm] at hl; rw [hl]; ext <;> simp [he₁_x1 z, he₂_x1 z, he₂_x2 z]
    have he₃_x3 : ∀ z : A08, (θ CommAssoc4Vec.e₃ z).x₃ = 0 := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₃ : A08) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄ (hθ.leibniz_eq CommAssoc4Vec.e₃ CommAssoc4Vec.e₃ z)
      rw [hsq, he₄_zero z] at hl
      simp only [CommAssoc4Vec.add_x₄, CommAssoc4Vec.mul_a08, CommAssoc4Vec.zero_x₄,
        CommAssoc4Vec.e₃_x₁, CommAssoc4Vec.e₃_x₂, CommAssoc4Vec.e₃_x₃] at hl
      exact (mul_eq_zero.mp (by linear_combination -hl : 2 * (θ CommAssoc4Vec.e₃ z).x₃ = 0))
        |>.resolve_left two_ne_zero
    have hb12_x2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₂ = 0 := by
      have h22 := congrArg CommAssoc4Vec.x₄ (he₂_eq CommAssoc4Vec.e₂)
      rw [hθ.map_self] at h22
      exact (mul_eq_zero.mp (by simpa using h22.symm)).resolve_left two_ne_zero
    have hb13_x2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₂ = 0 := by
      have hm : (CommAssoc4Vec.e₁ : A08) * CommAssoc4Vec.e₃ = 0 := by ext <;> simp
      have hl := congrArg CommAssoc4Vec.x₄
        (hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ CommAssoc4Vec.e₁)
      rw [hm, map_zero, LinearMap.zero_apply, hθ.map_self, zero_mul, zero_add] at hl
      have h31 : (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₁).x₂ = 0 := by simpa using hl.symm
      rw [hθ.skew]; simp [h31]
    have he₁_x2 : ∀ z : A08, (θ CommAssoc4Vec.e₁ z).x₂ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      have h14 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₂ = 0 := by
        rw [hθ.skew, he₄_zero, neg_zero]; rfl
      simp [map_add, map_smul, hθ.map_self, hb12_x2, hb13_x2, h14]
    have he₂_zero : ∀ z : A08, θ CommAssoc4Vec.e₂ z = 0 := fun z ↦ by
      rw [he₂_eq z, he₁_x1 z, he₁_x2 z]; ext <;> simp
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = 0 := by rw [hθ.skew, he₂_zero, neg_zero]
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, he₄_zero, neg_zero]
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by rw [hθ.skew, he₄_zero, neg_zero]
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ =
        ⟨0, 0, 0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₄⟩ := by
      have hx3 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₃ = 0 := by
        rw [hθ.skew]; simp [he₃_x3 CommAssoc4Vec.e₁]
      ext <;> simp [he₁_x1 CommAssoc4Vec.e₃, hb13_x2, hx3]
    refine ⟨(θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₄, ?_⟩
    conv_lhs => rw [hθ.eq_vec4SkewBilin]
    rw [hb12, hb13, hb14, he₂_zero, he₂_zero, hb34]; rfl
  · rintro ⟨α, rfl⟩; exact isPoissonCocycle_a08Cocycle α

private noncomputable def autA08Diag (α : ℂ) (hα : α ≠ 0) : A08 ≃ₙₐ[ℂ] A08 :=
  mkNonUnitalAlgEquivOfLinear
    (fun x ↦ ⟨α ^ 2 * x.x₁, α ^ 4 * x.x₂, α ^ 3 * x.x₃, α ^ 6 * x.x₄⟩)
    (fun y ↦ ⟨(α ^ 2)⁻¹ * y.x₁, (α ^ 4)⁻¹ * y.x₂, (α ^ 3)⁻¹ * y.x₃, (α ^ 6)⁻¹ * y.x₄⟩)
    (fun x ↦ by ext <;> simp [inv_mul_cancel_left₀ (pow_ne_zero _ hα)])
    (fun y ↦ by ext <;> simp [mul_inv_cancel_left₀ (pow_ne_zero _ hα)])
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ ↦ by ext <;> simp <;> ring)

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{08}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 7` ($\mathcal{P}_{4,32}, \mathcal{P}_{4,33}$). -/
theorem exists_poissonModel4_equiv_of_base_a08 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A08) :
    ∃ m : PoissonModel4, m.baseIndex = 7 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨α, hθ⟩ := (mem_poissonTwoCocycles_a08_iff θ.1).mp θ.2
  by_cases hα : α = 0
  · have heq : P ≃ₚₐ[ℂ] P4_32 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_32) (NonUnitalAlgEquiv.refl ℂ A08)
        (by rw [actCocycle_refl, hθ, hα, cocycleP4_32_val]; ext x y <;> simp)).symm
    exact ⟨.p4_32, rfl, ⟨heq⟩⟩
  · let φ := autA08Diag α hα
    have heq : P ≃ₚₐ[ℂ] P4_33 := eP.trans
      (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_33) φ (by
        rw [hθ, cocycleP4_33_val]; refine LinearMap.ext₂ fun x y ↦ ?_
        rw [actCocycle_apply, show a08Cocycle α (φ x) (φ y) =
          φ (vec4SkewBilin .a08 0 CommAssoc4Vec.e₄ 0 0 0 0 x y) by
            ext <;> simp [φ, autA08Diag]; ring, φ.symm_apply_apply])).symm
    exact ⟨.p4_33, rfl, ⟨heq⟩⟩

/-- Pairwise non-isomorphism theorem across all models over $\mathcal{A}_{08}$
($\mathcal{P}_{4,32}, \mathcal{P}_{4,33}$). -/
theorem poissonModel4_equiv_iff_of_base_a08 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 7) (h₂ : m₂.baseIndex = 7) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have hcases : ∀ {m : PoissonModel4}, m.baseIndex = 7 → m = .p4_32 ∨ m = .p4_33 := by
    intro m hm; cases m <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hm
  have not_32_33 : ¬ Nonempty (P4_32 ≃ₚₐ[ℂ] P4_33) := fun h ↦ by
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff _ _).mp h
    rw [cocycleP4_32_val, zero_actCocycle, cocycleP4_33_val] at hφ
    have h13 := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe hφ) CommAssoc4Vec.e₁)) CommAssoc4Vec.e₃
    exact (one_ne_zero (α := ℂ)) (by simpa using (congrArg CommAssoc4Vec.x₄ h13).symm)
  constructor
  · intro heqv
    rcases hcases h₁ with rfl | rfl <;> rcases hcases h₂ with rfl | rfl
    · rfl
    · exact absurd heqv not_32_33
    · rcases heqv with ⟨e⟩; exact absurd ⟨e.symm⟩ not_32_33
    · rfl
  · rintro rfl; exact ⟨PoissonAlgEquiv.refl ℂ _⟩

/-! ### 5. Branch $\mathcal{A}_{09}$ ($e_1^2 = e_2, e_1 \cdot e_2 = e_3, e_1 \cdot e_3 = e_4,
e_2^2 = e_4$): $\mathcal{P}_{4,34}$ -/

/-- Complete characterization of $Z^2(\mathcal{A}_{09}, \mathcal{A}_{09}) = \{0\}$: every Poisson
$2$-cocycle on the singly-generated nilpotent algebra $\mathcal{A}_{09}$ vanishes. -/
theorem mem_poissonTwoCocycles_a09_iff (θ : A09 →ₗ[ℂ] A09 →ₗ[ℂ] A09) :
    θ ∈ poissonTwoCocycles ℂ A09 ↔ θ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have hsq1 : (CommAssoc4Vec.e₁ : A09) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₂ := by ext <;> simp
    have hm12 : (CommAssoc4Vec.e₁ : A09) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
    have hm13 : (CommAssoc4Vec.e₁ : A09) * CommAssoc4Vec.e₃ = CommAssoc4Vec.e₄ := by ext <;> simp
    have h21 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁ = 0 := by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ CommAssoc4Vec.e₁
      rwa [hsq1, hθ.map_self, zero_mul, mul_zero, add_zero] at hl
    have h31 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₁ = 0 := by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁
      rwa [hm12, hθ.map_self, h21, zero_mul, mul_zero, add_zero] at hl
    have h41 : θ CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ = 0 := by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ CommAssoc4Vec.e₁
      rwa [hm13, hθ.map_self, h31, zero_mul, mul_zero, add_zero] at hl
    have he₁_zero : ∀ z : A09, θ CommAssoc4Vec.e₁ z = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      simp [map_add, map_smul, hθ.map_self, hθ.skew CommAssoc4Vec.e₁, h21, h31, h41]
    have he₂_zero : ∀ z : A09, θ CommAssoc4Vec.e₂ z = 0 := fun z ↦ by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rwa [hsq1, he₁_zero z, zero_mul, mul_zero, add_zero] at hl
    have he₃_zero : ∀ z : A09, θ CommAssoc4Vec.e₃ z = 0 := fun z ↦ by
      have hl := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ z
      rwa [hm12, he₁_zero z, he₂_zero z, zero_mul, mul_zero, add_zero] at hl
    rw [hθ.eq_vec4SkewBilin, he₁_zero, he₁_zero, he₁_zero, he₂_zero, he₂_zero, he₃_zero]
    exact vec4SkewBilin_zero .a09
  · rintro rfl; exact isPoissonCocycle_zero

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{09}$
is isomorphic as a complex Poisson algebra to $\mathcal{P}_{4,34}$ (`m = .p4_34`,
`m.baseIndex = 8`). -/
theorem exists_poissonModel4_equiv_of_base_a09 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A09) :
    ∃ m : PoissonModel4, m.baseIndex = 8 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  have hθ : θ.1 = 0 := (mem_poissonTwoCocycles_a09_iff θ.1).mp θ.2
  have heq : P ≃ₚₐ[ℂ] P4_34 := eP.trans
    (withPoissonBracketEquivOfActCocycle (ϑ := cocycleP4_34) (NonUnitalAlgEquiv.refl ℂ A09)
      (by rw [actCocycle_refl, hθ, cocycleP4_34_val])).symm
  exact ⟨.p4_34, rfl, ⟨heq⟩⟩

/-- Pairwise equivalence over $\mathcal{A}_{09}$ ($\mathcal{P}_{4,34}$ is the unique model). -/
theorem poissonModel4_equiv_iff_of_base_a09 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 8) (h₂ : m₂.baseIndex = 8) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁ = m₂ := by
  have hcases : ∀ {m : PoissonModel4}, m.baseIndex = 8 → m = .p4_34 := by
    intro m hm; cases m <;> first | rfl | cases hm
  rw [hcases h₁, hcases h₂]
  exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨PoissonAlgEquiv.refl ℂ _⟩⟩

/-! ### 6. Unified Equivalence over $\mathcal{A}_{04}$–$\mathcal{A}_{09}$ -/

/-- Unified pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{04}$ through $\mathcal{A}_{09}$ (`3 ≤ baseIndex ≤ 8`, covering
$\mathcal{P}_{4,21}$–$\mathcal{P}_{4,34}$). -/
theorem poissonModel4_equiv_iff_of_base_nilpotentRest {m₁ m₂ : PoissonModel4}
    (h₁ : 3 ≤ m₁.baseIndex.1 ∧ m₁.baseIndex.1 ≤ 8) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_31 α ∧ m₂ = .p4_31 β ∧ α ^ 2 = β ^ 2) := by
  have hdisj : m₁.baseIndex = 3 ∨ m₁.baseIndex = 4 ∨ m₁.baseIndex = 5 ∨
      m₁.baseIndex = 6 ∨ m₁.baseIndex = 7 ∨ m₁.baseIndex = 8 := by
    simp only [Fin.ext_iff]; omega
  constructor
  · intro heqv
    have hbase : m₁.baseIndex = m₂.baseIndex := poissonModel4_baseIndex_eq_of_equiv heqv
    rcases hdisj with b3 | b4 | b5 | b6 | b7 | b8
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a04 b3 (hbase.symm.trans b3)).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a05 b4 (hbase.symm.trans b4)).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a06 b5 (hbase.symm.trans b5)).mp heqv)
    · exact (poissonModel4_equiv_iff_of_base_a07 b6 (hbase.symm.trans b6)).mp heqv
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a08 b7 (hbase.symm.trans b7)).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a09 b8 (hbase.symm.trans b8)).mp heqv)
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩)
    · exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · exact (p4_31_equiv_iff α β).mpr hab

end Papers.arxiv_2410_07957
