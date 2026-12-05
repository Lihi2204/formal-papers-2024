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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Poisson $2$-Cocycles and $\mathrm{Aut}(\mathcal{A}_{03})$-Orbits over $\mathcal{A}_{03}$

This module formalizes the $\mathcal{A}_{03}$ ($e_1^2 = e_3, e_2^2 = e_3$) branch of the
classification of four-dimensional complex Poisson algebras from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».a03Cocycle`,
  `Papers.«arxiv-2410.07957».isPoissonCocycle_a03Cocycle_iff`, and
  `Papers.«arxiv-2410.07957».mem_poissonTwoCocycles_a03_iff`: explicit $6$-parameter description
  and Jacobi characterization ($\alpha_2 \alpha_6 - \alpha_3 \alpha_5 = 0$) of
  $Z^2(\mathcal{A}_{03}, \mathcal{A}_{03})$.
* `Papers.«arxiv-2410.07957».autA03`, `Papers.«arxiv-2410.07957».exists_autA03_eq`, and
  `Papers.«arxiv-2410.07957».autA03_characterization`: explicit constructor and complete matrix
  characterization of $\mathrm{Aut}(\mathcal{A}_{03})$ across both orientation branches
  $(a_{12}, a_{22}) = (-a_{21}, a_{11})$ and $(a_{12}, a_{22}) = (a_{21}, -a_{11})$.
* `Papers.«arxiv-2410.07957».exists_poissonModel4_equiv_of_base_a03`: every complex Poisson
  algebra whose associative reduct is isomorphic to $\mathcal{A}_{03}$ is isomorphic to one of
  $\mathcal{P}_{4,13}^\alpha, \dots, \mathcal{P}_{4,20}^\alpha$.
* `Papers.«arxiv-2410.07957».p4_13_equiv_iff`, `Papers.«arxiv-2410.07957».p4_16_equiv_iff`,
  `Papers.«arxiv-2410.07957».p4_20_equiv_iff`,
  `Papers.«arxiv-2410.07957».not_poissonAlgEquiv_p4_20_one_neg_one`, and
  `Papers.«arxiv-2410.07957».poissonModel4_equiv_iff_of_base_a03`: complete parameter equivalence
  and pairwise non-isomorphism theorems across $\mathcal{P}_{4,13}^\alpha, \dots,
  \mathcal{P}_{4,20}^\alpha$.

## Source correspondence

* Section 4, case $(\mathcal{P}, \cdot) = \mathcal{A}_{03}$ (lines 1184–1390 of
  `Poisson_algebras.tex`), proving the $\mathcal{A}_{03}$ part of `\label{main}` (lines 468–519,
  803–810).

## Formalization notes

In `arXiv:2410.07957`, `\label{main}` (lines 809–810) and Section 4 (lines 1387–1389) state that
$\mathcal{P}_{4,20}^\alpha \cong \mathcal{P}_{4,20}^\beta$ if and only if $\alpha^2 = \beta^2$.
Because $[e_1, e_4] = e_4$ and $[e_2, e_4] = i e_4$ force $a_{34} = 0$, $a_{11} + i a_{21} = 1$,
and the orientation-preserving branch $(a_{12}, a_{22}) = (-a_{21}, a_{11})$ in
$\mathrm{Aut}(\mathcal{A}_{03})$, the $[e_1, e_2]$-coefficient transforms by
$(a_{11}^2 + a_{21}^2)\alpha = (a_{11}^2 + a_{21}^2)\beta$ without sign reversal. The sharp
criterion is therefore $\alpha = \beta$ (`p4_20_equiv_iff`), witnessed by the explicit
non-isomorphic pair $\mathcal{P}_{4,20}^1$ and $\mathcal{P}_{4,20}^{-1}$
(`not_poissonAlgEquiv_p4_20_one_neg_one`).
-/

public section

namespace Papers.arxiv_2410_07957

private lemma sq_eq_zero {z : ℂ} (h : z ^ 2 = 0) : z = 0 := by
  rw [sq, mul_self_eq_zero] at h
  exact h

/-! ### 1. Characterization of $Z^2(\mathcal{A}_{03}, \mathcal{A}_{03})$ -/

/-- Six-parameter skew-symmetric bilinear map on $\mathcal{A}_{03}$ corresponding to
$\theta = (0, 0, \alpha_1 \Delta_{1,2} + \alpha_2 \Delta_{1,4} + \alpha_3 \Delta_{2,4},
\alpha_4 \Delta_{1,2} + \alpha_5 \Delta_{1,4} + \alpha_6 \Delta_{2,4})$. -/
def a03Cocycle (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) : A03 →ₗ[ℂ] A03 →ₗ[ℂ] A03 :=
  vec4SkewBilin .a03 ⟨0, 0, α₁, α₄⟩ 0 ⟨0, 0, α₂, α₅⟩ 0 ⟨0, 0, α₃, α₆⟩ 0

theorem a03Cocycle_apply (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) (x y : A03) :
    a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ x y =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) • (⟨0, 0, α₁, α₄⟩ : A03) +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) • (⟨0, 0, α₂, α₅⟩ : A03) +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) • (⟨0, 0, α₃, α₆⟩ : A03) := by
  change vec4SkewBilin .a03 ⟨0, 0, α₁, α₄⟩ 0 ⟨0, 0, α₂, α₅⟩ 0 ⟨0, 0, α₃, α₆⟩ 0 x y = _
  rw [vec4SkewBilin_apply]
  simp only [smul_zero, add_zero]

@[simp] theorem a03Cocycle_self (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) (x : A03) :
    a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ x x = 0 :=
  vec4SkewBilin_self .a03 ⟨0, 0, α₁, α₄⟩ 0 ⟨0, 0, α₂, α₅⟩ 0 ⟨0, 0, α₃, α₆⟩ 0 x

@[simp] theorem a03Cocycle_x₁ (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) (x y : A03) :
    (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ x y).x₁ = 0 := by
  rw [a03Cocycle_apply]; simp

@[simp] theorem a03Cocycle_x₂ (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) (x y : A03) :
    (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ x y).x₂ = 0 := by
  rw [a03Cocycle_apply]; simp

@[simp] theorem a03Cocycle_x₃ (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) (x y : A03) :
    (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ x y).x₃ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₁ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₂ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₃ := by
  rw [a03Cocycle_apply]; simp

@[simp] theorem a03Cocycle_x₄ (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) (x y : A03) :
    (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ x y).x₄ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * α₄ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * α₅ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * α₆ := by
  rw [a03Cocycle_apply]; simp

@[simp] theorem coordForm_a03Cocycle_zero (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) :
    coordForm (CommAssoc4Vec.basis .a03) (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆) 0 = 0 := by
  change coordForm (CommAssoc4Vec.basis .a03) (vec4SkewBilin .a03 _ _ _ _ _ _) 0 = 0
  rw [coordForm_vec4SkewBilin_zero]
  ext x y; simp

@[simp] theorem coordForm_a03Cocycle_one (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) :
    coordForm (CommAssoc4Vec.basis .a03) (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆) 1 = 0 := by
  change coordForm (CommAssoc4Vec.basis .a03) (vec4SkewBilin .a03 _ _ _ _ _ _) 1 = 0
  rw [coordForm_vec4SkewBilin_one]
  ext x y; simp

/-- Necessary and sufficient Jacobi equation $\alpha_2 \alpha_6 - \alpha_3 \alpha_5 = 0$ for
`a03Cocycle α₁ … α₆` to be a Poisson $2$-cocycle on $\mathcal{A}_{03}$. -/
theorem isPoissonCocycle_a03Cocycle_iff (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ) :
    IsPoissonCocycle ℂ (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆) ↔
      α₂ * α₆ - α₃ * α₅ = 0 := by
  constructor
  · intro hθ
    have hj := congrArg CommAssoc4Vec.x₃
      (hθ.jacobi CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄)
    simp only [CommAssoc4Vec.add_x₃, CommAssoc4Vec.zero_x₃, a03Cocycle_x₁, a03Cocycle_x₂,
      a03Cocycle_x₃, a03Cocycle_x₄,
      CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
      CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄,
      CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₄] at hj
    linear_combination -hj
  · intro hq
    change IsPoissonCocycle ℂ
      (vec4SkewBilin .a03 ⟨0, 0, α₁, α₄⟩ 0 ⟨0, 0, α₂, α₅⟩ 0 ⟨0, 0, α₃, α₆⟩ 0)
    refine isPoissonCocycle_vec4SkewBilin ?_ ?_ ?_ ?_
      (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    · ext <;> simp [vec4SkewBilin_right_e₃]
    · ext
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₂, vec4SkewBilin_right_e₄]
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₂, vec4SkewBilin_right_e₄]
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₂, vec4SkewBilin_right_e₄]
        linear_combination -hq
      · simp [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₂, vec4SkewBilin_right_e₄]; ring
    · ext <;> simp [vec4SkewBilin_right_e₃]
    · ext <;> simp [vec4SkewBilin_right_e₃]
    · ext <;> simp [vec4SkewBilin_right_e₁]
    · ext <;> simp [vec4SkewBilin_right_e₂]
    · ext <;> simp [vec4SkewBilin_right_e₃]
    · ext <;> simp [vec4SkewBilin_right_e₄]

/-- Complete characterization of $Z^2(\mathcal{A}_{03}, \mathcal{A}_{03})$: every Poisson
$2$-cocycle on $\mathcal{A}_{03}$ has the form `a03Cocycle α₁ … α₆` with
$\alpha_2 \alpha_6 - \alpha_3 \alpha_5 = 0$. -/
theorem mem_poissonTwoCocycles_a03_iff (θ : A03 →ₗ[ℂ] A03 →ₗ[ℂ] A03) :
    θ ∈ poissonTwoCocycles ℂ A03 ↔
      ∃ α₁ α₂ α₃ α₄ α₅ α₆ : ℂ,
        θ = a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆ ∧
        α₂ * α₆ - α₃ * α₅ = 0 := by
  rw [mem_poissonTwoCocycles_iff]
  constructor
  · intro hθ
    have hx12_zero : ∀ u z : A03, u.x₁ = 0 → u.x₂ = 0 → (θ u z).x₁ = 0 ∧ (θ u z).x₂ = 0 :=
      fun u z hu1 hu2 ↦ by
        have hl1 := hθ.leibniz_eq CommAssoc4Vec.e₁ u z
        have hl2 := hθ.leibniz_eq CommAssoc4Vec.e₂ u z
        have hm1 : (CommAssoc4Vec.e₁ : A03) * u = 0 := by ext <;> simp [hu1, hu2]
        have hm2 : (CommAssoc4Vec.e₂ : A03) * u = 0 := by ext <;> simp [hu1, hu2]
        have hn1 : θ CommAssoc4Vec.e₁ z * u = 0 := by ext <;> simp [hu1, hu2]
        have hn2 : θ CommAssoc4Vec.e₂ z * u = 0 := by ext <;> simp [hu1, hu2]
        rw [hm1, map_zero, LinearMap.zero_apply, hn1, zero_add] at hl1
        rw [hm2, map_zero, LinearMap.zero_apply, hn2, zero_add] at hl2
        exact ⟨by simpa using (congrArg CommAssoc4Vec.x₃ hl1).symm,
               by simpa using (congrArg CommAssoc4Vec.x₃ hl2).symm⟩
    have hb12_x : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₁ = 0 ∧
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₂ = 0 := by
      have hm : (CommAssoc4Vec.e₁ : A03) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
      have hl1 := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁
      have hl2 := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ CommAssoc4Vec.e₂
      rw [hm, map_zero, LinearMap.zero_apply, hθ.map_self, zero_mul, zero_add] at hl1
      rw [hm, map_zero, LinearMap.zero_apply, hθ.map_self, mul_zero, add_zero] at hl2
      have hx1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁).x₁ = 0 := by
        simpa using (congrArg CommAssoc4Vec.x₃ hl1).symm
      have hx2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₂ = 0 := by
        simpa using (congrArg CommAssoc4Vec.x₃ hl2).symm
      exact ⟨by rw [hθ.skew CommAssoc4Vec.e₁ CommAssoc4Vec.e₂]; simp [hx1], hx2⟩
    have he₁_x₁ : ∀ z : A03, (θ CommAssoc4Vec.e₁ z).x₁ = 0 := fun z ↦ by
      rw [CommAssoc4Vec.eq_sum_basis z]
      simp only [map_add, map_smul, CommAssoc4Vec.add_x₁, CommAssoc4Vec.smul_x₁]
      have h11 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₁).x₁ = 0 := by rw [hθ.map_self]; rfl
      have h13 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃).x₁ = 0 := by
        rw [hθ.skew]; simp [(hx12_zero CommAssoc4Vec.e₃ CommAssoc4Vec.e₁ rfl rfl).1]
      have h14 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₁ = 0 := by
        rw [hθ.skew]; simp [(hx12_zero CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ rfl rfl).1]
      simp [h11, hb12_x.1, h13, h14]
    have he₃_zero : ∀ z : A03, θ CommAssoc4Vec.e₃ z = 0 := fun z ↦ by
      have hsq : (CommAssoc4Vec.e₁ : A03) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₃ := by ext <;> simp
      have hleib := hθ.leibniz_eq CommAssoc4Vec.e₁ CommAssoc4Vec.e₁ z
      rw [hsq] at hleib
      rw [hleib]
      ext <;> simp [he₁_x₁ z]
    have hb13 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = 0 := by
      rw [hθ.skew, he₃_zero, neg_zero]
    have hb23 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = 0 := by
      rw [hθ.skew, he₃_zero, neg_zero]
    have hb34 : θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := he₃_zero _
    have hb12 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ =
        ⟨0, 0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₃,
               (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₄⟩ := by
      ext <;> simp [hb12_x.1, hb12_x.2]
    have hb14 : θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₄⟩ := by
      have h41 := hx12_zero CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ rfl rfl
      have h14_1 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₁ = 0 := by rw [hθ.skew]; simp [h41.1]
      have h14_2 : (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₂ = 0 := by rw [hθ.skew]; simp [h41.2]
      ext <;> simp [h14_1, h14_2]
    have hb24 : θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ =
        ⟨0, 0, (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₃,
               (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₄⟩ := by
      have h42 := hx12_zero CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ rfl rfl
      have h24_1 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₁ = 0 := by rw [hθ.skew]; simp [h42.1]
      have h24_2 : (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₂ = 0 := by rw [hθ.skew]; simp [h42.2]
      ext <;> simp [h24_1, h24_2]
    have hθ_eq : θ = a03Cocycle
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₃
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₃
        (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₃
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂).x₄
        (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄).x₄
        (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄).x₄ := by
      conv_lhs => rw [hθ.eq_vec4SkewBilin]
      rw [hb12, hb13, hb14, hb23, hb24, hb34]
      rfl
    exact ⟨_, _, _, _, _, _, hθ_eq,
      (isPoissonCocycle_a03Cocycle_iff _ _ _ _ _ _).mp (hθ_eq ▸ hθ)⟩
  · rintro ⟨α₁, α₂, α₃, α₄, α₅, α₆, rfl, hq⟩
    exact (isPoissonCocycle_a03Cocycle_iff _ _ _ _ _ _).mpr hq

/-! ### 2. Explicit Constructor and Full Characterization of $\mathrm{Aut}(\mathcal{A}_{03})$ -/

private def autA03ToFun (σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ : ℂ) (x : A03) : A03 :=
  ⟨a₁₁ * x.x₁ - σ * a₂₁ * x.x₂,
   a₂₁ * x.x₁ + σ * a₁₁ * x.x₂,
   a₃₁ * x.x₁ + a₃₂ * x.x₂ + (a₁₁ ^ 2 + a₂₁ ^ 2) * x.x₃ + a₃₄ * x.x₄,
   a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₄₄ * x.x₄⟩

private noncomputable def autA03InvFun (σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ : ℂ) (y : A03) : A03 :=
  let s := a₁₁ ^ 2 + a₂₁ ^ 2
  let x₁ := s⁻¹ * (a₁₁ * y.x₁ + a₂₁ * y.x₂)
  let x₂ := s⁻¹ * (-σ * a₂₁ * y.x₁ + σ * a₁₁ * y.x₂)
  let x₄ := a₄₄⁻¹ * (y.x₄ - a₄₁ * x₁ - a₄₂ * x₂)
  let x₃ := s⁻¹ * (y.x₃ - a₃₁ * x₁ - a₃₂ * x₂ - a₃₄ * x₄)
  ⟨x₁, x₂, x₃, x₄⟩

/-- Explicit non-unital complex algebra automorphism of $\mathcal{A}_{03}$ with orientation sign
$\sigma \in \{1, -1\}$ (so $(a_{12}, a_{22}) = (-a_{21}, a_{11})$ for $\sigma = 1$ and
$(a_{12}, a_{22}) = (a_{21}, -a_{11})$ for $\sigma = -1$), $a_{11}^2 + a_{21}^2 \neq 0$, and
$a_{44} \neq 0$. -/
noncomputable def autA03 (σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ : ℂ)
    (hσ : σ = 1 ∨ σ = -1) (hs : a₁₁ ^ 2 + a₂₁ ^ 2 ≠ 0) (ha₄₄ : a₄₄ ≠ 0) : A03 ≃ₙₐ[ℂ] A03 :=
  mkNonUnitalAlgEquivOfLinear
    (autA03ToFun σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄)
    (autA03InvFun σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄)
    (fun x ↦ by
      dsimp only [autA03ToFun, autA03InvFun]
      set s := a₁₁ ^ 2 + a₂₁ ^ 2
      have hx₁ : s⁻¹ * (a₁₁ * (a₁₁ * x.x₁ - σ * a₂₁ * x.x₂) +
          a₂₁ * (a₂₁ * x.x₁ + σ * a₁₁ * x.x₂)) = x.x₁ := by
        have h : a₁₁ * (a₁₁ * x.x₁ - σ * a₂₁ * x.x₂) +
            a₂₁ * (a₂₁ * x.x₁ + σ * a₁₁ * x.x₂) = s * x.x₁ := by dsimp only [s]; ring
        rw [h, inv_mul_cancel_left₀ hs]
      have hx₂ : s⁻¹ * (-σ * a₂₁ * (a₁₁ * x.x₁ - σ * a₂₁ * x.x₂) +
          σ * a₁₁ * (a₂₁ * x.x₁ + σ * a₁₁ * x.x₂)) = x.x₂ := by
        have h : -σ * a₂₁ * (a₁₁ * x.x₁ - σ * a₂₁ * x.x₂) +
            σ * a₁₁ * (a₂₁ * x.x₁ + σ * a₁₁ * x.x₂) = s * x.x₂ := by
          dsimp only [s]; rcases hσ with rfl | rfl <;> ring
        rw [h, inv_mul_cancel_left₀ hs]
      ext <;> dsimp only
      · exact hx₁
      · exact hx₂
      · rw [hx₁, hx₂]
        have hx₄ : a₄₄⁻¹ * (a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₄₄ * x.x₄ - a₄₁ * x.x₁ - a₄₂ * x.x₂) =
            x.x₄ := by
          have h : a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₄₄ * x.x₄ - a₄₁ * x.x₁ - a₄₂ * x.x₂ =
              a₄₄ * x.x₄ := by ring
          rw [h, inv_mul_cancel_left₀ ha₄₄]
        rw [hx₄]
        have h : a₃₁ * x.x₁ + a₃₂ * x.x₂ + s * x.x₃ + a₃₄ * x.x₄ -
            a₃₁ * x.x₁ - a₃₂ * x.x₂ - a₃₄ * x.x₄ = s * x.x₃ := by ring
        rw [h, inv_mul_cancel_left₀ hs]
      · rw [hx₁, hx₂]
        have h : a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₄₄ * x.x₄ - a₄₁ * x.x₁ - a₄₂ * x.x₂ =
            a₄₄ * x.x₄ := by ring
        rw [h, inv_mul_cancel_left₀ ha₄₄])
    (fun y ↦ by
      dsimp only [autA03ToFun, autA03InvFun]
      set s := a₁₁ ^ 2 + a₂₁ ^ 2
      set x₁ := s⁻¹ * (a₁₁ * y.x₁ + a₂₁ * y.x₂)
      set x₂ := s⁻¹ * (-σ * a₂₁ * y.x₁ + σ * a₁₁ * y.x₂)
      set x₄ := a₄₄⁻¹ * (y.x₄ - a₄₁ * x₁ - a₄₂ * x₂)
      set x₃ := s⁻¹ * (y.x₃ - a₃₁ * x₁ - a₃₂ * x₂ - a₃₄ * x₄)
      ext <;> dsimp only
      · have h : a₁₁ * x₁ - σ * a₂₁ * x₂ = s⁻¹ * (s * y.x₁) := by
          dsimp only [x₁, x₂, s]; rcases hσ with rfl | rfl <;> ring
        rw [h, inv_mul_cancel_left₀ hs]
      · have h : a₂₁ * x₁ + σ * a₁₁ * x₂ = s⁻¹ * (s * y.x₂) := by
          dsimp only [x₁, x₂, s]; rcases hσ with rfl | rfl <;> ring
        rw [h, inv_mul_cancel_left₀ hs]
      · have h : s * x₃ = y.x₃ - a₃₁ * x₁ - a₃₂ * x₂ - a₃₄ * x₄ :=
          mul_inv_cancel_left₀ hs _
        rw [h]; ring
      · have h : a₄₄ * x₄ = y.x₄ - a₄₁ * x₁ - a₄₂ * x₂ :=
          mul_inv_cancel_left₀ ha₄₄ _
        rw [h]; ring)
    (fun x y ↦ by ext <;> simp [autA03ToFun] <;> ring)
    (fun c x ↦ by ext <;> simp [autA03ToFun] <;> ring)
    (fun x y ↦ by
      ext
      · simp [autA03ToFun]
      · simp [autA03ToFun]
      · simp only [CommAssoc4Vec.mul_a03, autA03ToFun]
        rcases hσ with rfl | rfl <;> ring
      · simp [autA03ToFun])

@[simp] theorem autA03_apply (σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ : ℂ)
    (hσ : σ = 1 ∨ σ = -1) (hs : a₁₁ ^ 2 + a₂₁ ^ 2 ≠ 0) (ha₄₄ : a₄₄ ≠ 0) (x : A03) :
    autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ x =
      ⟨a₁₁ * x.x₁ - σ * a₂₁ * x.x₂,
       a₂₁ * x.x₁ + σ * a₁₁ * x.x₂,
       a₃₁ * x.x₁ + a₃₂ * x.x₂ + (a₁₁ ^ 2 + a₂₁ ^ 2) * x.x₃ + a₃₄ * x.x₄,
       a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₄₄ * x.x₄⟩ := by
  simp [autA03, autA03ToFun]

/-- Complete matrix characterization of $\mathrm{Aut}(\mathcal{A}_{03})$: every automorphism
$\varphi \in \mathrm{Aut}(\mathcal{A}_{03})$ equals `autA03` for $\sigma \in \{1, -1\}$,
$a_{11}^2 + a_{21}^2 \neq 0$, and $a_{44} \neq 0$. -/
theorem exists_autA03_eq (φ : A03 ≃ₙₐ[ℂ] A03) :
    ∃ (σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ : ℂ)
      (hσ : σ = 1 ∨ σ = -1) (hs : a₁₁ ^ 2 + a₂₁ ^ 2 ≠ 0) (ha₄₄ : a₄₄ ≠ 0),
      φ = autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ := by
  let a₁₁ := (φ CommAssoc4Vec.e₁).x₁
  let a₂₁ := (φ CommAssoc4Vec.e₁).x₂
  let a₃₁ := (φ CommAssoc4Vec.e₁).x₃
  let a₄₁ := (φ CommAssoc4Vec.e₁).x₄
  let a₁₂ := (φ CommAssoc4Vec.e₂).x₁
  let a₂₂ := (φ CommAssoc4Vec.e₂).x₂
  let a₃₂ := (φ CommAssoc4Vec.e₂).x₃
  let a₄₂ := (φ CommAssoc4Vec.e₂).x₄
  let a₁₄ := (φ CommAssoc4Vec.e₄).x₁
  let a₂₄ := (φ CommAssoc4Vec.e₄).x₂
  let a₃₄ := (φ CommAssoc4Vec.e₄).x₃
  let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
  let s := a₁₁ ^ 2 + a₂₁ ^ 2
  have he₃ : φ CommAssoc4Vec.e₃ = ⟨0, 0, s, 0⟩ := by
    have hsq : (CommAssoc4Vec.e₁ : A03) * CommAssoc4Vec.e₁ = CommAssoc4Vec.e₃ := by ext <;> simp
    rw [← hsq, map_mul]
    ext <;> simp [s, a₁₁, a₂₁, sq]
  have hs : s ≠ 0 := by
    intro hs0
    have he₃0 : φ CommAssoc4Vec.e₃ = 0 := by rw [he₃, hs0]; rfl
    exact one_ne_zero (congrArg CommAssoc4Vec.x₃
      ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp he₃0))
  have he₂_sq : a₁₂ ^ 2 + a₂₂ ^ 2 = s := by
    have hsq : (CommAssoc4Vec.e₂ : A03) * CommAssoc4Vec.e₂ = CommAssoc4Vec.e₃ := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₃ (map_mul φ CommAssoc4Vec.e₂ CommAssoc4Vec.e₂)
    rw [hsq, he₃] at hm
    simpa [a₁₂, a₂₂, sq] using hm.symm
  have he₁₂ : a₁₁ * a₁₂ + a₂₁ * a₂₂ = 0 := by
    have h0 : (CommAssoc4Vec.e₁ : A03) * CommAssoc4Vec.e₂ = 0 := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₃ (map_mul φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂)
    rw [h0, map_zero] at hm
    simpa [a₁₁, a₂₁, a₁₂, a₂₂] using hm.symm
  let δ := a₁₁ * a₂₂ - a₂₁ * a₁₂
  let σ := s⁻¹ * δ
  have hδ_sq : δ ^ 2 = s ^ 2 := by
    dsimp only [δ, s]
    linear_combination (a₁₁ ^ 2 + a₂₁ ^ 2) * he₂_sq - (a₁₁ * a₁₂ + a₂₁ * a₂₂) * he₁₂
  have hsσ : s * σ = δ := mul_inv_cancel_left₀ hs δ
  have hδ : a₁₁ * a₂₂ - a₂₁ * a₁₂ = σ * s := by
    change δ = σ * s; rw [← hsσ, mul_comm]
  have hσ_sq : (σ - 1) * (σ + 1) = 0 := by
    have hsq : (s * σ) ^ 2 = s ^ 2 := by rw [hsσ, hδ_sq]
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linear_combination hsq
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases mul_eq_zero.mp hσ_sq with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have ha₁₂ : a₁₂ = -σ * a₂₁ := by
    apply mul_left_cancel₀ hs
    dsimp only [s] at hδ ⊢
    linear_combination a₁₁ * he₁₂ - a₂₁ * hδ
  have ha₂₂ : a₂₂ = σ * a₁₁ := by
    apply mul_left_cancel₀ hs
    dsimp only [s] at hδ ⊢
    linear_combination a₂₁ * he₁₂ + a₁₁ * hδ
  have he₁₄ : a₁₁ * a₁₄ + a₂₁ * a₂₄ = 0 := by
    have h0 : (CommAssoc4Vec.e₁ : A03) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₃ (map_mul φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄)
    rw [h0, map_zero] at hm
    simpa [a₁₁, a₂₁, a₁₄, a₂₄] using hm.symm
  have he₂₄ : a₁₂ * a₁₄ + a₂₂ * a₂₄ = 0 := by
    have h0 : (CommAssoc4Vec.e₂ : A03) * CommAssoc4Vec.e₄ = 0 := by ext <;> simp
    have hm := congrArg CommAssoc4Vec.x₃ (map_mul φ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄)
    rw [h0, map_zero] at hm
    simpa [a₁₂, a₂₂, a₁₄, a₂₄] using hm.symm
  have hσ_ne : σ ≠ 0 := by
    rcases hσ with h1 | h2
    · rw [h1]; exact one_ne_zero
    · rw [h2]; norm_num
  have ha₁₄ : a₁₄ = 0 := by
    rw [ha₁₂, ha₂₂] at he₂₄
    apply mul_left_cancel₀ (mul_ne_zero hσ_ne hs)
    dsimp only [s]
    linear_combination σ * a₁₁ * he₁₄ - a₂₁ * he₂₄
  have ha₂₄ : a₂₄ = 0 := by
    rw [ha₁₂, ha₂₂] at he₂₄
    apply mul_left_cancel₀ (mul_ne_zero hσ_ne hs)
    dsimp only [s]
    linear_combination σ * a₂₁ * he₁₄ + a₁₁ * he₂₄
  have he₁ : φ CommAssoc4Vec.e₁ = ⟨a₁₁, a₂₁, a₃₁, a₄₁⟩ := by ext <;> rfl
  have he₂ : φ CommAssoc4Vec.e₂ = ⟨-σ * a₂₁, σ * a₁₁, a₃₂, a₄₂⟩ := by
    ext <;> simp [a₁₂, a₂₂, a₃₂, a₄₂, ha₁₂, ha₂₂]
  have he₄ : φ CommAssoc4Vec.e₄ = ⟨0, 0, a₃₄, a₄₄⟩ := by
    ext <;> simp [a₁₄, a₂₄, a₃₄, a₄₄, ha₁₄, ha₂₄]
  have hφ_apply : ∀ x : A03, φ x =
      ⟨a₁₁ * x.x₁ - σ * a₂₁ * x.x₂,
       a₂₁ * x.x₁ + σ * a₁₁ * x.x₂,
       a₃₁ * x.x₁ + a₃₂ * x.x₂ + s * x.x₃ + a₃₄ * x.x₄,
       a₄₁ * x.x₁ + a₄₂ * x.x₂ + a₄₄ * x.x₄⟩ := fun x ↦ by
    conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he₁, he₂, he₃, he₄]
    ext <;> simp <;> ring
  have ha₄₄ : a₄₄ ≠ 0 := by
    intro h44
    have hv0 : φ ⟨0, 0, -(s⁻¹ * a₃₄), 1⟩ = 0 := by
      rw [hφ_apply]
      ext
      · simp
      · simp
      · simp only [CommAssoc4Vec.zero_x₃, mul_zero, add_zero, zero_add, mul_one]
        rw [mul_neg, mul_inv_cancel_left₀ hs, neg_add_cancel]
      · simp [h44]
    exact one_ne_zero (congrArg CommAssoc4Vec.x₄
      ((nonUnitalAlgEquiv_apply_eq_zero_iff φ).mp hv0))
  refine ⟨σ, a₁₁, a₂₁, a₃₁, a₃₂, a₃₄, a₄₁, a₄₂, a₄₄, hσ, hs, ha₄₄, ?_⟩
  ext x <;> rw [hφ_apply x, autA03_apply]

/-- Explicit coordinate description of any $\varphi \in \mathrm{Aut}(\mathcal{A}_{03})$, showing
both orientation branches $(a_{12}, a_{22}) = (-a_{21}, a_{11})$ and
$(a_{12}, a_{22}) = (a_{21}, -a_{11})$. -/
theorem autA03_characterization (φ : A03 ≃ₙₐ[ℂ] A03) :
    let a₁₁ := (φ CommAssoc4Vec.e₁).x₁
    let a₂₁ := (φ CommAssoc4Vec.e₁).x₂
    let a₁₂ := (φ CommAssoc4Vec.e₂).x₁
    let a₂₂ := (φ CommAssoc4Vec.e₂).x₂
    let a₄₄ := (φ CommAssoc4Vec.e₄).x₄
    φ CommAssoc4Vec.e₃ = (a₁₁ ^ 2 + a₂₁ ^ 2) • CommAssoc4Vec.e₃ ∧
    a₁₁ ^ 2 + a₂₁ ^ 2 ≠ 0 ∧
    a₄₄ ≠ 0 ∧
    ((a₁₂ = -a₂₁ ∧ a₂₂ = a₁₁) ∨ (a₁₂ = a₂₁ ∧ a₂₂ = -a₁₁)) := by
  obtain ⟨σ, b₁₁, b₂₁, b₃₁, b₃₂, b₃₄, b₄₁, b₄₂, b₄₄, hσ, hs, hb₄₄, rfl⟩ := exists_autA03_eq φ
  dsimp only
  have h1 : (autA03 σ b₁₁ b₂₁ b₃₁ b₃₂ b₃₄ b₄₁ b₄₂ b₄₄ hσ hs hb₄₄ CommAssoc4Vec.e₁).x₁ = b₁₁ := by
    simp
  have h2 : (autA03 σ b₁₁ b₂₁ b₃₁ b₃₂ b₃₄ b₄₁ b₄₂ b₄₄ hσ hs hb₄₄ CommAssoc4Vec.e₁).x₂ = b₂₁ := by
    simp
  have h4 : (autA03 σ b₁₁ b₂₁ b₃₁ b₃₂ b₃₄ b₄₁ b₄₂ b₄₄ hσ hs hb₄₄ CommAssoc4Vec.e₄).x₄ = b₄₄ := by
    simp
  rw [h1, h2, h4]
  refine ⟨by ext <;> simp, hs, hb₄₄, ?_⟩
  rcases hσ with rfl | rfl
  · left; simp
  · right; simp

/-! ### 3. Action Formula and Orbit Classification over $\mathcal{A}_{03}$ -/

private theorem actCocycle_a03Cocycle_eq_iff
    (α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : ℂ)
    (σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ : ℂ)
    (hσ : σ = 1 ∨ σ = -1) (hs : a₁₁ ^ 2 + a₂₁ ^ 2 ≠ 0) (ha₄₄ : a₄₄ ≠ 0) :
    actCocycle (a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆)
      (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄) =
      a03Cocycle β₁ β₂ β₃ β₄ β₅ β₆ ↔
      a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ CommAssoc4Vec.e₁)
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ CommAssoc4Vec.e₂) =
        autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ ⟨0, 0, β₁, β₄⟩ ∧
      a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ CommAssoc4Vec.e₁)
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ CommAssoc4Vec.e₄) =
        autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ ⟨0, 0, β₂, β₅⟩ ∧
      a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ CommAssoc4Vec.e₂)
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ CommAssoc4Vec.e₄) =
        autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄ ⟨0, 0, β₃, β₆⟩ := by
  set θ := a03Cocycle α₁ α₂ α₃ α₄ α₅ α₆
  set ϑ := a03Cocycle β₁ β₂ β₃ β₄ β₅ β₆
  set φ := autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄
  have hb12 : ϑ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨0, 0, β₁, β₄⟩ := by ext <;> simp [ϑ]
  have hb14 : ϑ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = ⟨0, 0, β₂, β₅⟩ := by ext <;> simp [ϑ]
  have hb24 : ϑ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, β₃, β₆⟩ := by ext <;> simp [ϑ]
  constructor
  · intro h
    have h12 := congrArg φ (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁ |>
      fun f ↦ congrFun (congrArg DFunLike.coe f) CommAssoc4Vec.e₂)
    have h14 := congrArg φ (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₁ |>
      fun f ↦ congrFun (congrArg DFunLike.coe f) CommAssoc4Vec.e₄)
    have h24 := congrArg φ (congrFun (congrArg DFunLike.coe h) CommAssoc4Vec.e₂ |>
      fun f ↦ congrFun (congrArg DFunLike.coe f) CommAssoc4Vec.e₄)
    simp only [actCocycle_apply, φ.apply_symm_apply, hb12, hb14, hb24] at h12 h14 h24
    exact ⟨h12, h14, h24⟩
  · rintro ⟨h12, h14, h24⟩
    have hself : ∀ x, actCocycle θ φ x x = 0 := fun x ↦ by
      rw [actCocycle_apply, a03Cocycle_self, map_zero]
    rw [eq_vec4SkewBilin_of_map_self (actCocycle θ φ) hself]
    have he3 : ∀ u : A03, θ u (φ CommAssoc4Vec.e₃) = 0 := fun u ↦ by ext <;> simp [θ, φ]
    have he3' : ∀ v : A03, θ (φ CommAssoc4Vec.e₃) v = 0 := fun v ↦ by ext <;> simp [θ, φ]
    have a13 : actCocycle θ φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = 0 := by
      rw [actCocycle_apply, he3, map_zero]
    have a23 : actCocycle θ φ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = 0 := by
      rw [actCocycle_apply, he3, map_zero]
    have a34 : actCocycle θ φ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = 0 := by
      rw [actCocycle_apply, he3', map_zero]
    have a12 : actCocycle θ φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = ⟨0, 0, β₁, β₄⟩ := by
      rw [actCocycle_apply, h12, φ.symm_apply_apply]
    have a14 : actCocycle θ φ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = ⟨0, 0, β₂, β₅⟩ := by
      rw [actCocycle_apply, h14, φ.symm_apply_apply]
    have a24 : actCocycle θ φ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, β₃, β₆⟩ := by
      rw [actCocycle_apply, h24, φ.symm_apply_apply]
    rw [a12, a13, a14, a23, a24, a34]
    rfl

private lemma eq_mul_I_or_neg_mul_I_of_add_sq_eq_zero {x y : ℂ} (h : x ^ 2 + y ^ 2 = 0) :
    y = Complex.I * x ∨ y = -Complex.I * x := by
  have hfac : (y - Complex.I * x) * (y + Complex.I * x) = 0 := by
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination h - x ^ 2 * hi
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by linear_combination h2)

private inductive A03Model : Type
  | p13 (α : ℂ) | p14 | p15 | p16 (α : ℂ) | p17 | p18 | p19 | p20 (α : ℂ)

private def A03Model.toPoissonModel4 : A03Model → PoissonModel4
  | .p13 α => .p4_13 α | .p14 => .p4_14 | .p15 => .p4_15 | .p16 α => .p4_16 α
  | .p17 => .p4_17 | .p18 => .p4_18 | .p19 => .p4_19 | .p20 α => .p4_20 α

private def A03Model.cocycle : A03Model → poissonTwoCocycles ℂ A03
  | .p13 α => cocycleP4_13 α | .p14 => cocycleP4_14 | .p15 => cocycleP4_15
  | .p16 α => cocycleP4_16 α | .p17 => cocycleP4_17 | .p18 => cocycleP4_18
  | .p19 => cocycleP4_19 | .p20 α => cocycleP4_20 α

private theorem A03Model.baseIndex_eq_two (k : A03Model) :
    k.toPoissonModel4.baseIndex = 2 := by
  cases k <;> rfl

private def A03Model.equivToAlg (k : A03Model) :
    WithPoissonBracket k.cocycle ≃ₚₐ[ℂ] k.toPoissonModel4.toAlg := by
  cases k <;> exact PoissonAlgEquiv.refl ℂ _

private theorem A03Model.toPoissonModel4_inj {k₁ k₂ : A03Model}
    (h : k₁.toPoissonModel4 = k₂.toPoissonModel4) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> cases h <;> rfl

private theorem exists_a03Model_of_baseIndex_eq_two {m : PoissonModel4} (hm : m.baseIndex = 2) :
    ∃ k : A03Model, m = k.toPoissonModel4 := by
  cases m with
  | p4_13 α => exact ⟨.p13 α, rfl⟩
  | p4_14 => exact ⟨.p14, rfl⟩
  | p4_15 => exact ⟨.p15, rfl⟩
  | p4_16 α => exact ⟨.p16 α, rfl⟩
  | p4_17 => exact ⟨.p17, rfl⟩
  | p4_18 => exact ⟨.p18, rfl⟩
  | p4_19 => exact ⟨.p19, rfl⟩
  | p4_20 α => exact ⟨.p20 α, rfl⟩
  | _ => cases hm

private structure A03Params where
  (α₁ α₂ α₃ α₄ α₅ α₆ : ℂ)

private noncomputable def A03Model.params : A03Model → A03Params
  | .p13 α => ⟨α, 0, 0, 0, 1, 0⟩
  | .p14 => ⟨0, 1, 0, 0, 0, 0⟩
  | .p15 => ⟨0, 1, 0, 1, 0, 0⟩
  | .p16 α => ⟨α, 0, 0, 0, 0, 0⟩
  | .p17 => ⟨0, 0, 0, 1, 0, 0⟩
  | .p18 => ⟨0, 1, Complex.I, 0, 0, 0⟩
  | .p19 => ⟨0, 1, Complex.I, 1, 0, 0⟩
  | .p20 α => ⟨α, 0, 0, 0, 1, Complex.I⟩

private theorem A03Model.cocycle_eq_a03Cocycle (k : A03Model) :
    k.cocycle.1 = a03Cocycle k.params.α₁ k.params.α₂ k.params.α₃ k.params.α₄ k.params.α₅
      k.params.α₆ := by
  cases k <;> dsimp only [A03Model.params, A03Model.cocycle]
  all_goals
    try rw [cocycleP4_13_val]
    try rw [cocycleP4_14_val]
    try rw [cocycleP4_15_val]
    try rw [cocycleP4_16_val]
    try rw [cocycleP4_17_val]
    try rw [cocycleP4_18_val]
    try rw [cocycleP4_19_val]
    try rw [cocycleP4_20_val]
    ext x y <;> simp [a03Cocycle_apply]

private theorem exists_a03Model_actCocycle (θ : poissonTwoCocycles ℂ A03) :
    ∃ (k : A03Model) (φ : A03 ≃ₙₐ[ℂ] A03), actCocycle θ.1 φ = k.cocycle.1 := by
  obtain ⟨α₁, α₂, α₃, α₄, α₅, α₆, hθ, hjac⟩ := (mem_poissonTwoCocycles_a03_iff θ.1).mp θ.2
  rw [hθ]
  by_cases h56 : α₅ ^ 2 + α₆ ^ 2 ≠ 0
  · let D := α₅ ^ 2 + α₆ ^ 2
    have hD1 : D * D⁻¹ = 1 := mul_inv_cancel₀ h56
    have hD_inv : (α₅ * D⁻¹) ^ 2 + (α₆ * D⁻¹) ^ 2 = D⁻¹ := by
      dsimp only [D] at hD1 ⊢; linear_combination D⁻¹ * hD1
    have hs : (α₅ * D⁻¹) ^ 2 + (α₆ * D⁻¹) ^ 2 ≠ 0 := by
      rw [hD_inv]; exact inv_ne_zero h56
    let α := -α₁ + α₄ * (α₂ * α₅ + α₃ * α₆) * D⁻¹
    refine ⟨.p13 α, autA03 (-1) (α₅ * D⁻¹) (α₆ * D⁻¹) 0 0 ((α₂ * α₅ + α₃ * α₆) * D⁻¹)
      0 (α₄ * D⁻¹) 1 (Or.inr rfl) hs one_ne_zero, ?_⟩
    rw [A03Model.cocycle_eq_a03Cocycle]
    dsimp only [A03Model.params]
    rw [actCocycle_a03Cocycle_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext
      · simp
      · simp
      · simp only [autA03_apply, a03Cocycle_x₃,
          CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
          CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄]
        rw [hD_inv]
        dsimp only [α, D] at hD1 ⊢
        linear_combination -D⁻¹ * α₁ * hD1
      · simp only [autA03_apply, a03Cocycle_x₄,
          CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
          CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄]
        ring
    · ext
      · simp
      · simp
      · simp; ring
      · simp only [autA03_apply, a03Cocycle_x₄,
          CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
          CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₄]
        dsimp only [D] at hD1 ⊢
        linear_combination hD1
    · ext
      · simp
      · simp
      · simp only [autA03_apply, a03Cocycle_x₃,
          CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄,
          CommAssoc4Vec.e₄_x₁, CommAssoc4Vec.e₄_x₂, CommAssoc4Vec.e₄_x₄]
        linear_combination D⁻¹ * hjac
      · simp; ring
  · push Not at h56
    by_cases h5 : α₅ = 0
    · have h6 : α₆ = 0 := sq_eq_zero (by rw [h5, sq, zero_mul, zero_add] at h56; exact h56)
      subst h5 h6
      by_cases h23 : α₂ ^ 2 + α₃ ^ 2 ≠ 0
      · let D := α₂ ^ 2 + α₃ ^ 2
        by_cases h4 : α₄ = 0
        · subst h4
          have hD_inv : (α₂ * D⁻¹) ^ 2 + (α₃ * D⁻¹) ^ 2 = D⁻¹ := by
            have h : (α₂ * D⁻¹) ^ 2 + (α₃ * D⁻¹) ^ 2 = D * D⁻¹ * D⁻¹ := by dsimp only [D]; ring
            rw [h, mul_inv_cancel₀ h23, one_mul]
          have hs : (α₂ * D⁻¹) ^ 2 + (α₃ * D⁻¹) ^ 2 ≠ 0 := by rw [hD_inv]; exact inv_ne_zero h23
          refine ⟨.p14, autA03 (-1) (α₂ * D⁻¹) (α₃ * D⁻¹) 0 0 0 0 (α₁ * D⁻¹) D⁻¹
            (Or.inr rfl) hs (inv_ne_zero h23), ?_⟩
          rw [A03Model.cocycle_eq_a03Cocycle]
          dsimp only [A03Model.params]
          rw [actCocycle_a03Cocycle_eq_iff]
          refine ⟨?_, ?_, ?_⟩
          · ext
            · simp
            · simp
            · simp only [autA03_apply, a03Cocycle_x₃,
                CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
                CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄]
              dsimp only [D]
              ring
            · simp
          · ext
            · simp
            · simp
            · simp; ring
            · simp
          · ext <;> simp; ring
        · let E := α₄ * D
          have hE : E ≠ 0 := mul_ne_zero h4 h23
          have hs : (α₂ * E⁻¹) ^ 2 + (α₃ * E⁻¹) ^ 2 ≠ 0 := by
            have h : (α₂ * E⁻¹) ^ 2 + (α₃ * E⁻¹) ^ 2 = D * (E⁻¹) ^ 2 := by dsimp only [D]; ring
            rw [h]; exact mul_ne_zero h23 (pow_ne_zero 2 (inv_ne_zero hE))
          refine ⟨.p15, autA03 1 (α₂ * E⁻¹) (α₃ * E⁻¹) 0 0 0 0 (-α₁ * E⁻¹) E⁻¹
            (Or.inl rfl) hs (inv_ne_zero hE), ?_⟩
          rw [A03Model.cocycle_eq_a03Cocycle]
          dsimp only [A03Model.params]
          rw [actCocycle_a03Cocycle_eq_iff]
          refine ⟨?_, ?_, ?_⟩
          · ext
            · simp
            · simp
            · simp; ring
            · simp only [autA03_apply, a03Cocycle_x₄,
                CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
                CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄]
              have h1 : (α₂ * E⁻¹ * (1 * (α₂ * E⁻¹)) - α₃ * E⁻¹ * (-1 * (α₃ * E⁻¹))) * α₄ =
                  (E * E⁻¹) * E⁻¹ := by dsimp only [E, D]; ring
              simpa [mul_inv_cancel₀ hE] using h1
          · ext
            · simp
            · simp
            · simp; ring
            · simp
          · ext <;> simp; ring
      · push Not at h23
        by_cases h2 : α₂ = 0
        · have h3 : α₃ = 0 := sq_eq_zero (by rw [h2, sq, zero_mul, zero_add] at h23; exact h23)
          subst h2 h3
          by_cases h4 : α₄ = 0
          · subst h4
            refine ⟨.p16 α₁, NonUnitalAlgEquiv.refl ℂ A03, ?_⟩
            rw [actCocycle_refl, (A03Model.p16 α₁).cocycle_eq_a03Cocycle]
            rfl
          · refine ⟨.p17, autA03 1 1 0 0 0 α₁ 0 0 α₄ (Or.inl rfl) (by norm_num) h4, ?_⟩
            rw [A03Model.cocycle_eq_a03Cocycle]
            dsimp only [A03Model.params]
            rw [actCocycle_a03Cocycle_eq_iff]
            refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)
        · have h3_cases := eq_mul_I_or_neg_mul_I_of_add_sq_eq_zero h23
          by_cases h4 : α₄ = 0
          · subst h4
            rcases h3_cases with rfl | rfl
            · refine ⟨.p18, autA03 1 α₂ 0 0 0 0 (-Complex.I * α₁) 0 1
                (Or.inl rfl) (by simpa using pow_ne_zero 2 h2) one_ne_zero, ?_⟩
              rw [A03Model.cocycle_eq_a03Cocycle]
              dsimp only [A03Model.params]
              rw [actCocycle_a03Cocycle_eq_iff]
              refine ⟨?_, ?_, ?_⟩
              · ext
                · simp
                · simp
                · simp only [autA03_apply, a03Cocycle_x₃,
                    CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
                    CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄]
                  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
                  linear_combination α₂ ^ 2 * α₁ * hi
                · simp
              · ext <;> simp; ring
              · ext <;> simp; ring
            · refine ⟨.p18, autA03 (-1) α₂ 0 0 0 0 (Complex.I * α₁) 0 1
                (Or.inr rfl) (by simpa using pow_ne_zero 2 h2) one_ne_zero, ?_⟩
              rw [A03Model.cocycle_eq_a03Cocycle]
              dsimp only [A03Model.params]
              rw [actCocycle_a03Cocycle_eq_iff]
              refine ⟨?_, ?_, ?_⟩
              · ext
                · simp
                · simp
                · simp only [autA03_apply, a03Cocycle_x₃,
                    CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
                    CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄]
                  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
                  linear_combination -α₂ ^ 2 * α₁ * hi
                · simp
              · ext <;> simp; ring
              · ext <;> simp; ring
          · let p := (α₂ * α₄)⁻¹
            have hp : p ≠ 0 := inv_ne_zero (mul_ne_zero h2 h4)
            have hp_eq : p * α₂ * α₄ = 1 := by
              dsimp only [p]; rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero h2 h4)]
            rcases h3_cases with rfl | rfl
            · refine ⟨.p19, autA03 1 p 0 0 0 (α₁ * p ^ 2) 0 0 (α₄ * p ^ 2)
                (Or.inl rfl) (by simpa using pow_ne_zero 2 hp)
                (mul_ne_zero h4 (pow_ne_zero 2 hp)), ?_⟩
              rw [A03Model.cocycle_eq_a03Cocycle]
              dsimp only [A03Model.params]
              rw [actCocycle_a03Cocycle_eq_iff]
              refine ⟨?_, ?_, ?_⟩
              · ext <;> simp <;> ring
              · ext
                · simp
                · simp
                · simp; linear_combination p ^ 2 * hp_eq
                · simp
              · ext
                · simp
                · simp
                · simp; linear_combination Complex.I * p ^ 2 * hp_eq
                · simp
            · refine ⟨.p19, autA03 (-1) (-p) 0 0 0 (-α₁ * p ^ 2) 0 0 (-α₄ * p ^ 2)
                (Or.inr rfl) (by simpa using pow_ne_zero 2 hp)
                (mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero 2 hp)), ?_⟩
              rw [A03Model.cocycle_eq_a03Cocycle]
              dsimp only [A03Model.params]
              rw [actCocycle_a03Cocycle_eq_iff]
              refine ⟨?_, ?_, ?_⟩
              · ext <;> simp <;> ring
              · ext
                · simp
                · simp
                · simp; linear_combination p ^ 2 * hp_eq
                · simp
              · ext
                · simp
                · simp
                · simp; linear_combination Complex.I * p ^ 2 * hp_eq
                · simp
    · rcases eq_mul_I_or_neg_mul_I_of_add_sq_eq_zero h56 with rfl | rfl
      · have h3 : α₃ = Complex.I * α₂ := by
          apply mul_left_cancel₀ h5
          linear_combination -hjac
        subst h3
        let α := α₁ - α₂ * α₄ * α₅⁻¹
        refine ⟨.p20 α, autA03 1 α₅⁻¹ 0 0 0 (α₂ * α₅⁻¹) 0 (-α₄ * (α₅⁻¹) ^ 2) 1
          (Or.inl rfl) (by simpa using pow_ne_zero 2 (inv_ne_zero h5)) one_ne_zero, ?_⟩
        rw [A03Model.cocycle_eq_a03Cocycle]
        dsimp only [A03Model.params]
        rw [actCocycle_a03Cocycle_eq_iff]
        refine ⟨?_, ?_, ?_⟩
        · ext
          · simp
          · simp
          · simp [α]; ring
          · simp; linear_combination -(α₅⁻¹) ^ 2 * α₄ * inv_mul_cancel₀ h5
        · ext
          · simp
          · simp
          · simp; ring
          · simp [inv_mul_cancel₀ h5]
        · ext
          · simp
          · simp
          · simp; ring
          · simp; linear_combination Complex.I * inv_mul_cancel₀ h5
      · have h3 : α₃ = -Complex.I * α₂ := by
          apply mul_left_cancel₀ h5
          linear_combination -hjac
        subst h3
        let α := -α₁ + α₂ * α₄ * α₅⁻¹
        refine ⟨.p20 α, autA03 (-1) α₅⁻¹ 0 0 0 (α₂ * α₅⁻¹) 0 (α₄ * (α₅⁻¹) ^ 2) 1
          (Or.inr rfl) (by simpa using pow_ne_zero 2 (inv_ne_zero h5)) one_ne_zero, ?_⟩
        rw [A03Model.cocycle_eq_a03Cocycle]
        dsimp only [A03Model.params]
        rw [actCocycle_a03Cocycle_eq_iff]
        refine ⟨?_, ?_, ?_⟩
        · ext
          · simp
          · simp
          · simp [α]; ring
          · simp; linear_combination (α₅⁻¹) ^ 2 * α₄ * inv_mul_cancel₀ h5
        · ext
          · simp
          · simp
          · simp; ring
          · simp [inv_mul_cancel₀ h5]
        · ext
          · simp
          · simp
          · simp; ring
          · simp; linear_combination Complex.I * inv_mul_cancel₀ h5

/-- Every complex Poisson algebra whose associative reduct is isomorphic to $\mathcal{A}_{03}$
is isomorphic as a complex Poisson algebra to `m.toAlg` for some `m : PoissonModel4` with
`m.baseIndex = 2` ($\mathcal{P}_{4,13}^\alpha, \dots, \mathcal{P}_{4,20}^\alpha$). -/
theorem exists_poissonModel4_equiv_of_base_a03 {P : Type*} [PoissonRing P] [PoissonAlgebra ℂ P]
    (e : P ≃ₙₐ[ℂ] A03) :
    ∃ m : PoissonModel4, m.baseIndex = 2 ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  obtain ⟨θ, ⟨eP⟩⟩ := exists_cocycle_poissonAlgEquiv_of_nonUnitalAlgEquiv e
  obtain ⟨k, φ, hφ⟩ := exists_a03Model_actCocycle θ
  have heq : Nonempty (WithPoissonBracket θ ≃ₚₐ[ℂ] WithPoissonBracket k.cocycle) :=
    (nonempty_withPoissonBracket_equiv_iff θ k.cocycle).mpr ⟨φ, hφ⟩
  rcases heq with ⟨eθ⟩
  exact ⟨k.toPoissonModel4, k.baseIndex_eq_two, ⟨eP.trans (eθ.trans k.equivToAlg)⟩⟩

/-! ### 4. Parameter Equivalence Theorems, Verified $\mathcal{P}_{4,20}^\alpha$ Counterexample, and
Pairwise Non-Isomorphism -/

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,13}^\alpha$:
$\mathcal{P}_{4,13}^\alpha \cong \mathcal{P}_{4,13}^\beta$ if and only if
$\alpha^2 = \beta^2$. -/
theorem p4_13_equiv_iff (α β : ℂ) :
    Nonempty (P4_13 α ≃ₚₐ[ℂ] P4_13 β) ↔ α ^ 2 = β ^ 2 := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hcα : (cocycleP4_13 α).1 = a03Cocycle α 0 0 0 1 0 :=
    (A03Model.p13 α).cocycle_eq_a03Cocycle
  have hcβ : (cocycleP4_13 β).1 = a03Cocycle β 0 0 0 1 0 :=
    (A03Model.p13 β).cocycle_eq_a03Cocycle
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨σ, a₁₁, a₂₁, a₃₁, a₃₂, a₃₄, a₄₁, a₄₂, a₄₄, hσ, hs, ha₄₄, rfl⟩ := exists_autA03_eq φ
    rw [hcα, hcβ, actCocycle_a03Cocycle_eq_iff] at hφ
    rcases hφ with ⟨h12, h14, h24⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have e14_4 : a₁₁ * a₄₄ = a₄₄ := by simpa using congrArg CommAssoc4Vec.x₄ h14
    have ha₁₁ : a₁₁ = 1 := mul_right_cancel₀ ha₄₄ (by linear_combination e14_4)
    have e24_4 : -σ * a₂₁ * a₄₄ = 0 := by simpa using congrArg CommAssoc4Vec.x₄ h24
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have ha₂₁ : a₂₁ = 0 := by
      have h1 : σ * a₂₁ = 0 := neg_eq_zero.mp
        (by simpa [neg_mul] using (mul_eq_zero.mp e24_4).resolve_right ha₄₄)
      exact (mul_eq_zero.mp h1).resolve_left hσ_ne
    have e14_3 : (0 : ℂ) = a₃₄ := by simpa [ha₁₁, ha₂₁] using congrArg CommAssoc4Vec.x₃ h14
    have e12_3 : σ * α = β := by
      simpa [ha₁₁, ha₂₁, ← e14_3] using congrArg CommAssoc4Vec.x₃ h12
    rw [← e12_3, mul_pow, hσ2, one_mul]
  · intro hsq
    have hfac : (β - α) * (β + α) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hab : α = β := (sub_eq_zero.mp h1).symm
      subst hab
      exact ⟨NonUnitalAlgEquiv.refl ℂ A03, actCocycle_refl _⟩
    · have hab : β = -α := eq_neg_of_add_eq_zero_left h2
      subst hab
      refine ⟨autA03 (-1) 1 0 0 0 0 0 0 1 (Or.inr rfl) (by norm_num) one_ne_zero, ?_⟩
      rw [hcα, hcβ, actCocycle_a03Cocycle_eq_iff]
      refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)

/-- Parameter isomorphism criterion for $\mathcal{P}_{4,16}^\alpha$:
$\mathcal{P}_{4,16}^\alpha \cong \mathcal{P}_{4,16}^\beta$ if and only if
$\alpha^2 = \beta^2$. -/
theorem p4_16_equiv_iff (α β : ℂ) :
    Nonempty (P4_16 α ≃ₚₐ[ℂ] P4_16 β) ↔ α ^ 2 = β ^ 2 := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hcα : (cocycleP4_16 α).1 = a03Cocycle α 0 0 0 0 0 :=
    (A03Model.p16 α).cocycle_eq_a03Cocycle
  have hcβ : (cocycleP4_16 β).1 = a03Cocycle β 0 0 0 0 0 :=
    (A03Model.p16 β).cocycle_eq_a03Cocycle
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨σ, a₁₁, a₂₁, a₃₁, a₃₂, a₃₄, a₄₁, a₄₂, a₄₄, hσ, hs, ha₄₄, rfl⟩ := exists_autA03_eq φ
    rw [hcα, hcβ, actCocycle_a03Cocycle_eq_iff] at hφ
    rcases hφ with ⟨h12, _, _⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have e12_3 : (a₁₁ * (σ * a₁₁) - a₂₁ * (-σ * a₂₁)) * α = (a₁₁ ^ 2 + a₂₁ ^ 2) * β := by
      simpa using congrArg CommAssoc4Vec.x₃ h12
    have hrel : σ * α = β := mul_left_cancel₀ hs (by linear_combination e12_3)
    rw [← hrel, mul_pow, hσ2, one_mul]
  · intro hsq
    have hfac : (β - α) * (β + α) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hab : α = β := (sub_eq_zero.mp h1).symm
      subst hab
      exact ⟨NonUnitalAlgEquiv.refl ℂ A03, actCocycle_refl _⟩
    · have hab : β = -α := eq_neg_of_add_eq_zero_left h2
      subst hab
      refine ⟨autA03 (-1) 1 0 0 0 0 0 0 1 (Or.inr rfl) (by norm_num) one_ne_zero, ?_⟩
      rw [hcα, hcβ, actCocycle_a03Cocycle_eq_iff]
      refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)

/-- Sharp parameter isomorphism criterion for $\mathcal{P}_{4,20}^\alpha$:
$\mathcal{P}_{4,20}^\alpha \cong \mathcal{P}_{4,20}^\beta$ if and only if $\alpha = \beta$. -/
theorem p4_20_equiv_iff (α β : ℂ) :
    Nonempty (P4_20 α ≃ₚₐ[ℂ] P4_20 β) ↔ α = β := by
  rw [nonempty_withPoissonBracket_equiv_iff]
  have hcα : (cocycleP4_20 α).1 = a03Cocycle α 0 0 0 1 Complex.I :=
    (A03Model.p20 α).cocycle_eq_a03Cocycle
  have hcβ : (cocycleP4_20 β).1 = a03Cocycle β 0 0 0 1 Complex.I :=
    (A03Model.p20 β).cocycle_eq_a03Cocycle
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨σ, a₁₁, a₂₁, a₃₁, a₃₂, a₃₄, a₄₁, a₄₂, a₄₄, hσ, hs, ha₄₄, rfl⟩ := exists_autA03_eq φ
    rw [hcα, hcβ, actCocycle_a03Cocycle_eq_iff] at hφ
    rcases hφ with ⟨h12, h14, h24⟩
    have e14_3 : (0 : ℂ) = a₃₄ := by simpa using congrArg CommAssoc4Vec.x₃ h14
    have ha₃₄ : a₃₄ = 0 := e14_3.symm
    have e14_4 : a₁₁ * a₄₄ + a₂₁ * a₄₄ * Complex.I = a₄₄ := by
      simpa using congrArg CommAssoc4Vec.x₄ h14
    have hsum : a₁₁ + Complex.I * a₂₁ = 1 :=
      mul_right_cancel₀ ha₄₄ (by linear_combination e14_4)
    have e24_4 : -σ * a₂₁ * a₄₄ + σ * a₁₁ * a₄₄ * Complex.I = a₄₄ * Complex.I := by
      simpa using congrArg CommAssoc4Vec.x₄ h24
    have hσ1 : σ = 1 := by
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      have h1 : (σ - 1) * Complex.I * a₄₄ = 0 := by
        linear_combination e24_4 - σ * Complex.I * a₄₄ * hsum + σ * a₂₁ * a₄₄ * hi
      have h2 : (σ - 1) * Complex.I = 0 := (mul_eq_zero.mp h1).resolve_right ha₄₄
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right Complex.I_ne_zero)
    have e12_3 : (a₁₁ ^ 2 + a₂₁ ^ 2) * α = (a₁₁ ^ 2 + a₂₁ ^ 2) * β := by
      have raw := congrArg CommAssoc4Vec.x₃ h12
      simp only [autA03_apply, a03Cocycle_x₃, ha₃₄, hσ1,
        CommAssoc4Vec.e₁_x₁, CommAssoc4Vec.e₁_x₂, CommAssoc4Vec.e₁_x₄,
        CommAssoc4Vec.e₂_x₁, CommAssoc4Vec.e₂_x₂, CommAssoc4Vec.e₂_x₄] at raw
      linear_combination raw
    exact mul_left_cancel₀ hs e12_3
  · rintro rfl
    exact ⟨NonUnitalAlgEquiv.refl ℂ A03, actCocycle_refl _⟩

/-- Explicit counterexample to $\mathcal{P}_{4,20}^\alpha \cong \mathcal{P}_{4,20}^\beta \iff
\alpha^2 = \beta^2$: $\alpha = 1$ and $\beta = -1$ satisfy $1^2 = (-1)^2$ and $1 \neq -1$, yet
$\mathcal{P}_{4,20}^1$ and $\mathcal{P}_{4,20}^{-1}$ are not isomorphic as complex Poisson
algebras. -/
theorem not_poissonAlgEquiv_p4_20_one_neg_one :
    (1 : ℂ) ^ 2 = (-1 : ℂ) ^ 2 ∧ (1 : ℂ) ≠ -1 ∧ IsEmpty (P4_20 1 ≃ₚₐ[ℂ] P4_20 (-1)) := by
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  exact ⟨by norm_num, hne, ⟨fun e ↦ hne ((p4_20_equiv_iff 1 (-1)).mp ⟨e⟩)⟩⟩

private theorem a03Model_inv_preserve {k₁ k₂ : A03Model}
    (h : Nonempty (WithPoissonBracket k₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket k₂.cocycle)) :
    ((k₁.params.α₅ = 0 ∧ k₁.params.α₆ = 0) ↔ (k₂.params.α₅ = 0 ∧ k₂.params.α₆ = 0)) ∧
    (k₁.params.α₅ ^ 2 + k₁.params.α₆ ^ 2 = 0 ↔ k₂.params.α₅ ^ 2 + k₂.params.α₆ ^ 2 = 0) ∧
    ((k₁.params.α₅ = 0 ∧ k₁.params.α₆ = 0 ∧ k₁.params.α₂ = 0 ∧ k₁.params.α₃ = 0) ↔
      (k₂.params.α₅ = 0 ∧ k₂.params.α₆ = 0 ∧ k₂.params.α₂ = 0 ∧ k₂.params.α₃ = 0)) ∧
    ((k₁.params.α₅ = 0 ∧ k₁.params.α₆ = 0 ∧ k₁.params.α₂ ^ 2 + k₁.params.α₃ ^ 2 = 0) ↔
      (k₂.params.α₅ = 0 ∧ k₂.params.α₆ = 0 ∧ k₂.params.α₂ ^ 2 + k₂.params.α₃ ^ 2 = 0)) ∧
    ((k₁.params.α₅ = 0 ∧ k₁.params.α₆ = 0 ∧ k₁.params.α₄ = 0) ↔
      (k₂.params.α₅ = 0 ∧ k₂.params.α₆ = 0 ∧ k₂.params.α₄ = 0)) := by
  have imp_dir : ∀ {m₁ m₂ : A03Model},
      Nonempty (WithPoissonBracket m₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket m₂.cocycle) →
      ((m₁.params.α₅ = 0 ∧ m₁.params.α₆ = 0) → (m₂.params.α₅ = 0 ∧ m₂.params.α₆ = 0)) ∧
      (m₁.params.α₅ ^ 2 + m₁.params.α₆ ^ 2 = 0 → m₂.params.α₅ ^ 2 + m₂.params.α₆ ^ 2 = 0) ∧
      ((m₁.params.α₅ = 0 ∧ m₁.params.α₆ = 0 ∧ m₁.params.α₂ = 0 ∧ m₁.params.α₃ = 0) →
        (m₂.params.α₅ = 0 ∧ m₂.params.α₆ = 0 ∧ m₂.params.α₂ = 0 ∧ m₂.params.α₃ = 0)) ∧
      ((m₁.params.α₅ = 0 ∧ m₁.params.α₆ = 0 ∧ m₁.params.α₂ ^ 2 + m₁.params.α₃ ^ 2 = 0) →
        (m₂.params.α₅ = 0 ∧ m₂.params.α₆ = 0 ∧ m₂.params.α₂ ^ 2 + m₂.params.α₃ ^ 2 = 0)) ∧
      ((m₁.params.α₅ = 0 ∧ m₁.params.α₆ = 0 ∧ m₁.params.α₄ = 0) →
        (m₂.params.α₅ = 0 ∧ m₂.params.α₆ = 0 ∧ m₂.params.α₄ = 0)) := by
    intro m₁ m₂ ⟨e⟩
    obtain ⟨φ, hφ⟩ := (nonempty_withPoissonBracket_equiv_iff m₁.cocycle m₂.cocycle).mp ⟨e⟩
    obtain ⟨σ, a₁₁, a₂₁, a₃₁, a₃₂, a₃₄, a₄₁, a₄₂, a₄₄, hσ, hs, ha₄₄, rfl⟩ :=
      exists_autA03_eq φ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set p₁ := m₁.params
    set p₂ := m₂.params
    have hact : actCocycle (a03Cocycle p₁.α₁ p₁.α₂ p₁.α₃ p₁.α₄ p₁.α₅ p₁.α₆)
        (autA03 σ a₁₁ a₂₁ a₃₁ a₃₂ a₃₄ a₄₁ a₄₂ a₄₄ hσ hs ha₄₄) =
        a03Cocycle p₂.α₁ p₂.α₂ p₂.α₃ p₂.α₄ p₂.α₅ p₂.α₆ := by
      rw [← m₁.cocycle_eq_a03Cocycle, ← m₂.cocycle_eq_a03Cocycle, hφ]
    rw [actCocycle_a03Cocycle_eq_iff] at hact
    rcases hact with ⟨h12, h14, h24⟩
    have e14_4 : a₁₁ * a₄₄ * p₁.α₅ + a₂₁ * a₄₄ * p₁.α₆ = a₄₄ * p₂.α₅ := by
      simpa using congrArg CommAssoc4Vec.x₄ h14
    have e24_4 : -σ * a₂₁ * a₄₄ * p₁.α₅ + σ * a₁₁ * a₄₄ * p₁.α₆ = a₄₄ * p₂.α₆ := by
      simpa using congrArg CommAssoc4Vec.x₄ h24
    have hb5 : p₂.α₅ = a₁₁ * p₁.α₅ + a₂₁ * p₁.α₆ :=
      mul_left_cancel₀ ha₄₄ (by linear_combination -e14_4)
    have hb6 : p₂.α₆ = σ * (a₁₁ * p₁.α₆ - a₂₁ * p₁.α₅) :=
      mul_left_cancel₀ ha₄₄ (by linear_combination -e24_4)
    have h56_zero : p₁.α₅ = 0 ∧ p₁.α₆ = 0 → p₂.α₅ = 0 ∧ p₂.α₆ = 0 := by
      rintro ⟨h5, h6⟩; exact ⟨by simp [hb5, h5, h6], by simp [hb6, h5, h6]⟩
    refine ⟨h56_zero, ?_, ?_, ?_, ?_⟩
    · intro hsq
      rw [hb5, hb6]
      linear_combination (a₁₁ ^ 2 + a₂₁ ^ 2) * hsq +
        (a₁₁ * p₁.α₆ - a₂₁ * p₁.α₅) ^ 2 * hσ2
    · rintro ⟨h5, h6, h2, h3⟩
      obtain ⟨hb50, hb60⟩ := h56_zero ⟨h5, h6⟩
      have e14_3 : (0 : ℂ) = (a₁₁ ^ 2 + a₂₁ ^ 2) * p₂.α₂ := by
        simpa [h2, h3, hb50] using congrArg CommAssoc4Vec.x₃ h14
      have e24_3 : (0 : ℂ) = (a₁₁ ^ 2 + a₂₁ ^ 2) * p₂.α₃ := by
        simpa [h2, h3, hb60] using congrArg CommAssoc4Vec.x₃ h24
      exact ⟨hb50, hb60, (mul_eq_zero.mp e14_3.symm).resolve_left hs,
        (mul_eq_zero.mp e24_3.symm).resolve_left hs⟩
    · rintro ⟨h5, h6, hsq23⟩
      obtain ⟨hb50, hb60⟩ := h56_zero ⟨h5, h6⟩
      have e14_3 : a₁₁ * a₄₄ * p₁.α₂ + a₂₁ * a₄₄ * p₁.α₃ = (a₁₁ ^ 2 + a₂₁ ^ 2) * p₂.α₂ := by
        simpa [hb50] using congrArg CommAssoc4Vec.x₃ h14
      have e24_3 : -σ * a₂₁ * a₄₄ * p₁.α₂ + σ * a₁₁ * a₄₄ * p₁.α₃ =
          (a₁₁ ^ 2 + a₂₁ ^ 2) * p₂.α₃ := by
        simpa [hb60] using congrArg CommAssoc4Vec.x₃ h24
      have hprod : (a₁₁ ^ 2 + a₂₁ ^ 2) ^ 2 * (p₂.α₂ ^ 2 + p₂.α₃ ^ 2) = 0 := by
        linear_combination
          -((a₁₁ * a₄₄ * p₁.α₂ + a₂₁ * a₄₄ * p₁.α₃) + (a₁₁ ^ 2 + a₂₁ ^ 2) * p₂.α₂) * e14_3 -
          ((-σ * a₂₁ * a₄₄ * p₁.α₂ + σ * a₁₁ * a₄₄ * p₁.α₃) +
            (a₁₁ ^ 2 + a₂₁ ^ 2) * p₂.α₃) * e24_3 +
          (a₁₁ ^ 2 + a₂₁ ^ 2) * a₄₄ ^ 2 * hsq23 +
          a₄₄ ^ 2 * (a₁₁ * p₁.α₃ - a₂₁ * p₁.α₂) ^ 2 * hσ2
      exact ⟨hb50, hb60, (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hs)⟩
    · rintro ⟨h5, h6, h4⟩
      obtain ⟨hb50, hb60⟩ := h56_zero ⟨h5, h6⟩
      have e12_4 : (0 : ℂ) = a₄₄ * p₂.α₄ := by
        simpa [h4, h5, h6] using congrArg CommAssoc4Vec.x₄ h12
      exact ⟨hb50, hb60, (mul_eq_zero.mp e12_4.symm).resolve_left ha₄₄⟩
  rcases h with ⟨e⟩
  have h12 := imp_dir ⟨e⟩
  have h21 := imp_dir ⟨e.symm⟩
  exact ⟨⟨h12.1, h21.1⟩, ⟨h12.2.1, h21.2.1⟩, ⟨h12.2.2.1, h21.2.2.1⟩,
    ⟨h12.2.2.2.1, h21.2.2.2.1⟩, ⟨h12.2.2.2.2, h21.2.2.2.2⟩⟩

private theorem a03Model_equiv_iff (k₁ k₂ : A03Model) :
    Nonempty (WithPoissonBracket k₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket k₂.cocycle) ↔
      (k₁ = k₂ ∨
        (∃ α β : ℂ, k₁ = .p13 α ∧ k₂ = .p13 β ∧ α ^ 2 = β ^ 2) ∨
        (∃ α β : ℂ, k₁ = .p16 α ∧ k₂ = .p16 β ∧ α ^ 2 = β ^ 2)) := by
  constructor
  · intro h
    obtain ⟨i1, i2, i3, i4, i5⟩ := a03Model_inv_preserve h
    cases k₁ <;> cases k₂
    all_goals try exact Or.inl rfl
    all_goals try (simp [A03Model.params] at i1 i2 i3 i4 i5; done)
    · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, (p4_13_equiv_iff _ _).mp h⟩)
    · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, (p4_16_equiv_iff _ _).mp h⟩)
    · exact Or.inl (congrArg A03Model.p20 ((p4_20_equiv_iff _ _).mp h))
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩)
    · exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · exact (p4_13_equiv_iff α β).mpr hab
    · exact (p4_16_equiv_iff α β).mpr hab

/-- Complete pairwise isomorphism and parameter equivalence theorem across all models over
$\mathcal{A}_{03}$ ($\mathcal{P}_{4,13}^\alpha, \dots, \mathcal{P}_{4,20}^\alpha$). -/
theorem poissonModel4_equiv_iff_of_base_a03 {m₁ m₂ : PoissonModel4}
    (h₁ : m₁.baseIndex = 2) (h₂ : m₂.baseIndex = 2) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔
      (m₁ = m₂ ∨
        (∃ α β : ℂ, m₁ = .p4_13 α ∧ m₂ = .p4_13 β ∧ α ^ 2 = β ^ 2) ∨
        (∃ α β : ℂ, m₁ = .p4_16 α ∧ m₂ = .p4_16 β ∧ α ^ 2 = β ^ 2)) := by
  obtain ⟨k₁, rfl⟩ := exists_a03Model_of_baseIndex_eq_two h₁
  obtain ⟨k₂, rfl⟩ := exists_a03Model_of_baseIndex_eq_two h₂
  have heq : Nonempty (k₁.toPoissonModel4.toAlg ≃ₚₐ[ℂ] k₂.toPoissonModel4.toAlg) ↔
      Nonempty (WithPoissonBracket k₁.cocycle ≃ₚₐ[ℂ] WithPoissonBracket k₂.cocycle) :=
    ⟨fun ⟨e⟩ ↦ ⟨k₁.equivToAlg.trans (e.trans k₂.equivToAlg.symm)⟩,
     fun ⟨e⟩ ↦ ⟨k₁.equivToAlg.symm.trans (e.trans k₂.equivToAlg)⟩⟩
  rw [heq, a03Model_equiv_iff]
  constructor
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩)
    · exact Or.inr (Or.inr ⟨α, β, rfl, rfl, hab⟩)
  · rintro (hm | ⟨α, β, hm1, hm2, hab⟩ | ⟨α, β, hm1, hm2, hab⟩)
    · exact Or.inl (A03Model.toPoissonModel4_inj hm)
    · exact Or.inr (Or.inl ⟨α, β, A03Model.toPoissonModel4_inj hm1,
        A03Model.toPoissonModel4_inj hm2, hab⟩)
    · exact Or.inr (Or.inr ⟨α, β, A03Model.toPoissonModel4_inj hm1,
        A03Model.toPoissonModel4_inj hm2, hab⟩)

end Papers.arxiv_2410_07957
