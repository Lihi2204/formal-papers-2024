module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine subtraction law on semigroups", arXiv:2401.06147 (v1),
   https://arxiv.org/abs/2401.06147. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06147.Auxiliary

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Preparatory Lemmas for the Kannappan-Sine Subtraction Law

Formalization of Section 4 of Ahmed Jafar, Omar Ajebbar, and Elhoucien Elqorachi,
*A Kannappan-sine subtraction law on semigroups* (`arXiv:2401.06147v1`):
* Lemma 4.1: if $(f, g)$ is a linearly independent solution of (1.3), then
  $f(z_0) = 0$.
* Lemma 4.2: fundamental coupling identity
  $g(\sigma(z_0)z_0)f(x\sigma(y)) = g(z_0)[f(x)g(y) - f(y)g(x)] + f(\sigma(z_0)z_0)g(x\sigma(y))$.
* Lemma 4.3: $g(z_0) \neq 0$, and $g(\sigma(z_0)z_0) = 0 \implies
  f(\sigma(z_0)z_0) \neq 0$.
* Case reductions reducing $(g, \gamma f)$, $(f, \beta g)$, and $(f - \alpha g, \delta g)$ to the
  classical sine subtraction law $F(x\sigma(y)) = F(x)G(y) - F(y)G(x)$.

## Main declarations

* `Papers.arxiv_2401_06147.lemma_4_1`: vanishing $f(z_0) = 0$ for linearly independent solutions.
* `Papers.arxiv_2401_06147.lemma_4_2`: fundamental relation (4.4).
* `Papers.arxiv_2401_06147.lemma_4_3_i`, `Papers.arxiv_2401_06147.lemma_4_3_ii`: nonvanishing
  of $g(z_0)$ and of $f(\sigma(z_0)z_0)$ when $g(\sigma(z_0)z_0) = 0$.
* `Papers.arxiv_2401_06147.sineSub_of_case1`, `Papers.arxiv_2401_06147.sineSub_of_subcase2_1`,
  `Papers.arxiv_2401_06147.sineSub_of_subcase2_2`: reductions to the sine subtraction law.

## Source correspondence

* `kannappan_sine_sub.tex`, Section 4 and Section 5.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_06147

open SemigroupFunctionalEquation

section Section4

variable {S : Type*} [Semigroup S]

omit [Semigroup S] in
private lemma linIndep_two_coeff_zero {f g : S → ℂ} (hli : LinearIndependent ℂ ![f, g])
    (a b : ℂ) (hab : ∀ x : S, a * f x + b * g x = 0) : a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ i : Fin 2, (![a, b] i) • (![f, g] i) = 0 := by
    ext x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hab x
  have h0 := hli ![a, b] hsum
  exact ⟨h0 0, h0 1⟩

/-- **Lemma 4.1**: Let $f, g : S \to \mathbb{C}$ be linearly independent solutions
of the Kannappan-sine subtraction law $f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x)$. Then
$f(z_0) = 0$. -/
theorem lemma_4_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g]) :
    f z₀ = 0 := by
  rw [isKannappanSineSubEq_iff] at hfg
  by_contra hfz₀
  -- Identity (4.1) /:
  -- -f z₀ * (g (x * σ y * z₀) + g x * g y) = f x * (g (y * σ z₀ * z₀) - g y * g z₀)
  have hn3 : ∀ x y : S,
      -f z₀ * (g (x * σ y * z₀) + g x * g y) = f x * (g (y * σ z₀ * z₀) - g y * g z₀) := by
    intro x y
    have h1 : f (x * σ (y * σ z₀ * z₀) * z₀) =
        (f x * g y - f y * g x) * g z₀ - f z₀ * g (x * σ y * z₀) := by
      have hid : x * σ (y * σ z₀ * z₀) * z₀ = x * σ y * z₀ * σ z₀ * z₀ := by
        rw [σ.map_mul (y * σ z₀) z₀, σ.map_mul y (σ z₀), hσ z₀]
        simp only [mul_assoc]
      rw [hid, hfg (x * σ y * z₀) z₀, hfg x y]
    have h2 : f (x * σ (y * σ z₀ * z₀) * z₀) =
        f x * g (y * σ z₀ * z₀) - (f y * g z₀ - f z₀ * g y) * g x := by
      rw [hfg x (y * σ z₀ * z₀), hfg y z₀]
    have heq : (f x * g y - f y * g x) * g z₀ - f z₀ * g (x * σ y * z₀) =
        f x * g (y * σ z₀ * z₀) - (f y * g z₀ - f z₀ * g y) * g x := by
      rw [← h1, h2]
    linear_combination heq
  let φ : S → ℂ := fun y ↦ -(g (y * σ z₀ * z₀) - g y * g z₀) / f z₀
  -- Identity (4.2) /: g(x * σ y * z₀) = -g x * g y + f x * φ y
  have hn4 : ∀ x y : S, g (x * σ y * z₀) = -g x * g y + f x * φ y := by
    intro x y
    have h := hn3 x y
    dsimp [φ]
    field_simp [hfz₀]
    linear_combination -h
  have hφ_rel : ∀ y : S, f z₀ * φ y = 2 * g y * g z₀ - f y * φ z₀ := by
    intro y
    have h := hn3 z₀ y
    rw [hn4 z₀ y, hn4 y z₀] at h
    have hmul : f z₀ * (f z₀ * φ y - (2 * g y * g z₀ - f y * φ z₀)) = 0 := by
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfz₀)
  let a : ℂ := -φ z₀ / f z₀
  let b : ℂ := 2 * g z₀ / f z₀
  have hφ_lin : ∀ y : S, φ y = a * f y + b * g y := by
    intro y
    have h := hφ_rel y
    dsimp [a, b]
    field_simp [hfz₀]
    linear_combination h
  have ha_val : a = -b ^ 2 / 4 := by
    have haz₀ := hφ_lin z₀
    have ha_mul : a * f z₀ = -φ z₀ := div_mul_cancel₀ (-φ z₀) hfz₀
    have hb_mul : b * g z₀ = 2 * g z₀ ^ 2 / f z₀ := by dsimp [b]; ring
    rw [ha_mul, hb_mul] at haz₀
    have h2φ : φ z₀ * f z₀ = g z₀ ^ 2 := by
      have h2φ' : 2 * φ z₀ = 2 * g z₀ ^ 2 / f z₀ := by linear_combination haz₀
      field_simp [hfz₀] at h2φ'
      exact h2φ'
    calc
      a = -(φ z₀ * f z₀) / f z₀ ^ 2 := by
        rw [show a = -φ z₀ / f z₀ from rfl, sq, ← div_div, neg_div (f z₀) (φ z₀ * f z₀),
          mul_div_cancel_right₀ _ hfz₀]
      _ = -(g z₀ ^ 2) / f z₀ ^ 2 := by rw [h2φ]
      _ = -b ^ 2 / 4 := by dsimp [b]; ring
  -- Identity (4.3) /
  have h132 : ∀ x y : S,
      g (x * σ y * z₀) = -g x * g y - b ^ 2 / 4 * f x * f y + b * f x * g y := by
    intro x y
    rw [hn4 x y, hφ_lin y, ha_val]
    ring
  -- Identity (4.4) / for h = -(g - (b/2) * f)
  let h : S → ℂ := fun x ↦ -(g x - b / 2 * f x)
  have hh_mul : IsKannappanMulEq σ z₀ h := by
    rw [isKannappanMulEq_iff]
    intro x y
    dsimp [h]
    rw [h132 x y, hfg x y]
    ring
  have hgz₀_cube : g (z₀ * σ z₀ * z₀) = 0 := by
    have h := hn3 z₀ z₀
    have hmul : -2 * f z₀ * g (z₀ * σ z₀ * z₀) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hfz₀)
  have hfz₀_cube : f (z₀ * σ z₀ * z₀) = 0 := by
    rw [hfg z₀ z₀]
    ring
  have hhz₀_cube : h (z₀ * σ z₀ * z₀) = 0 := by
    dsimp [h]
    rw [hgz₀_cube, hfz₀_cube]
    ring
  obtain ⟨χ, hχσ, hh_eq⟩ := (prop_3_1_ii hσ).mp hh_mul
  have hh_ne : h ≠ 0 := by
    intro hh0
    have := linIndep_two_coeff_zero hli (b / 2) (-1) (fun x ↦ by
      have hx := congr_fun hh0 x
      dsimp [h] at hx
      linear_combination hx)
    exact neg_ne_zero.mpr one_ne_zero this.2
  have hhz₀_ne : h z₀ ≠ 0 := (prop_3_1_i hσ hh_mul).mpr hh_ne
  have hχz₀_ne : χ z₀ ≠ 0 := by
    intro h0
    apply hhz₀_ne
    rw [hh_eq z₀, h0, zero_mul]
  have hχ_fourth : χ z₀ ^ 4 = 0 := by
    have h0 := hhz₀_cube
    rw [hh_eq (z₀ * σ z₀ * z₀), map_mul, map_mul, hχσ z₀] at h0
    calc
      χ z₀ ^ 4 = χ z₀ * (χ z₀ * χ z₀ * χ z₀) := by ring
      _ = 0 := h0
  exact pow_ne_zero 4 hχz₀_ne hχ_fourth

/-- **Lemma 4.2**: Let $f, g : S \to \mathbb{C}$ be linearly independent solutions
of (1.3). Then for all $x, y \in S$,
$$g(\sigma(z_0)z_0)\,f(x\sigma(y)) = g(z_0)\bigl[f(x)g(y) - f(y)g(x)\bigr] +
f(\sigma(z_0)z_0)\,g(x\sigma(y)).$$ -/
theorem lemma_4_2 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g]) (x y : S) :
    g (σ z₀ * z₀) * f (x * σ y) =
      g z₀ * (f x * g y - f y * g x) + f (σ z₀ * z₀) * g (x * σ y) := by
  have hfz₀ : f z₀ = 0 := lemma_4_1 hσ hfg hli
  rw [isKannappanSineSubEq_iff] at hfg
  have h1 : f (x * σ y * z₀ * σ z₀ * z₀) = (f x * g y - f y * g x) * g z₀ := by
    rw [hfg (x * σ y * z₀) z₀, hfg x y, hfz₀, zero_mul, sub_zero]
  have h2 : f (x * σ y * z₀ * σ z₀ * z₀) =
      f (x * σ y) * g (σ z₀ * z₀) - f (σ z₀ * z₀) * g (x * σ y) := by
    have hid : x * σ y * z₀ * σ z₀ * z₀ = x * σ y * σ (σ z₀ * z₀) * z₀ := by
      rw [σ.map_mul (σ z₀) z₀, hσ z₀]
      simp only [mul_assoc]
    rw [hid, hfg (x * σ y) (σ z₀ * z₀)]
  rw [h2] at h1
  linear_combination h1

/-- **Lemma 4.3 (i)**: For any linearly independent solution $(f, g)$ of (1.3),
we have $g(z_0) \neq 0$. -/
theorem lemma_4_3_i {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g]) :
    g z₀ ≠ 0 := by
  have hfz₀ : f z₀ = 0 := lemma_4_1 hσ hfg hli
  rw [isKannappanSineSubEq_iff] at hfg
  intro hgz₀
  have hxy_zero : ∀ x y : S, f x * g (y * z₀) - f (y * z₀) * g x = 0 := by
    intro x y
    have h1 : f (x * σ (y * z₀) * z₀) = f x * g (y * z₀) - f (y * z₀) * g x :=
      hfg x (y * z₀)
    have h2 : f (x * σ (y * z₀) * z₀) = 0 := by
      have hid : x * σ (y * z₀) * z₀ = x * σ y * σ z₀ * z₀ := by
        rw [σ.map_mul y z₀]
        simp only [mul_assoc]
      rw [hid, hfg (x * σ y) z₀, hgz₀, hfz₀, mul_zero, zero_mul, sub_self]
    rw [← h1, h2]
  have hyz₀_zero : ∀ y : S, f (y * z₀) = 0 ∧ g (y * z₀) = 0 := by
    intro y
    have h := linIndep_two_coeff_zero hli (g (y * z₀)) (-f (y * z₀)) (fun x ↦ by
      have hx := hxy_zero x y
      linear_combination hx)
    exact ⟨neg_eq_zero.mp h.2, h.1⟩
  have hfg_zero : ∀ x y : S, f x * g y - f y * g x = 0 := by
    intro x y
    rw [← hfg x y]
    exact (hyz₀_zero (x * σ y)).1
  have hfg_all : ∀ x y : S, g y * f x + (-f y) * g x = 0 := fun x y ↦ by
    have hx := hfg_zero x y
    linear_combination hx
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, g y₀ ≠ 0 := by
    by_contra! hg0
    exact one_ne_zero (linIndep_two_coeff_zero hli 0 1 (fun x ↦ by simp [hg0 x])).2
  exact hy₀ (linIndep_two_coeff_zero hli (g y₀) (-f y₀) (fun x ↦ hfg_all x y₀)).1

/-- **Lemma 4.3 (ii)**: For any linearly independent solution $(f, g)$ of (1.3),
if $g(\sigma(z_0)z_0) = 0$, then $f(\sigma(z_0)z_0) \neq 0$. -/
theorem lemma_4_3_ii {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g])
    (hgσz₀ : g (σ z₀ * z₀) = 0) :
    f (σ z₀ * z₀) ≠ 0 := by
  have hgz₀ : g z₀ ≠ 0 := lemma_4_3_i hσ hfg hli
  have hr8 := lemma_4_2 hσ hfg hli
  intro hfσz₀
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, g y₀ ≠ 0 := ⟨z₀, hgz₀⟩
  have hdep := linIndep_two_coeff_zero hli (g y₀) (-f y₀) (fun x ↦ by
    have h := hr8 x y₀
    rw [hgσz₀, hfσz₀, zero_mul, zero_mul, add_zero] at h
    have hsub : f x * g y₀ - f y₀ * g x = 0 := (mul_eq_zero.mp h.symm).resolve_left hgz₀
    linear_combination hsub)
  exact hy₀ hdep.1

/-- Reduction in Case 1 ($g(\sigma(z_0)z_0) = 0$): setting $\gamma = g(z_0)/f(\sigma(z_0)z_0)$,
the pair $(g, \gamma f)$ satisfies the sine subtraction law (1.1). -/
theorem sineSub_of_case1 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g])
    (hgσz₀ : g (σ z₀ * z₀) = 0) (x y : S) :
    let γ : ℂ := g z₀ / f (σ z₀ * z₀)
    g (x * σ y) = g x * (γ * f y) - g y * (γ * f x) := by
  have hfσz₀ : f (σ z₀ * z₀) ≠ 0 := lemma_4_3_ii hσ hfg hli hgσz₀
  have h := lemma_4_2 hσ hfg hli x y
  rw [hgσz₀, zero_mul] at h
  dsimp only
  field_simp [hfσz₀]
  linear_combination -h

/-- Reduction in Subcase 2.1 ($g(\sigma(z_0)z_0) \neq 0$ and $f(\sigma(z_0)z_0) = 0$): setting
$\beta = g(z_0)/g(\sigma(z_0)z_0)$, the pair $(f, \beta g)$ satisfies the sine subtraction
law (1.1). -/
theorem sineSub_of_subcase2_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g])
    (hgσz₀ : g (σ z₀ * z₀) ≠ 0) (hfσz₀ : f (σ z₀ * z₀) = 0) (x y : S) :
    let β : ℂ := g z₀ / g (σ z₀ * z₀)
    f (x * σ y) = f x * (β * g y) - f y * (β * g x) := by
  have h := lemma_4_2 hσ hfg hli x y
  rw [hfσz₀, zero_mul, add_zero] at h
  dsimp only
  field_simp [hgσz₀]
  linear_combination h

/-- Reduction in Subcase 2.2 ($g(\sigma(z_0)z_0) \neq 0$ and $f(\sigma(z_0)z_0) \neq 0$): setting
$\delta = g(z_0)/g(\sigma(z_0)z_0)$ and $\alpha = f(\sigma(z_0)z_0)/g(\sigma(z_0)z_0)$, the pair
$(f - \alpha g, \delta g)$ satisfies the sine subtraction law (1.1). -/
theorem sineSub_of_subcase2_2 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) (hli : LinearIndependent ℂ ![f, g])
    (hgσz₀ : g (σ z₀ * z₀) ≠ 0) (x y : S) :
    let δ : ℂ := g z₀ / g (σ z₀ * z₀)
    let α : ℂ := f (σ z₀ * z₀) / g (σ z₀ * z₀)
    (f (x * σ y) - α * g (x * σ y)) =
      (f x - α * g x) * (δ * g y) - (f y - α * g y) * (δ * g x) := by
  have h := lemma_4_2 hσ hfg hli x y
  dsimp only
  field_simp [hgσz₀]
  linear_combination g (σ z₀ * z₀) * h

end Section4

end Papers.arxiv_2401_06147
