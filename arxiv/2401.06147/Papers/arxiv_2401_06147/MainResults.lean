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

public import Papers.arxiv_2401_06147.Preparatory

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Main Theorems: Classification of Solutions of Equations (1.3) and (1.5)

Formalization of Sections 5 and 6 of Ahmed Jafar, Omar Ajebbar, and Elhoucien Elqorachi,
*A Kannappan-sine subtraction law on semigroups* (`arXiv:2401.06147v1`):
* **Theorem 5.1**: complete classification (both necessity and sufficiency) of
  all complex-valued solutions $(f, g)$ of the Kannappan-sine subtraction law
  $$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) \qquad (x, y \in S),$$
  together with continuity of $\chi, \chi \circ \sigma, A, \rho$ when $S$ is a topological
  semigroup and $f, g \in C(S)$.
* **Theorem 6.1**: complete classification (both necessity and sufficiency) of all complex-valued
  solutions $(f, g)$ of the $\lambda$-shifted variant ($\lambda \in \mathbb{C}^*$)
  $$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) + \lambda\,g(x\,\sigma(y)\,z_0)
  \qquad (x, y \in S),$$
  together with the corresponding continuity conclusion on topological semigroups.

## Main declarations

* `Papers.arxiv_2401_06147.theorem_5_1_sufficiency`: every pair in families (1)–(7) solves (1.3).
* `Papers.arxiv_2401_06147.theorem_5_1_necessity`: every solution of (1.3) lies in (1)–(7).
* `Papers.arxiv_2401_06147.theorem_5_1`: full equivalence for Theorem 5.1.
* `Papers.arxiv_2401_06147.theorem_5_1_continuous`: continuity conclusion of Theorem 5.1.
* `Papers.arxiv_2401_06147.theorem_6_1_sufficiency`: every pair in families (1)–(8) solves (1.5).
* `Papers.arxiv_2401_06147.theorem_6_1_necessity`: every solution of (1.5) lies in (1)–(8).
* `Papers.arxiv_2401_06147.theorem_6_1`: full equivalence for Theorem 6.1.
* `Papers.arxiv_2401_06147.theorem_6_1_continuous`: continuity conclusion of Theorem 6.1.

## Source correspondence

* `kannappan_sine_sub.tex`, Sections 5–6.

## Formalization Notes

* Theorem 5.1(7) and Theorem 6.1(8) use the sharp condition `ebanksPsi χ A ρ ≠ 0` (covering the
  $\alpha = 0, A = 0, \rho \neq 0$ solutions derived in the proof of Subcase 2.1(ii)), and
  Theorem 6.1(6) repairs the printed `2bβ` typo to `2bδ` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_06147

open SemigroupFunctionalEquation

section Helpers

variable {S : Type*} [Semigroup S]

omit [Semigroup S] in
private lemma linIndep_swap_scale {F G : S → ℂ} (hli : LinearIndependent ℂ ![F, G])
    {c : ℂ} (hc : c ≠ 0) : LinearIndependent ℂ ![G, c • F] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro a ha
  have ha' : ∑ i : Fin 2, (![c * a 1, a 0] i) • (![F, G] i) = 0 := by
    ext x
    have hx := congr_fun ha x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  have h0 := hli ![c * a 1, a 0] ha'
  intro i
  fin_cases i
  · exact h0 1
  · exact (mul_eq_zero.mp (h0 0)).resolve_left hc

omit [Semigroup S] in
private lemma linIndep_scale_second {F G : S → ℂ} (hli : LinearIndependent ℂ ![F, G])
    {c : ℂ} (hc : c ≠ 0) : LinearIndependent ℂ ![F, c • G] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro a ha
  have ha' : ∑ i : Fin 2, (![a 0, c * a 1] i) • (![F, G] i) = 0 := by
    ext x
    have hx := congr_fun ha x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  have h0 := hli ![a 0, c * a 1] ha'
  intro i
  fin_cases i
  · exact h0 0
  · exact (mul_eq_zero.mp (h0 1)).resolve_left hc

omit [Semigroup S] in
private lemma linIndep_sub_scale {F G : S → ℂ} (hli : LinearIndependent ℂ ![F, G])
    (a : ℂ) {d : ℂ} (hd : d ≠ 0) : LinearIndependent ℂ ![F - a • G, d • G] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hc' : ∑ i : Fin 2, (![c 0, d * c 1 - a * c 0] i) • (![F, G] i) = 0 := by
    ext x
    have hx := congr_fun hc x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.sub_apply] at hx ⊢
    linear_combination hx
  have h0 := hli ![c 0, d * c 1 - a * c 0] hc'
  have hc0 : c 0 = 0 := h0 0
  have hc1 : c 1 = 0 := by
    have h2 : d * c 1 - a * c 0 = 0 := h0 1
    rw [hc0, mul_zero, sub_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hd
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private lemma exp_pair_coeffs {σ : S ≃* S} (hσ : Function.Involutive σ) {χ : S →ₙ* ℂ}
    (hχ : IsExponential χ) (hχσ : ∃ x : S, χ (σ x) ≠ χ x) (p q : ℂ)
    (heq : ∀ x y : S, p * χ (x * y) + q * χ (σ (x * y)) = 0) :
    p = 0 ∧ q = 0 := by
  let χ' : S →ₙ* ℂ := χ.comp σ.toMulHom
  have hχ'_exp : IsExponential χ' := hχ.comp_mulEquiv σ
  have hinj : Function.Injective ![χ, χ'] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hχσ
      exact hx₀ (DFunLike.congr_fun hij x₀).symm
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hχσ
      exact hx₀ (DFunLike.congr_fun hij x₀)
    · rfl
  have hli := linearIndependent_exponentials ![χ, χ']
    (fun i ↦ by fin_cases i <;> assumption) hinj
  rw [Fintype.linearIndependent_iff] at hli
  rw [isExponential_iff] at hχ
  obtain ⟨u₀, hu₀⟩ := hχ
  by_cases hp : p = 0
  · refine ⟨hp, ?_⟩
    have h1 := heq (σ u₀) (σ u₀)
    rw [hp, zero_mul, zero_add, σ.map_mul, χ.map_mul, hσ u₀, mul_eq_zero] at h1
    exact h1.resolve_right (mul_ne_zero hu₀ hu₀)
  have hσu₀ : χ (σ u₀) ≠ 0 := by
    intro h0
    have h1 := heq u₀ u₀
    rw [χ.map_mul u₀ u₀, σ.map_mul u₀ u₀, χ.map_mul (σ u₀) (σ u₀), h0, zero_mul, mul_zero,
      add_zero, mul_eq_zero] at h1
    exact hp (h1.resolve_right (mul_ne_zero hu₀ hu₀))
  have hsum : ∑ i : Fin 2, (![p * χ u₀, q * χ (σ u₀)] i) •
      (fun x : S ↦ (![χ, χ'] i) x) = 0 := by
    ext y
    have hy := heq u₀ y
    rw [χ.map_mul u₀ y, σ.map_mul u₀ y, χ.map_mul (σ u₀) (σ y)] at hy
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change p * χ u₀ * χ y + q * χ (σ u₀) * χ (σ y) = 0
    linear_combination hy
  have hcoeffs := hli ![p * χ u₀, q * χ (σ u₀)] hsum
  exact ⟨(mul_eq_zero.mp (hcoeffs 0)).resolve_right hu₀,
    (mul_eq_zero.mp (hcoeffs 1)).resolve_right hσu₀⟩

private lemma add_exp_compl_coeffs {χ : S →ₙ* ℂ} {A : S → ℂ}
    (hA : IsAddHomOn (nullSpace χ)ᶜ A) (hAne : ∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0)
    (p q : ℂ) (heq : ∀ x ∈ (nullSpace χ)ᶜ, p * χ x + q * (χ x * A x) = 0) :
    p = 0 ∧ q = 0 := by
  rw [isAddHomOn_iff] at hA
  obtain ⟨x₀, hx₀, hAx₀⟩ := hAne
  have hx₀_ne : χ x₀ ≠ 0 := (mem_compl_nullSpace_iff χ x₀).mp hx₀
  have hx₀sq : x₀ * x₀ ∈ (nullSpace χ)ᶜ := mul_mem_compl_nullSpace χ hx₀ hx₀
  have hx₀sq_ne : χ (x₀ * x₀) ≠ 0 := (mem_compl_nullSpace_iff χ (x₀ * x₀)).mp hx₀sq
  have h1 : p + q * A x₀ = 0 := by
    have h := heq x₀ hx₀
    have hmul : χ x₀ * (p + q * A x₀) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hx₀_ne
  have h2 : p + 2 * q * A x₀ = 0 := by
    have h := heq (x₀ * x₀) hx₀sq
    rw [hA x₀ hx₀ x₀ hx₀] at h
    have hmul : χ (x₀ * x₀) * (p + 2 * q * A x₀) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hx₀sq_ne
  have hqA : q * A x₀ = 0 := by linear_combination h2 - h1
  have hq : q = 0 := (mul_eq_zero.mp hqA).resolve_right hAx₀
  have hp : p = 0 := by
    rw [hq, zero_mul, add_zero] at h1
    exact h1
  exact ⟨hp, hq⟩

end Helpers

section Section5

variable {S : Type*} [Semigroup S]

/-- **Theorem 5.1 (Sufficiency)**: Every pair $(f, g)$ belonging to any of the
seven solution families (1)–(7) satisfies the Kannappan-sine subtraction law (1.3). -/
theorem theorem_5_1_sufficiency {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hsol : KannappanSineSubSol1 f g ∨ KannappanSineSubSol2 z₀ f g ∨
      KannappanSineSubSol3 σ z₀ f g ∨ KannappanSineSubSol4 σ z₀ f g ∨
      KannappanSineSubSol5 σ z₀ f g ∨ KannappanSineSubSol6 σ z₀ f g ∨
      KannappanSineSubSol7 σ z₀ f g) :
    IsKannappanSineSubEq σ z₀ f g := by
  rw [isKannappanSineSubEq_iff]
  rcases hsol with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1)
    subst h1
    intro x y
    simp
  · -- (2)
    obtain ⟨_, _, hvanish, κ, hg⟩ := h2
    intro x y
    rw [hvanish _ (mul_apply_mul_mem_shiftMulSq_univ σ z₀ x y), hg x, hg y]
    ring
  · -- (3)
    obtain ⟨γ, b, c, χ, hγ, _, hc1, hcm1, _, _, hχz₀, hχσz₀, hf, hg⟩ := h3
    have hc1_ne : 1 + c ≠ 0 := fun h ↦ hcm1 (by linear_combination h)
    have hcm1_ne : 1 - c ≠ 0 := fun h ↦ hc1 (by linear_combination -h)
    intro x y
    rw [hf (x * σ y * z₀), hf x, hf y, hg x, hg y,
      χ.map_mul (x * σ y) z₀, χ.map_mul x (σ y),
      σ.map_mul (x * σ y) z₀, σ.map_mul x (σ y), hσ y,
      χ.map_mul (σ x * y) (σ z₀), χ.map_mul (σ x) y, hχz₀, hχσz₀]
    field_simp [hγ, hc1_ne, hcm1_ne]
    ring
  · -- (4)
    obtain ⟨β, b, c, χ, hβ, _, _, _, hχz₀, hχσz₀, hf, hg⟩ := h4
    intro x y
    rw [hf (x * σ y * z₀), hf x, hf y, hg x, hg y,
      χ.map_mul (x * σ y) z₀, χ.map_mul x (σ y),
      σ.map_mul (x * σ y) z₀, σ.map_mul x (σ y), hσ y,
      χ.map_mul (σ x * y) (σ z₀), χ.map_mul (σ x) y, hχz₀, hχσz₀]
    field_simp [hβ]
    ring
  · -- (5)
    obtain ⟨α, δ, b, c, χ, _, hδ, _, hne1, hne2, _, _, hχz₀, hχσz₀, hf, hg⟩ := h5
    have hden1 : α * (1 + c) + 2 * b * δ ≠ 0 := fun h ↦ hne2 (by linear_combination h)
    have hden2 : α * (c - 1) + 2 * b * δ ≠ 0 := fun h ↦ hne1 (by linear_combination -h)
    intro x y
    rw [hf (x * σ y * z₀), hf x, hf y, hg x, hg y,
      χ.map_mul (x * σ y) z₀, χ.map_mul x (σ y),
      σ.map_mul (x * σ y) z₀, σ.map_mul x (σ y), hσ y,
      χ.map_mul (σ x * y) (σ z₀), χ.map_mul (σ x) y, hχz₀, hχσz₀]
    field_simp [hδ, hden1, hden2]
    ring
  · -- (6)
    obtain ⟨γ, c, χ, A, ρ, _, hc, hdata, _, hχσ, hAσ, hρσ, hχz₀, hAz₀, hf, hg⟩ := h6
    have hz₀_compl : z₀ ∈ (nullSpace χ)ᶜ := by
      rw [mem_compl_nullSpace_iff, hχz₀]
      exact div_ne_zero (by norm_num) hc
    have hΨz₀ : ebanksPsi χ A ρ z₀ = 1 / c ^ 2 := by
      rw [ebanksPsi_of_not_mem_nullSpace hz₀_compl, hAz₀, hχz₀]
      field_simp [hc]
    intro x y
    rw [hf (x * σ y * z₀), hf x, hf y, hg x, hg y,
      χ.map_mul (x * σ y) z₀, χ.map_mul x (σ y), hχσ y,
      ebanksPsi_mul hdata (x * σ y) z₀,
      ebanksPsi_sineSubtraction hσ hdata hχσ hAσ hρσ x y,
      χ.map_mul x (σ y), hχσ y, hχz₀, hΨz₀]
    field_simp [hc]
    ring
  · -- (7)
    obtain ⟨α, c, δ, χ, A, ρ, hδ, had, hdata, _, hχσ, hAσ, hρσ, hχz₀, hAz₀, hf, hg⟩ := h7
    have hz₀_compl : z₀ ∈ (nullSpace χ)ᶜ := by
      rw [mem_compl_nullSpace_iff, hχz₀]
      exact one_div_ne_zero had
    have hΨz₀ : ebanksPsi χ A ρ z₀ = -α / (α * c + δ) ^ 2 := by
      rw [ebanksPsi_of_not_mem_nullSpace hz₀_compl, hAz₀, hχz₀]
      field_simp [had]
    intro x y
    rw [hf (x * σ y * z₀), hf x, hf y, hg x, hg y,
      χ.map_mul (x * σ y) z₀, χ.map_mul x (σ y), hχσ y,
      ebanksPsi_mul hdata (x * σ y) z₀,
      ebanksPsi_sineSubtraction hσ hdata hχσ hAσ hρσ x y,
      χ.map_mul x (σ y), hχσ y, hχz₀, hΨz₀]
    field_simp [hδ, had]
    ring

/-- **Theorem 5.1 (Necessity)**: Every solution $(f, g)$ of the Kannappan-sine
subtraction law (1.3) belongs to at least one of the seven solution families (1)–(7). -/
theorem theorem_5_1_necessity {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ}
    (hfg : IsKannappanSineSubEq σ z₀ f g) :
    KannappanSineSubSol1 f g ∨ KannappanSineSubSol2 z₀ f g ∨
      KannappanSineSubSol3 σ z₀ f g ∨ KannappanSineSubSol4 σ z₀ f g ∨
      KannappanSineSubSol5 σ z₀ f g ∨ KannappanSineSubSol6 σ z₀ f g ∨
      KannappanSineSubSol7 σ z₀ f g := by
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  by_cases hli : LinearIndependent ℂ ![f, g]
  · -- Linearly independent case: Lemmas 4.1–4.3 apply
    have hfz₀ : f z₀ = 0 := lemma_4_1 hσ hfg hli
    have hgz₀ : g z₀ ≠ 0 := lemma_4_3_i hσ hfg hli
    by_cases hgσz₀ : g (σ z₀ * z₀) = 0
    · -- Case 1: g(σ z₀ * z₀) = 0
      have hfσz₀ : f (σ z₀ * z₀) ≠ 0 := lemma_4_3_ii hσ hfg hli hgσz₀
      let γ : ℂ := g z₀ / f (σ z₀ * z₀)
      have hγ_ne : γ ≠ 0 := div_ne_zero hgz₀ hfσz₀
      have hli1 : LinearIndependent ℂ ![g, γ • f] := linIndep_swap_scale hli hγ_ne
      have heq1 : ∀ x y : S, g (x * σ y) = g x * (γ * f y) - g y * (γ * f x) :=
        sineSub_of_case1 hσ hfg hli hgσz₀
      rcases sineSubtraction_classification hσ hli1 heq1 with
        ⟨b, c, χ, hb, hχ_exp, hχσ_ne, hg_form, hγf_form⟩ |
        ⟨c, χ, A, ρ, hdata, hΨ_ne, hχσ, hAσ, hρσ, hg_form, hγf_form⟩
      · -- Subcase 1(i) -> Family (3)
        have hf_form : ∀ x : S,
            f x = (χ x + χ (σ x)) / (2 * γ) + c * (χ x - χ (σ x)) / (2 * γ) := by
          intro x
          have h := hγf_form x
          change γ * f x = (χ x + χ (σ x)) / 2 + c * (χ x - χ (σ x)) / 2 at h
          field_simp [hγ_ne] at h ⊢
          linear_combination h
        have hrel : ∀ x y : S,
            ((1 + c) * χ z₀ + 2 * b) * χ (x * y) +
              ((1 - c) * χ (σ z₀) - 2 * b) * χ (σ (x * y)) = 0 := by
          intro x y
          have h0 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg x (σ y)
          rw [hσ y, hf_form (x * y * z₀), hf_form x, hf_form (σ y),
            hg_form x, hg_form (σ y), hσ y,
            χ.map_mul (x * y) z₀, σ.map_mul (x * y) z₀,
            χ.map_mul (σ (x * y)) (σ z₀), χ.map_mul x y, σ.map_mul x y,
            χ.map_mul (σ x) (σ y)] at h0
          have hmul : (((1 + c) * χ z₀ + 2 * b) * χ (x * y) +
              ((1 - c) * χ (σ z₀) - 2 * b) * χ (σ (x * y))) / (2 * γ) = 0 := by
            rw [χ.map_mul x y, σ.map_mul x y, χ.map_mul (σ x) (σ y)]
            linear_combination h0
          exact (div_eq_zero_iff.mp hmul).resolve_right (mul_ne_zero (by norm_num) hγ_ne)
        obtain ⟨hc_eq1, hc_eq2⟩ := exp_pair_coeffs hσ hχ_exp hχσ_ne _ _ hrel
        have hc1 : c ≠ 1 := by
          rintro rfl
          have : -2 * b = 0 := by linear_combination hc_eq2
          exact hb (by linear_combination -(1 / 2 : ℂ) * this)
        have hcm1 : c ≠ -1 := by
          rintro rfl
          have : 2 * b = 0 := by linear_combination hc_eq1
          exact hb (by linear_combination (1 / 2 : ℂ) * this)
        have hc1_ne : 1 + c ≠ 0 := fun h ↦ hcm1 (by linear_combination h)
        have hcm1_ne : 1 - c ≠ 0 := fun h ↦ hc1 (by linear_combination -h)
        refine Or.inr (Or.inr (Or.inl ⟨γ, b, c, χ, hγ_ne, hb, hc1, hcm1, hχ_exp, hχσ_ne,
          ?_, ?_, hf_form, hg_form⟩))
        · field_simp [hc1_ne]
          linear_combination hc_eq1
        · field_simp [hcm1_ne]
          linear_combination hc_eq2
      · -- Subcase 1(ii) -> Family (6)
        have hf_form : ∀ x : S, f x = γ⁻¹ * (χ x + c * ebanksPsi χ A ρ x) := by
          intro x
          have h := hγf_form x
          change γ * f x = χ x + c * ebanksPsi χ A ρ x at h
          field_simp [hγ_ne] at h ⊢
          linear_combination h
        clear_value γ
        have hz₀_compl : z₀ ∈ (nullSpace χ)ᶜ := by
          by_cases hz₀_null : z₀ ∈ nullSpace χ
          · have hχz₀0 : χ z₀ = 0 := (mem_nullSpace_iff χ z₀).mp hz₀_null
            by_cases hz₀_prime : z₀ ∈ ebanksPrimeSet χ
            · exfalso
              have hgz : g z₀ = ρ z₀ := by
                rw [hg_form z₀, ebanksPsi_of_mem_ebanksPrimeSet hz₀_prime]
              have hfz : γ * f z₀ = c * ρ z₀ := by
                have h := hγf_form z₀
                change γ * f z₀ = χ z₀ + c * ebanksPsi χ A ρ z₀ at h
                rw [ebanksPsi_of_mem_ebanksPrimeSet hz₀_prime, hχz₀0, zero_add] at h
                exact h
              rw [hfz₀, mul_zero] at hfz
              have hc0 : c = 0 := (mul_eq_zero.mp hfz.symm).resolve_right (hgz ▸ hgz₀)
              have hfz_sq : γ * f (σ z₀ * z₀) = 0 := by
                have h := hγf_form (σ z₀ * z₀)
                change γ * f (σ z₀ * z₀) = χ (σ z₀ * z₀) + c * ebanksPsi χ A ρ (σ z₀ * z₀) at h
                rw [hc0, zero_mul, add_zero, map_mul, hχσ z₀, hχz₀0, mul_zero] at h
                exact h
              exact mul_ne_zero hγ_ne hfσz₀ hfz_sq
            · exfalso
              apply hgz₀
              rw [hg_form z₀, ebanksPsi_of_mem_nullSpace_diff ⟨hz₀_null, hz₀_prime⟩]
          · exact hz₀_null
        have hz₀_ne : χ z₀ ≠ 0 := (mem_compl_nullSpace_iff χ z₀).mp hz₀_compl
        rw [isEbanksExtension_iff] at hdata
        have hrel : ∀ u ∈ (nullSpace χ)ᶜ,
            ((1 + c * A z₀) * χ z₀) * χ u + (2 * (c * χ z₀ + 1)) * (χ u * A u) = 0 := by
          intro u hu
          have h1 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg u (σ u)
          have hA_add := (isAddHomOn_iff (nullSpace χ)ᶜ A).mp hdata.2.1
          rw [hσ u, hf_form (u * u * z₀), hf_form u, hf_form (σ u),
            hg_form u, hg_form (σ u),
            ebanksPsi_of_not_mem_nullSpace (mul_mem_compl_nullSpace χ
              (mul_mem_compl_nullSpace χ hu hu) hz₀_compl),
            ebanksPsi_of_not_mem_nullSpace hu,
            ebanksPsi_of_not_mem_nullSpace (mulEquiv_mem_compl_nullSpace hχσ hu),
            hA_add (u * u) (mul_mem_compl_nullSpace χ hu hu) z₀ hz₀_compl,
            hA_add u hu u hu,
            χ.map_mul (u * u) z₀, χ.map_mul u u, hχσ u, hAσ u hu] at h1
          have hu_ne : χ u ≠ 0 := (mem_compl_nullSpace_iff χ u).mp hu
          have hmul : γ⁻¹ * (χ u * (((1 + c * A z₀) * χ z₀) * χ u +
              (2 * (c * χ z₀ + 1)) * (χ u * A u))) = 0 := by
            linear_combination h1
          have hinner := (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hγ_ne)
          exact (mul_eq_zero.mp hinner).resolve_left hu_ne
        have hAne : ∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0 := by
          by_contra! hA0
          have h := hrel z₀ hz₀_compl
          simp only [hA0 z₀ hz₀_compl, mul_zero, add_zero, one_mul, mul_eq_zero,
            or_self] at h
          exact hz₀_ne h
        obtain ⟨hc_eq1, hc_eq2⟩ := add_exp_compl_coeffs hdata.2.1 hAne _ _ hrel
        have hc2 : c * χ z₀ + 1 = 0 :=
          (mul_eq_zero.mp hc_eq2).resolve_left two_ne_zero
        have hc_ne : c ≠ 0 := by
          rintro rfl
          simp at hc2
        have hχz₀ : χ z₀ = -1 / c := by
          field_simp [hc_ne]
          linear_combination hc2
        have hAz₀ : A z₀ = -1 / c := by
          have h1 : 1 + c * A z₀ = 0 := (mul_eq_zero.mp hc_eq1).resolve_right hz₀_ne
          field_simp [hc_ne]
          linear_combination h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨γ⁻¹, c, χ, A, ρ, inv_ne_zero hγ_ne, hc_ne,
            (isEbanksExtension_iff χ A ρ).mpr hdata, hAne, hχσ, hAσ, hρσ,
            hχz₀, hAz₀, hf_form, hg_form⟩)))))
    · -- Case 2: g(σ z₀ * z₀) ≠ 0
      by_cases hfσz₀ : f (σ z₀ * z₀) = 0
      · -- Subcase 2.1: f(σ z₀ * z₀) = 0
        let β : ℂ := g z₀ / g (σ z₀ * z₀)
        have hβ_ne : β ≠ 0 := div_ne_zero hgz₀ hgσz₀
        have hli2 : LinearIndependent ℂ ![f, β • g] := linIndep_scale_second hli hβ_ne
        have heq2 : ∀ x y : S, f (x * σ y) = f x * (β * g y) - f y * (β * g x) :=
          sineSub_of_subcase2_1 hσ hfg hli hgσz₀ hfσz₀
        clear_value β
        rcases sineSubtraction_classification hσ hli2 heq2 with
          ⟨b, c, χ, hb, hχ_exp, hχσ_ne, hf_form, hβg_form⟩ |
          ⟨c, χ, A, ρ, hdata, hΨ_ne, hχσ, hAσ, hρσ, hf_form, hβg_form⟩
        · -- Subcase 2.1(i) -> Family (4)
          have hg_form : ∀ x : S,
              g x = (χ x + χ (σ x)) / (2 * β) + c * (χ x - χ (σ x)) / (2 * β) := by
            intro x
            have h := hβg_form x
            change β * g x = (χ x + χ (σ x)) / 2 + c * (χ x - χ (σ x)) / 2 at h
            field_simp [hβ_ne] at h ⊢
            linear_combination h
          have hrel : ∀ x y : S,
              (β * χ z₀ - 1) * χ (x * y) + (1 - β * χ (σ z₀)) * χ (σ (x * y)) = 0 := by
            intro x y
            have h0 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg x (σ y)
            rw [hσ y, hf_form (x * y * z₀), hf_form x, hf_form (σ y),
              hg_form x, hg_form (σ y), hσ y,
              χ.map_mul (x * y) z₀, σ.map_mul (x * y) z₀,
              χ.map_mul (σ (x * y)) (σ z₀), χ.map_mul x y, σ.map_mul x y,
              χ.map_mul (σ x) (σ y)] at h0
            rw [χ.map_mul x y, σ.map_mul x y, χ.map_mul (σ x) (σ y)]
            have h2 : 2 * ((β * χ z₀ - 1) * (χ x * χ y) +
                (1 - β * χ (σ z₀)) * (χ (σ x) * χ (σ y))) = 0 := by
              field_simp [hβ_ne] at h0 ⊢
              linear_combination h0
            exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
          obtain ⟨hc_eq1, hc_eq2⟩ := exp_pair_coeffs hσ hχ_exp hχσ_ne _ _ hrel
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨β, b, c, χ, hβ_ne, hb, hχ_exp, hχσ_ne,
            ?_, ?_, hf_form, hg_form⟩)))
          · field_simp [hβ_ne]
            linear_combination hc_eq1
          · field_simp [hβ_ne]
            linear_combination -hc_eq2
        · -- Subcase 2.1(ii) -> Family (7) with α = 0, δ = β
          have hg_form : ∀ x : S, g x = (χ x + c * ebanksPsi χ A ρ x) / β := by
            intro x
            have h := hβg_form x
            change β * g x = χ x + c * ebanksPsi χ A ρ x at h
            field_simp [hβ_ne] at h ⊢
            linear_combination h
          have hΨz₀ : ebanksPsi χ A ρ z₀ = 0 := by
            rw [← hf_form z₀, hfz₀]
          have hχz₀_ne : χ z₀ ≠ 0 := by
            have h := hβg_form z₀
            change β * g z₀ = χ z₀ + c * ebanksPsi χ A ρ z₀ at h
            rw [hΨz₀, mul_zero, add_zero] at h
            rw [← h]
            exact mul_ne_zero hβ_ne hgz₀
          have hz₀_compl : z₀ ∈ (nullSpace χ)ᶜ :=
            (mem_compl_nullSpace_iff χ z₀).mpr hχz₀_ne
          have hAz₀ : A z₀ = 0 := by
            have h := hΨz₀
            rw [ebanksPsi_of_not_mem_nullSpace hz₀_compl] at h
            exact (mul_eq_zero.mp h).resolve_right hχz₀_ne
          rw [isEbanksExtension_iff] at hdata
          have hχz₀_eq : χ z₀ = 1 / β := by
            rcases ebanksPsi_ne_zero_iff.mp hΨ_ne with ⟨u₀, hu₀, hAu₀⟩ | ⟨p₀, hp₀, hρp₀⟩
            · have h0 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg u₀ (σ u₀)
              have hA_add := (isAddHomOn_iff (nullSpace χ)ᶜ A).mp hdata.2.1
              rw [hσ u₀, hf_form (u₀ * u₀ * z₀), hf_form u₀, hf_form (σ u₀),
                hg_form u₀, hg_form (σ u₀),
                ebanksPsi_of_not_mem_nullSpace (mul_mem_compl_nullSpace χ
                  (mul_mem_compl_nullSpace χ hu₀ hu₀) hz₀_compl),
                ebanksPsi_of_not_mem_nullSpace hu₀,
                ebanksPsi_of_not_mem_nullSpace (mulEquiv_mem_compl_nullSpace hχσ hu₀),
                hA_add (u₀ * u₀) (mul_mem_compl_nullSpace χ hu₀ hu₀) z₀ hz₀_compl,
                hA_add u₀ hu₀ u₀ hu₀, hAz₀, add_zero,
                χ.map_mul (u₀ * u₀) z₀, χ.map_mul u₀ u₀, hχσ u₀, hAσ u₀ hu₀] at h0
              have hu₀_ne : χ u₀ ≠ 0 := (mem_compl_nullSpace_iff χ u₀).mp hu₀
              have h0' := congr_arg (· * β) h0
              have h2 : (2 * A u₀ * χ u₀ ^ 2) * (χ z₀ * β - 1) = 0 := by
                linear_combination (norm := skip) h0'
                field_simp [hβ_ne]
                ring
              have h3 := (mul_eq_zero.mp h2).resolve_left
                (mul_ne_zero (mul_ne_zero two_ne_zero hAu₀) (pow_ne_zero 2 hu₀_ne))
              field_simp [hβ_ne]
              linear_combination h3
            · have hp₀_prod : p₀ * σ z₀ ∈ ebanksPrimeSet χ :=
                mul_mem_ebanksPrimeSet_right χ hp₀
                  (mulEquiv_mem_compl_nullSpace hχσ hz₀_compl)
              have hp₀_mem : p₀ * σ z₀ * z₀ ∈ ebanksPrimeSet χ :=
                mul_mem_ebanksPrimeSet_right χ hp₀_prod hz₀_compl
              have h0 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg p₀ z₀
              rw [hf_form (p₀ * σ z₀ * z₀), hf_form p₀, hf_form z₀, hg_form z₀,
                ebanksPsi_of_mem_ebanksPrimeSet hp₀_mem,
                ebanksPsi_of_mem_ebanksPrimeSet hp₀,
                (hdata.2.2.2 (p₀ * σ z₀) hp₀_prod z₀ hz₀_compl).1,
                (hdata.2.2.2 p₀ hp₀ (σ z₀) (mulEquiv_mem_compl_nullSpace hχσ hz₀_compl)).1,
                hχσ z₀, hΨz₀] at h0
              have hmul : ρ p₀ * χ z₀ * (χ z₀ - 1 / β) = 0 := by
                field_simp [hβ_ne] at h0 ⊢
                linear_combination h0
              have h1 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hρp₀ hχz₀_ne)
              exact sub_eq_zero.mp h1
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨0, c, β, χ, A, ρ, hβ_ne, ?_, (isEbanksExtension_iff χ A ρ).mpr hdata,
              hΨ_ne, hχσ, hAσ, hρσ, ?_, ?_, ?_, hg_form⟩)))))
          · simpa using hβ_ne
          · simpa using hχz₀_eq
          · simp [hAz₀]
          · intro x
            rw [hf_form x]
            field_simp [hβ_ne]
            ring
      · -- Subcase 2.2: f(σ z₀ * z₀) ≠ 0
        let δ : ℂ := g z₀ / g (σ z₀ * z₀)
        let α : ℂ := f (σ z₀ * z₀) / g (σ z₀ * z₀)
        have hδ_ne : δ ≠ 0 := div_ne_zero hgz₀ hgσz₀
        have hα_ne : α ≠ 0 := div_ne_zero hfσz₀ hgσz₀
        have hli3 : LinearIndependent ℂ ![f - α • g, δ • g] := linIndep_sub_scale hli α hδ_ne
        have heq3 : ∀ x y : S,
            (f (x * σ y) - α * g (x * σ y)) =
              (f x - α * g x) * (δ * g y) - (f y - α * g y) * (δ * g x) :=
          sineSub_of_subcase2_2 hσ hfg hli hgσz₀
        clear_value δ α
        rcases sineSubtraction_classification hσ hli3 heq3 with
          ⟨b, c, χ, hb, hχ_exp, hχσ_ne, hsub_form, hδg_form⟩ |
          ⟨c, χ, A, ρ, hdata, hΨ_ne, hχσ, hAσ, hρσ, hsub_form, hδg_form⟩
        · -- Subcase 2.2(i) -> Family (5)
          have hg_form : ∀ x : S,
              g x = (χ x + χ (σ x)) / (2 * δ) + c * (χ x - χ (σ x)) / (2 * δ) := by
            intro x
            have h := hδg_form x
            change δ * g x = (χ x + χ (σ x)) / 2 + c * (χ x - χ (σ x)) / 2 at h
            field_simp [hδ_ne] at h ⊢
            linear_combination h
          have hf_form : ∀ x : S,
              f x = α * (χ x + χ (σ x)) / (2 * δ) +
                (α * c + 2 * b * δ) * (χ x - χ (σ x)) / (2 * δ) := by
            intro x
            have h1 := hsub_form x
            change f x - α * g x = b * (χ x - χ (σ x)) at h1
            rw [hg_form x] at h1
            field_simp [hδ_ne] at h1 ⊢
            linear_combination h1
          have hrel : ∀ x y : S,
              (2 * δ * (2 * b - (α * (1 + c) + 2 * b * δ) * χ z₀)) * χ (x * y) +
                (2 * δ * (-(2 * b + (α * (1 - c) - 2 * b * δ) * χ (σ z₀)))) *
                  χ (σ (x * y)) = 0 := by
            intro x y
            have h0 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg x (σ y)
            rw [hσ y, hf_form (x * y * z₀), hf_form x, hf_form (σ y),
              hg_form x, hg_form (σ y), hσ y,
              χ.map_mul (x * y) z₀, σ.map_mul (x * y) z₀,
              χ.map_mul (σ (x * y)) (σ z₀), χ.map_mul x y, σ.map_mul x y,
              χ.map_mul (σ x) (σ y)] at h0
            rw [χ.map_mul x y, σ.map_mul x y, χ.map_mul (σ x) (σ y)]
            field_simp [hδ_ne] at h0 ⊢
            linear_combination -h0
          obtain ⟨hc_eq1_raw, hc_eq2_raw⟩ := exp_pair_coeffs hσ hχ_exp hχσ_ne _ _ hrel
          have hc_eq1 : 2 * b - (α * (1 + c) + 2 * b * δ) * χ z₀ = 0 :=
            (mul_eq_zero.mp hc_eq1_raw).resolve_left (mul_ne_zero two_ne_zero hδ_ne)
          have hc_eq2 : -(2 * b + (α * (1 - c) - 2 * b * δ) * χ (σ z₀)) = 0 :=
            (mul_eq_zero.mp hc_eq2_raw).resolve_left (mul_ne_zero two_ne_zero hδ_ne)
          have hden1 : α * (1 + c) + 2 * b * δ ≠ 0 := by
            intro h
            rw [h, zero_mul, sub_zero] at hc_eq1
            exact mul_ne_zero (by norm_num) hb hc_eq1
          have hden2 : α * (c - 1) + 2 * b * δ ≠ 0 := by
            intro h
            have h' : α * (1 - c) - 2 * b * δ = 0 := by linear_combination -h
            rw [h', zero_mul, add_zero, neg_eq_zero] at hc_eq2
            exact mul_ne_zero (by norm_num) hb hc_eq2
          have hne1 : α ≠ 2 * b * δ + α * c := fun h ↦ hden2 (by linear_combination -h)
          have hne2 : α ≠ -(2 * b * δ + α * c) := fun h ↦ hden1 (by linear_combination h)
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨α, δ, b, c, χ, hα_ne, hδ_ne, hb, hne1, hne2, hχ_exp, hχσ_ne,
              ?_, ?_, hf_form, hg_form⟩))))
          · field_simp [hden1]
            linear_combination -hc_eq1
          · field_simp [hden2]
            linear_combination hc_eq2
        · -- Subcase 2.2(ii) -> Family (7) with α ≠ 0
          have hg_form : ∀ x : S, g x = (χ x + c * ebanksPsi χ A ρ x) / δ := by
            intro x
            have h := hδg_form x
            change δ * g x = χ x + c * ebanksPsi χ A ρ x at h
            field_simp [hδ_ne] at h ⊢
            linear_combination h
          have hf_form : ∀ x : S,
              f x = (α * χ x + (α * c + δ) * ebanksPsi χ A ρ x) / δ := by
            intro x
            have h1 := hsub_form x
            change f x - α * g x = ebanksPsi χ A ρ x at h1
            rw [hg_form x] at h1
            field_simp [hδ_ne] at h1 ⊢
            linear_combination h1
          have hz₀_compl : z₀ ∈ (nullSpace χ)ᶜ := by
            by_cases hz₀_null : z₀ ∈ nullSpace χ
            · have hχz₀0 : χ z₀ = 0 := (mem_nullSpace_iff χ z₀).mp hz₀_null
              by_cases hz₀_prime : z₀ ∈ ebanksPrimeSet χ
              · exfalso
                have hgz : δ * g z₀ = c * ρ z₀ := by
                  have h := hδg_form z₀
                  change δ * g z₀ = χ z₀ + c * ebanksPsi χ A ρ z₀ at h
                  rw [ebanksPsi_of_mem_ebanksPrimeSet hz₀_prime, hχz₀0, zero_add] at h
                  exact h
                have hρz₀ : ρ z₀ ≠ 0 := by
                  intro h0
                  rw [h0, mul_zero] at hgz
                  exact mul_ne_zero hδ_ne hgz₀ hgz
                have hfz : f z₀ = (α * c + δ) * ρ z₀ / δ := by
                  rw [hf_form z₀, ebanksPsi_of_mem_ebanksPrimeSet hz₀_prime, hχz₀0, mul_zero,
                    zero_add]
                rw [hfz₀] at hfz
                have had0 : α * c + δ = 0 := by
                  have hmul := (div_eq_zero_iff.mp hfz.symm).resolve_right hδ_ne
                  exact (mul_eq_zero.mp hmul).resolve_right hρz₀
                have hf_sq : f (σ z₀ * z₀) = 0 := by
                  rw [hf_form (σ z₀ * z₀), had0, zero_mul, add_zero, map_mul, hχσ z₀,
                    hχz₀0, mul_zero, mul_zero, zero_div]
                exact hfσz₀ hf_sq
              · exfalso
                have hgz : δ * g z₀ = 0 := by
                  have h := hδg_form z₀
                  change δ * g z₀ = χ z₀ + c * ebanksPsi χ A ρ z₀ at h
                  rw [ebanksPsi_of_mem_nullSpace_diff ⟨hz₀_null, hz₀_prime⟩, hχz₀0,
                    mul_zero, add_zero] at h
                  exact h
                exact mul_ne_zero hδ_ne hgz₀ hgz
            · exact hz₀_null
          have hz₀_ne : χ z₀ ≠ 0 := (mem_compl_nullSpace_iff χ z₀).mp hz₀_compl
          rw [isEbanksExtension_iff] at hdata
          have hrel : ∀ u ∈ (nullSpace χ)ᶜ,
              ((α + (α * c + δ) * A z₀) * χ z₀) * χ u +
                (2 * ((α * c + δ) * χ z₀ - 1)) * (χ u * A u) = 0 := by
            intro u hu
            have h1 := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg u (σ u)
            have hA_add := (isAddHomOn_iff (nullSpace χ)ᶜ A).mp hdata.2.1
            rw [hσ u, hf_form (u * u * z₀), hf_form u, hf_form (σ u),
              hg_form u, hg_form (σ u),
              ebanksPsi_of_not_mem_nullSpace (mul_mem_compl_nullSpace χ
                (mul_mem_compl_nullSpace χ hu hu) hz₀_compl),
              ebanksPsi_of_not_mem_nullSpace hu,
              ebanksPsi_of_not_mem_nullSpace (mulEquiv_mem_compl_nullSpace hχσ hu),
              hA_add (u * u) (mul_mem_compl_nullSpace χ hu hu) z₀ hz₀_compl,
              hA_add u hu u hu,
              χ.map_mul (u * u) z₀, χ.map_mul u u, hχσ u, hAσ u hu] at h1
            have hu_ne : χ u ≠ 0 := (mem_compl_nullSpace_iff χ u).mp hu
            have h1' := congr_arg (· * δ ^ 2) h1
            have h2 : (δ * χ u ^ 2) * (((α + (α * c + δ) * A z₀) * χ z₀) +
                2 * ((α * c + δ) * χ z₀ - 1) * A u) = 0 := by
              linear_combination (norm := skip) h1'
              field_simp [hδ_ne]
              ring
            have hbase := (mul_eq_zero.mp h2).resolve_left
              (mul_ne_zero hδ_ne (pow_ne_zero 2 hu_ne))
            linear_combination χ u * hbase
          have hAne : ∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0 := by
            by_contra! hA0
            have h := hrel z₀ hz₀_compl
            simp only [hA0 z₀ hz₀_compl, mul_zero, add_zero, mul_eq_zero] at h
            rcases h with (hα0 | h0) | h0
            · exact hα_ne hα0
            · exact hz₀_ne h0
            · exact hz₀_ne h0
          obtain ⟨hc_eq1, hc_eq2⟩ := add_exp_compl_coeffs hdata.2.1 hAne _ _ hrel
          have hc2 : (α * c + δ) * χ z₀ - 1 = 0 :=
            (mul_eq_zero.mp hc_eq2).resolve_left two_ne_zero
          have had_ne : α * c + δ ≠ 0 := by
            intro h
            rw [h, zero_mul, zero_sub] at hc2
            exact neg_ne_zero.mpr one_ne_zero hc2
          have hχz₀ : χ z₀ = 1 / (α * c + δ) := by
            field_simp [had_ne]
            linear_combination hc2
          have hAz₀ : A z₀ = -α / (α * c + δ) := by
            have h1 : α + (α * c + δ) * A z₀ = 0 :=
              (mul_eq_zero.mp hc_eq1).resolve_right hz₀_ne
            field_simp [had_ne]
            linear_combination h1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨α, c, δ, χ, A, ρ, hδ_ne, had_ne,
              (isEbanksExtension_iff χ A ρ).mpr hdata, hΨ_ne, hχσ, hAσ, hρσ,
              hχz₀, hAz₀, hf_form, hg_form⟩)))))
  · -- Linearly dependent case with f ≠ 0 -> Family (2)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := Function.ne_iff.mp hf0
    rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨c, hc_sum, hc_ne⟩ := hli
    have hc1_ne : c 1 ≠ 0 := by
      intro hc1
      obtain ⟨i, hi⟩ := hc_ne
      fin_cases i
      · have h0 := congr_fun hc_sum x₀
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hc1, zero_mul, add_zero, mul_eq_zero] at h0
        exact hi (h0.resolve_right hx₀)
      · exact hi hc1
    let κ : ℂ := -c 0 / c 1
    have hg_eq : ∀ x : S, g x = κ * f x := by
      intro x
      have hx := congr_fun hc_sum x
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      dsimp [κ]
      field_simp [hc1_ne]
      linear_combination hx
    have hvanish : ∀ w ∈ shiftMulSq z₀ Set.univ, f w = 0 := by
      rintro w ⟨a, _, b, _, rfl⟩
      have h := (isKannappanSineSubEq_iff σ z₀ f g).mp hfg a (σ b)
      rw [hσ b, hg_eq a, hg_eq (σ b)] at h
      linear_combination h
    have hne_univ : Set.univ ≠ shiftMulSq z₀ Set.univ := by
      intro huniv
      apply hx₀
      apply hvanish x₀
      rw [← huniv]
      exact Set.mem_univ x₀
    exact Or.inr (Or.inl ⟨hne_univ, hf0, hvanish, κ, hg_eq⟩)

/-- **Theorem 5.1**: Complete iff classification of all solutions $(f, g)$ of
the Kannappan-sine subtraction law $f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x)$. -/
theorem theorem_5_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f g : S → ℂ} :
    IsKannappanSineSubEq σ z₀ f g ↔
      KannappanSineSubSol1 f g ∨ KannappanSineSubSol2 z₀ f g ∨
        KannappanSineSubSol3 σ z₀ f g ∨ KannappanSineSubSol4 σ z₀ f g ∨
        KannappanSineSubSol5 σ z₀ f g ∨ KannappanSineSubSol6 σ z₀ f g ∨
        KannappanSineSubSol7 σ z₀ f g :=
  ⟨theorem_5_1_necessity hσ, theorem_5_1_sufficiency hσ⟩

/-- **Theorem 5.1 (Continuity)**: If $S$ is a topological semigroup with continuous
multiplication and $f, g \in C(S)$, then in families (3)–(7) the parameters $\chi$ and
$\chi \circ \sigma$ are continuous on $S$, $A$ is continuous on $S \setminus I_\chi$, and $\rho$ is
continuous on $P_\chi$. -/
theorem theorem_5_1_continuous [TopologicalSpace S] [ContinuousMul S] {σ : S ≃* S}
    {f g : S → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g) :
    (∀ {b : ℂ} {χ : S →ₙ* ℂ}, b ≠ 0 → (∃ x : S, χ (σ x) ≠ χ x) →
      (∀ x : S, g x = b * (χ x - χ (σ x))) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x))) ∧
    (∀ {b : ℂ} {χ : S →ₙ* ℂ}, b ≠ 0 → (∃ x : S, χ (σ x) ≠ χ x) →
      (∀ x : S, f x = b * (χ x - χ (σ x))) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x))) ∧
    (∀ {α b : ℂ} {χ : S →ₙ* ℂ}, b ≠ 0 → (∃ x : S, χ (σ x) ≠ χ x) →
      (∀ x : S, f x - α * g x = b * (χ x - χ (σ x))) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x))) ∧
    (∀ {γ c : ℂ} {χ : S →ₙ* ℂ} {A ρ : S → ℂ}, γ ≠ 0 → (∀ x : S, χ (σ x) = χ x) →
      (∀ x : S, f x = γ * (χ x + c * ebanksPsi χ A ρ x)) →
      (∀ x : S, g x = ebanksPsi χ A ρ x) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x)) ∧
        ContinuousOn A (nullSpace χ)ᶜ ∧ ContinuousOn ρ (ebanksPrimeSet χ)) ∧
    (∀ {α c δ : ℂ} {χ : S →ₙ* ℂ} {A ρ : S → ℂ}, δ ≠ 0 → (∀ x : S, χ (σ x) = χ x) →
      (∀ x : S, f x = (α * χ x + (α * c + δ) * ebanksPsi χ A ρ x) / δ) →
      (∀ x : S, g x = (χ x + c * ebanksPsi χ A ρ x) / δ) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x)) ∧
        ContinuousOn A (nullSpace χ)ᶜ ∧ ContinuousOn ρ (ebanksPrimeSet χ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b χ hb hχσ hg_eq
    exact continuous_of_sineSubtraction_family_one hb hχσ hg_cont hg_eq
  · intro b χ hb hχσ hf_eq
    exact continuous_of_sineSubtraction_family_one hb hχσ hf_cont hf_eq
  · intro α b χ hb hχσ hsub_eq
    exact continuous_of_sineSubtraction_family_one hb hχσ
      (hf_cont.sub (continuous_const.mul hg_cont)) hsub_eq
  · intro γ c χ A ρ hγ hχσ hf_eq hg_eq
    have hΨ_cont : Continuous (ebanksPsi χ A ρ) := by
      simpa only [show ebanksPsi χ A ρ = g from funext fun x ↦ (hg_eq x).symm] using hg_cont
    have hχ_eq : (χ : S → ℂ) = fun x ↦ γ⁻¹ * f x - c * g x := by
      ext x
      rw [hf_eq x, hg_eq x]
      field_simp [hγ]
      ring
    have hχ_cont : Continuous χ := by
      rw [hχ_eq]
      exact (continuous_const.mul hf_cont).sub (continuous_const.mul hg_cont)
    obtain ⟨h1, h2, h3⟩ := continuous_of_ebanksPsi hχσ hχ_cont hΨ_cont
    exact ⟨hχ_cont, h1, h2, h3⟩
  · intro α c δ χ A ρ hδ hχσ hf_eq hg_eq
    have hΨ_eq : ebanksPsi χ A ρ = fun x ↦ f x - α * g x := by
      ext x
      rw [hf_eq x, hg_eq x]
      field_simp [hδ]
      ring
    have hΨ_cont : Continuous (ebanksPsi χ A ρ) := by
      rw [hΨ_eq]
      exact hf_cont.sub (continuous_const.mul hg_cont)
    have hχ_eq : (χ : S → ℂ) = fun x ↦ (α * c + δ) * g x - c * f x := by
      ext x
      rw [hf_eq x, hg_eq x]
      field_simp [hδ]
      ring
    have hχ_cont : Continuous χ := by
      rw [hχ_eq]
      exact (continuous_const.mul hg_cont).sub (continuous_const.mul hf_cont)
    obtain ⟨h1, h2, h3⟩ := continuous_of_ebanksPsi hχσ hχ_cont hΨ_cont
    exact ⟨hχ_cont, h1, h2, h3⟩

end Section5

section Section6

variable {S : Type*} [Semigroup S]

private lemma variant_iff_shift (σ : S ≃* S) (z₀ : S) (lam : ℂ) (f g : S → ℂ) :
    IsKannappanSineSubVariantEq σ z₀ lam f g ↔
      IsKannappanSineSubEq σ z₀ (f - lam • g) g := by
  rw [isKannappanSineSubVariantEq_iff, isKannappanSineSubEq_iff]
  constructor
  · intro h x y
    have hxy := h x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hxy
  · intro h x y
    have hxy := h x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hxy
    linear_combination hxy

/-- **Theorem 6.1 (Sufficiency)**: Every pair $(f, g)$ belonging to any of the eight solution
families (1)–(8) satisfies the $\lambda$-shifted Kannappan-sine subtraction law (1.5). -/
theorem theorem_6_1_sufficiency {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {lam : ℂ}
    {f g : S → ℂ}
    (hsol : KannappanSineSubVariantSol1 lam f g ∨ KannappanSineSubVariantSol2 z₀ f g ∨
      KannappanSineSubVariantSol3 z₀ lam f g ∨ KannappanSineSubVariantSol4 σ z₀ lam f g ∨
      KannappanSineSubVariantSol5 σ z₀ lam f g ∨ KannappanSineSubVariantSol6 σ z₀ lam f g ∨
      KannappanSineSubVariantSol7 σ z₀ lam f g ∨ KannappanSineSubVariantSol8 σ z₀ lam f g) :
    IsKannappanSineSubVariantEq σ z₀ lam f g := by
  rw [variant_iff_shift]
  apply theorem_5_1_sufficiency hσ
  rcases hsol with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl (funext fun x ↦ by simp [h1 x])
  · obtain ⟨hne, hf0, hvanish, rfl⟩ := h2
    refine Or.inr (Or.inl ⟨hne, ?_, ?_, 0, fun x ↦ by simp⟩)
    · simpa using hf0
    · intro w hw
      simp [hvanish w hw]
  · obtain ⟨hne, hg0, hvanish, κ, hκ, hf_eq⟩ := h3
    refine Or.inr (Or.inl ⟨hne, ?_, ?_, κ, fun x ↦ ?_⟩)
    · intro hsub0
      apply hg0
      ext x
      have h0 := congr_fun hsub0 x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf_eq x] at h0
      have hmul : (1 / κ) * g x = 0 := by
        field_simp [hκ] at h0 ⊢
        linear_combination h0
      exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero hκ)
    · intro w hw
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf_eq w, hvanish w hw]
      ring
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf_eq x]
      field_simp [hκ]
      ring
  · obtain ⟨γ, b, c, χ, hγ, hb, hc1, hcm1, hχ_exp, hχσ_ne, hχz₀, hχσz₀, hf, hg⟩ := h4
    refine Or.inr (Or.inr (Or.inl ⟨γ, b, c, χ, hγ, hb, hc1, hcm1, hχ_exp, hχσ_ne,
      hχz₀, hχσz₀, fun x ↦ ?_, hg⟩))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf x, hg x]
    field_simp [hγ]
    ring
  · obtain ⟨β, b, c, χ, hβ, hb, hχ_exp, hχσ_ne, hχz₀, hχσz₀, hf, hg⟩ := h5
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨β, b, c, χ, hβ, hb, hχ_exp, hχσ_ne,
      hχz₀, hχσz₀, fun x ↦ ?_, hg⟩)))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf x, hg x]
    field_simp [hβ]
    ring
  · obtain ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ_exp, hχσ_ne, hχz₀, hχσz₀, hf, hg⟩ := h6
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ_exp, hχσ_ne, hχz₀, hχσz₀, fun x ↦ ?_, hg⟩))))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf x, hg x]
    field_simp [hδ]
    ring
  · obtain ⟨γ, c, χ, A, ρ, hγ, hc, hdata, hAne, hχσ, hAσ, hρσ, hχz₀, hAz₀, hf, hg⟩ := h7
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨γ, c, χ, A, ρ, hγ, hc, hdata, hAne, hχσ, hAσ, hρσ, hχz₀, hAz₀, fun x ↦ ?_, hg⟩)))))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf x, hg x]
    ring
  · obtain ⟨α, c, δ, χ, A, ρ, hδ, had, hdata, hΨ_ne, hχσ, hAσ, hρσ, hχz₀, hAz₀, hf, hg⟩ := h8
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨α, c, δ, χ, A, ρ, hδ, had, hdata, hΨ_ne, hχσ, hAσ, hρσ, hχz₀, hAz₀, fun x ↦ ?_, hg⟩)))))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf x, hg x]
    field_simp [hδ]
    ring

/-- **Theorem 6.1 (Necessity)**: Every solution $(f, g)$ of the $\lambda$-shifted Kannappan-sine
subtraction law (1.5) belongs to one of the eight solution families (1)–(8). -/
theorem theorem_6_1_necessity {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {lam : ℂ}
    {f g : S → ℂ} (hfg : IsKannappanSineSubVariantEq σ z₀ lam f g) :
    KannappanSineSubVariantSol1 lam f g ∨ KannappanSineSubVariantSol2 z₀ f g ∨
      KannappanSineSubVariantSol3 z₀ lam f g ∨ KannappanSineSubVariantSol4 σ z₀ lam f g ∨
      KannappanSineSubVariantSol5 σ z₀ lam f g ∨ KannappanSineSubVariantSol6 σ z₀ lam f g ∨
      KannappanSineSubVariantSol7 σ z₀ lam f g ∨ KannappanSineSubVariantSol8 σ z₀ lam f g := by
  have hshift := (variant_iff_shift σ z₀ lam f g).mp hfg
  rcases theorem_5_1_necessity hσ hshift with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- (1) -> Variant (1)
    refine Or.inl fun x ↦ ?_
    have hx := congr_fun h1 x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    exact sub_eq_zero.mp hx
  · -- (2) -> Variant (2) or (3)
    obtain ⟨hne, hsub_ne, hvanish, κ, hg_eq⟩ := h2
    by_cases hκ0 : κ = 0
    · subst hκ0
      have hg0 : g = 0 := funext fun x ↦ by simpa using hg_eq x
      refine Or.inr (Or.inl ⟨hne, ?_, ?_, hg0⟩)
      · simpa [hg0] using hsub_ne
      · intro w hw
        have hw0 := hvanish w hw
        simpa [hg0] using hw0
    · refine Or.inr (Or.inr (Or.inl ⟨hne, ?_, ?_, κ, hκ0, fun x ↦ ?_⟩))
      · intro hg0
        apply hsub_ne
        ext x
        have hx := congr_fun hg0 x
        have hx' := hg_eq x
        rw [hx] at hx'
        exact (mul_eq_zero.mp hx'.symm).resolve_left hκ0
      · intro w hw
        have hw0 := hvanish w hw
        rw [hg_eq w, hw0, mul_zero]
      · have hx := hg_eq x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
        field_simp [hκ0]
        linear_combination -hx
  · -- (3) -> Variant (4)
    obtain ⟨γ, b, c, χ, hγ, hb, hc1, hcm1, hχ_exp, hχσ_ne, hχz₀, hχσz₀, hsub_f, hg⟩ := h3
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, b, c, χ, hγ, hb, hc1, hcm1, hχ_exp, hχσ_ne,
      hχz₀, hχσz₀, fun x ↦ ?_, hg⟩)))
    have hx := hsub_f x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hg x] at hx
    field_simp [hγ] at hx ⊢
    linear_combination hx
  · -- (4) -> Variant (5)
    obtain ⟨β, b, c, χ, hβ, hb, hχ_exp, hχσ_ne, hχz₀, hχσz₀, hsub_f, hg⟩ := h4
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, b, c, χ, hβ, hb, hχ_exp, hχσ_ne,
      hχz₀, hχσz₀, fun x ↦ ?_, hg⟩))))
    have hx := hsub_f x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hg x] at hx
    field_simp [hβ] at hx ⊢
    linear_combination hx
  · -- (5) -> Variant (6)
    obtain ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ_exp, hχσ_ne, hχz₀, hχσz₀, hsub_f, hg⟩ := h5
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ_exp, hχσ_ne, hχz₀, hχσz₀, fun x ↦ ?_, hg⟩)))))
    have hx := hsub_f x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hg x] at hx
    field_simp [hδ] at hx ⊢
    linear_combination hx
  · -- (6) -> Variant (7)
    obtain ⟨γ, c, χ, A, ρ, hγ, hc, hdata, hAne, hχσ, hAσ, hρσ, hχz₀, hAz₀, hsub_f, hg⟩ := h6
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨γ, c, χ, A, ρ, hγ, hc, hdata, hAne, hχσ, hAσ, hρσ, hχz₀, hAz₀, fun x ↦ ?_, hg⟩))))))
    have hx := hsub_f x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hg x] at hx
    linear_combination hx
  · -- (7) -> Variant (8)
    obtain ⟨α, c, δ, χ, A, ρ, hδ, had, hdata, hΨ_ne, hχσ, hAσ, hρσ, hχz₀, hAz₀, hsub_f, hg⟩ := h7
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨α, c, δ, χ, A, ρ, hδ, had, hdata, hΨ_ne, hχσ, hAσ, hρσ, hχz₀, hAz₀, fun x ↦ ?_, hg⟩))))))
    have hx := hsub_f x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hg x] at hx
    field_simp [hδ] at hx ⊢
    linear_combination hx

/-- **Theorem 6.1**: Complete iff classification of all solutions $(f, g)$ of the
$\lambda$-shifted Kannappan-sine subtraction law
$f(x\,\sigma(y)\,z_0) = f(x)\,g(y) - f(y)\,g(x) + \lambda\,g(x\,\sigma(y)\,z_0)$. -/
theorem theorem_6_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} (lam : ℂ)
    {f g : S → ℂ} :
    IsKannappanSineSubVariantEq σ z₀ lam f g ↔
      KannappanSineSubVariantSol1 lam f g ∨ KannappanSineSubVariantSol2 z₀ f g ∨
        KannappanSineSubVariantSol3 z₀ lam f g ∨ KannappanSineSubVariantSol4 σ z₀ lam f g ∨
        KannappanSineSubVariantSol5 σ z₀ lam f g ∨ KannappanSineSubVariantSol6 σ z₀ lam f g ∨
        KannappanSineSubVariantSol7 σ z₀ lam f g ∨ KannappanSineSubVariantSol8 σ z₀ lam f g :=
  ⟨theorem_6_1_necessity hσ, theorem_6_1_sufficiency hσ⟩

/-- **Theorem 6.1 (Continuity)**: If $S$ is a topological semigroup with continuous
multiplication and $f, g \in C(S)$, then in families (4)–(8) the parameters
$\chi, \chi \circ \sigma$ are continuous on $S$, $A$ is continuous on $S \setminus I_\chi$, and
$\rho$ is continuous on $P_\chi$. -/
theorem theorem_6_1_continuous [TopologicalSpace S] [ContinuousMul S] {σ : S ≃* S} {lam : ℂ}
    {f g : S → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g) :
    (∀ {b : ℂ} {χ : S →ₙ* ℂ}, b ≠ 0 → (∃ x : S, χ (σ x) ≠ χ x) →
      (∀ x : S, g x = b * (χ x - χ (σ x))) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x))) ∧
    (∀ {b : ℂ} {χ : S →ₙ* ℂ}, b ≠ 0 → (∃ x : S, χ (σ x) ≠ χ x) →
      (∀ x : S, f x - lam * g x = b * (χ x - χ (σ x))) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x))) ∧
    (∀ {α b : ℂ} {χ : S →ₙ* ℂ}, b ≠ 0 → (∃ x : S, χ (σ x) ≠ χ x) →
      (∀ x : S, f x - (α + lam) * g x = b * (χ x - χ (σ x))) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x))) ∧
    (∀ {γ c : ℂ} {χ : S →ₙ* ℂ} {A ρ : S → ℂ}, γ ≠ 0 → (∀ x : S, χ (σ x) = χ x) →
      (∀ x : S, f x = γ * χ x + (γ * c + lam) * ebanksPsi χ A ρ x) →
      (∀ x : S, g x = ebanksPsi χ A ρ x) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x)) ∧
        ContinuousOn A (nullSpace χ)ᶜ ∧ ContinuousOn ρ (ebanksPrimeSet χ)) ∧
    (∀ {α c δ : ℂ} {χ : S →ₙ* ℂ} {A ρ : S → ℂ}, δ ≠ 0 → (∀ x : S, χ (σ x) = χ x) →
      (∀ x : S, f x = ((α + lam) / δ) * χ x +
        ((c * (lam + α) + δ) / δ) * ebanksPsi χ A ρ x) →
      (∀ x : S, g x = (χ x + c * ebanksPsi χ A ρ x) / δ) →
      Continuous χ ∧ Continuous (fun x ↦ χ (σ x)) ∧
        ContinuousOn A (nullSpace χ)ᶜ ∧ ContinuousOn ρ (ebanksPrimeSet χ)) := by
  have hsub_cont : Continuous (f - lam • g) := hf_cont.sub (continuous_const.mul hg_cont)
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem_5_1_continuous hsub_cont hg_cont
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro b χ hb hχσ hsub
    exact h2 hb hχσ fun x ↦ by simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hsub x
  · intro α b χ hb hχσ hsub
    exact @h3 α b χ hb hχσ fun x ↦ by
      have hx := hsub x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hx
  · intro γ c χ A ρ hγ hχσ hf_eq hg_eq
    exact @h4 γ c χ A ρ hγ hχσ (fun x ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf_eq x, hg_eq x]
      ring) hg_eq
  · intro α c δ χ A ρ hδ hχσ hf_eq hg_eq
    exact @h5 α c δ χ A ρ hδ hχσ (fun x ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf_eq x, hg_eq x]
      field_simp [hδ]
      ring) hg_eq

end Section6

end Papers.arxiv_2401_06147
