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

public import Papers.arxiv_2401_06147.Defs

/-!
# Auxiliary Results: Set-Up Lemmas and Proposition 3.1

Formalization of Sections 2 and 3 of Ahmed Jafar, Omar Ajebbar, and Elhoucien Elqorachi,
*A Kannappan-sine subtraction law on semigroups* (`arXiv:2401.06147v1`):
* Lemma 2.1, Lemma 2.2, and Lemma 2.3 on
  Ebanks's partition $I_\chi = P_\chi \cup (I_\chi \setminus P_\chi)$ and linear independence.
* Proposition 3.1: complete characterization of solutions $f : S \to \mathbb{C}$
  of Kannappan's multiplicative functional equation
  $$f(x\,\sigma(y)\,z_0) = f(x)\,f(y) \qquad (x, y \in S).$$

## Main declarations

* `Papers.arxiv_2401_06147.lemma_2_1`: stability of $P_\chi$ under multiplication by
  $S \setminus I_\chi$.
* `Papers.arxiv_2401_06147.lemma_2_2`: invariance of $I_\chi$, $I_\chi^2$, $S \setminus I_\chi$,
  $P_\chi$, and $I_\chi \setminus P_\chi$ under $\sigma$.
* `Papers.arxiv_2401_06147.lemma_2_3_a`, `Papers.arxiv_2401_06147.lemma_2_3_b`: linear
  independence of distinct exponentials and of $\{\chi A, \chi\}$ on $S \setminus I_\chi$.
* `Papers.arxiv_2401_06147.prop_3_1_i`: $f(z_0) \neq 0 \iff f \neq 0$ for solutions of (3.1).
* `Papers.arxiv_2401_06147.prop_3_1_ii`: $f$ solves (3.1) if and only if $f = \chi(z_0)\chi$ for
  a multiplicative function $\chi$ with $\chi \circ \sigma = \chi$.

## Source correspondence

* `kannappan_sine_sub.tex`, Sections 2–3.
-/

public section

namespace Papers.arxiv_2401_06147

open SemigroupFunctionalEquation

section Section2

variable {S : Type*} [Semigroup S]

/-- **Lemma 2.1**: If $p \in P_\chi$ and $u, v \in S \setminus I_\chi$, then
$up, pv, upv \in P_\chi$. -/
theorem lemma_2_1 (χ : S →ₙ* ℂ) {p : S} (hp : p ∈ ebanksPrimeSet χ)
    {u v : S} (hu : u ∈ (nullSpace χ)ᶜ) (hv : v ∈ (nullSpace χ)ᶜ) :
    u * p ∈ ebanksPrimeSet χ ∧ p * v ∈ ebanksPrimeSet χ ∧ u * p * v ∈ ebanksPrimeSet χ :=
  ebanksPrimeSet_mul_mem χ hp hu hv

/-- **Lemma 2.2**: If $\sigma : S \simeq^* S$ is an involutive automorphism and
$\chi : S \to \mathbb{C}$ is multiplicative with $\chi \circ \sigma = \chi$, then $\sigma$
preserves $I_\chi$, $I_\chi^2$, $S \setminus I_\chi$, $P_\chi$, and $I_\chi \setminus P_\chi$. -/
theorem lemma_2_2 {σ : S ≃* S} (hσ : Function.Involutive σ) {χ : S →ₙ* ℂ}
    (hχσ : ∀ x : S, χ (σ x) = χ x) :
    (∀ x ∈ nullSpace χ, σ x ∈ nullSpace χ) ∧
    (∀ x ∈ mulSq (nullSpace χ), σ x ∈ mulSq (nullSpace χ)) ∧
    (∀ x ∈ (nullSpace χ)ᶜ, σ x ∈ (nullSpace χ)ᶜ) ∧
    (∀ x ∈ ebanksPrimeSet χ, σ x ∈ ebanksPrimeSet χ) ∧
    (∀ x ∈ nullSpace χ \ ebanksPrimeSet χ, σ x ∈ nullSpace χ \ ebanksPrimeSet χ) :=
  ⟨fun _ hx ↦ mulEquiv_mem_nullSpace hχσ hx,
   fun _ hx ↦ mulEquiv_mem_mulSq_nullSpace hχσ hx,
   fun _ hx ↦ mulEquiv_mem_compl_nullSpace hχσ hx,
   fun _ hx ↦ mulEquiv_mem_ebanksPrimeSet hσ hχσ hx,
   fun _ hx ↦ mulEquiv_mem_nullSpace_diff_ebanksPrimeSet hσ hχσ hx⟩

/-- **Lemma 2.3 (a)**: Pairwise distinct exponential functions on a semigroup $S$
are linearly independent. -/
theorem lemma_2_3_a {n : ℕ} (χ : Fin n → S →ₙ* ℂ)
    (hχ : ∀ i, IsExponential (χ i)) (hinj : Function.Injective χ) :
    LinearIndependent ℂ (fun i x ↦ χ i x) :=
  linearIndependent_exponentials χ hχ hinj

/-- **Lemma 2.3 (b)**: If $\chi$ is an exponential function on $S$ and
$A : S \setminus I_\chi \to \mathbb{C}$ is a non-zero additive function, then $\{\chi A, \chi\}$
is linearly independent on $S \setminus I_\chi$. -/
theorem lemma_2_3_b {χ : S →ₙ* ℂ} (hχ : IsExponential χ) {A : S → ℂ}
    (hA : IsAddHomOn (nullSpace χ)ᶜ A) (hAne : ∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 2 ↦ fun x : {y : S // y ∈ (nullSpace χ)ᶜ} ↦
      if i = 0 then χ x.1 * A x.1 else χ x.1) :=
  linearIndependent_mul_addHom_on_compl_nullSpace hχ hA hAne

end Section2

section Section3

variable {S : Type*} [Semigroup S]

/-- **Proposition 3.1 (i)**: Let $f : S \to \mathbb{C}$ solve
$f(x\,\sigma(y)\,z_0) = f(x)\,f(y)$ for all $x, y \in S$. Then $f(z_0) \neq 0 \iff f \neq 0$. -/
theorem prop_3_1_i {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f : S → ℂ}
    (hf : IsKannappanMulEq σ z₀ f) :
    f z₀ ≠ 0 ↔ f ≠ 0 := by
  have _ := hσ
  rw [isKannappanMulEq_iff] at hf
  constructor
  · intro hfz₀ hf0
    apply hfz₀
    simp [hf0]
  · intro hfne hfz₀
    apply hfne
    have hxz₀ : ∀ x : S, f (x * z₀) = 0 := by
      intro x
      have h1 : f (x * z₀ * σ (x * z₀) * z₀) = f (x * z₀) ^ 2 := by
        rw [hf (x * z₀) (x * z₀), sq]
      have h2 : f (x * z₀ * σ x * σ z₀ * z₀) = f (x * z₀ * σ x) * f z₀ :=
        hf (x * z₀ * σ x) z₀
      have hassoc : x * z₀ * σ (x * z₀) * z₀ = x * z₀ * σ x * σ z₀ * z₀ := by
        rw [map_mul, ← mul_assoc (x * z₀) (σ x) (σ z₀)]
      rw [hassoc, h2, hfz₀, mul_zero] at h1
      exact sq_eq_zero_iff.mp h1.symm
    ext x
    have hxx : f (x * σ x * z₀) = f x ^ 2 := by
      rw [hf x x, sq]
    rw [hxz₀ (x * σ x)] at hxx
    exact sq_eq_zero_iff.mp hxx.symm

/-- **Proposition 3.1 (ii)**: A function $f : S \to \mathbb{C}$ solves
$f(x\,\sigma(y)\,z_0) = f(x)\,f(y)$ for all $x, y \in S$ if and only if $f = \chi(z_0)\,\chi$ for
some multiplicative function $\chi : S \to \mathbb{C}$ satisfying $\chi \circ \sigma = \chi$. -/
theorem prop_3_1_ii {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f : S → ℂ} :
    IsKannappanMulEq σ z₀ f ↔
      ∃ χ : S →ₙ* ℂ, (∀ x : S, χ (σ x) = χ x) ∧ ∀ x : S, f x = χ z₀ * χ x := by
  rw [isKannappanMulEq_iff]
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · refine ⟨{ toFun := fun _ ↦ 0, map_mul' := fun _ _ ↦ by ring }, fun _ ↦ rfl, fun x ↦ ?_⟩
      simp [hf0]
    · have hfz₀ : f z₀ ≠ 0 := (prop_3_1_i hσ ((isKannappanMulEq_iff σ z₀ f).mpr hf)).mpr hf0
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := Function.ne_iff.mp hf0
      -- Equation (3.2) /: f(x * σ y) * f(σ z₀ * z₀) = f x * f y * f z₀
      have h09 : ∀ x y : S, f (x * σ y) * f (σ z₀ * z₀) = f x * f y * f z₀ := by
        intro x y
        have h1 : f (x * σ (y * σ z₀ * z₀) * z₀) = f (x * σ y) * f (σ z₀ * z₀) := by
          have hid : x * σ (y * σ z₀ * z₀) * z₀ = x * σ y * σ (σ z₀ * z₀) * z₀ := by
            rw [σ.map_mul (y * σ z₀) z₀, σ.map_mul y (σ z₀), σ.map_mul (σ z₀) z₀, hσ z₀]
            simp only [mul_assoc]
          rw [hid, hf (x * σ y) (σ z₀ * z₀)]
        have h2 : f (x * σ (y * σ z₀ * z₀) * z₀) = f x * f y * f z₀ := by
          have hid : x * σ (y * σ z₀ * z₀) * z₀ = x * σ (y * σ z₀) * σ z₀ * z₀ := by
            rw [σ.map_mul (y * σ z₀) z₀]
            simp only [mul_assoc]
          rw [hid, hf (x * σ (y * σ z₀)) z₀, σ.map_mul y (σ z₀), hσ z₀, ← mul_assoc, hf x y]
        rw [← h1, h2]
      have hfσz₀ : f (σ z₀ * z₀) ≠ 0 := by
        intro hzero
        have h := h09 x₀ x₀
        rw [hzero, mul_zero] at h
        exact mul_ne_zero (mul_ne_zero hx₀ hx₀) hfz₀ h.symm
      let β : ℂ := f z₀ / f (σ z₀ * z₀)
      have hβ_ne : β ≠ 0 := div_ne_zero hfz₀ hfσz₀
      -- Equation (3.3) /: f(x * σ y) = β * f x * f y
      have h333 : ∀ x y : S, f (x * σ y) = β * f x * f y := by
        intro x y
        have h := h09 x y
        dsimp [β]
        field_simp [hfσz₀]
        linear_combination h
      have hfmul : ∀ y z : S, f (y * z) = β * f y * f z := by
        intro y z
        have h1 := h333 x₀ (y * z)
        have h2 : f (x₀ * σ (y * z)) = β ^ 2 * f x₀ * f y * f z := by
          rw [map_mul, ← mul_assoc, h333 (x₀ * σ y) z, h333 x₀ y]
          ring
        rw [h2] at h1
        have hcancel : β * f x₀ * (f (y * z) - β * f y * f z) = 0 := by linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hβ_ne hx₀))
      let χ : S →ₙ* ℂ := {
        toFun := fun x ↦ β * f x
        map_mul' := fun y z ↦ by
          rw [hfmul y z]
          ring
      }
      have hχσ : ∀ x : S, χ (σ x) = χ x := by
        intro x
        have h1 := h333 x₀ x
        have h2 : f (x₀ * σ x) = β * f x₀ * f (σ x) := hfmul x₀ (σ x)
        change β * f (σ x) = β * f x
        have hcancel : β * f x₀ * (f (σ x) - f x) = 0 := by linear_combination h1 - h2
        have heq : f (σ x) = f x :=
          sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hβ_ne hx₀))
        rw [heq]
      have hχz₀ : χ z₀ = 1 / β := by
        have h := hf x₀ x₀
        rw [hfmul (x₀ * σ x₀) z₀, h333 x₀ x₀] at h
        have hmul : (β ^ 2 * f z₀ - 1) * (f x₀ * f x₀) = 0 := by linear_combination h
        have h1 : β ^ 2 * f z₀ - 1 = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hx₀ hx₀)
        change β * f z₀ = 1 / β
        field_simp [hβ_ne]
        linear_combination h1
      refine ⟨χ, hχσ, fun x ↦ ?_⟩
      change f x = χ z₀ * (β * f x)
      rw [hχz₀]
      field_simp [hβ_ne]
  · rintro ⟨χ, hχσ, hfeq⟩ x y
    rw [hfeq, hfeq, hfeq, map_mul, map_mul, hχσ y]
    ring

/-- **Proposition 3.1**: Complete summary of parts (i) and (ii) for
$f(x\,\sigma(y)\,z_0) = f(x)\,f(y)$. -/
theorem prop_3_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {z₀ : S} {f : S → ℂ} :
    IsKannappanMulEq σ z₀ f ↔
      ((f z₀ ≠ 0 ↔ f ≠ 0) ∧
        ∃ χ : S →ₙ* ℂ, (∀ x : S, χ (σ x) = χ x) ∧ ∀ x : S, f x = χ z₀ * χ x) :=
  ⟨fun hf ↦ ⟨prop_3_1_i hσ hf, (prop_3_1_ii hσ).mp hf⟩,
   fun ⟨_, h⟩ ↦ (prop_3_1_ii hσ).mpr h⟩

end Section3

end Papers.arxiv_2401_06147
