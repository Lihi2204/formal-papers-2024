module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09842.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Multivariate Cauchy--Riemann Systems and Homogeneous Reduction (Section 4, Appendix 6.5)

Formalization of Section 4 (`\label{sec:multi}`, Application of multivariate complex functions)
and Appendix Section 6.5 (An example of the four-variable case) of Kiprono and Tóth, *Symbolic
Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
Applications to Kinetic Differential Equations* (`arXiv:2402.09842v1`).

## Main declarations

- `Papers.arxiv_2402_09842.hasDerivAt_multiComplex_iff`
- `Papers.arxiv_2402_09842.lin4Poly`, `Papers.arxiv_2402_09842.satisfiesCauchyRiemann_lin4_iff`,
  `Papers.arxiv_2402_09842.hasDerivAt_lin4Complex_iff`,
  `Papers.arxiv_2402_09842.hasNoNegativeCrossEffect_lin4CR_iff`,
  `Papers.arxiv_2402_09842.lin4CR_kinetic_decouple`
- `Papers.arxiv_2402_09842.quad4Poly`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann_quad4_pair_iff`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann_quad4_iff`,
  `Papers.arxiv_2402_09842.quad4_complex_eq`,
  `Papers.arxiv_2402_09842.hasDerivAt_quad4Complex_iff`,
  `Papers.arxiv_2402_09842.hasNoNegativeCrossEffect_quad4CR_iff`,
  `Papers.arxiv_2402_09842.eval_quad4Kinetic_eq`,
  `Papers.arxiv_2402_09842.hasDerivAt_quad4KineticComplex_iff`
- `Papers.arxiv_2402_09842.homQuad_Z_deriv_eq`,
  `Papers.arxiv_2402_09842.homQuad_U_deriv_eq`,
  `Papers.arxiv_2402_09842.homQuad_separable_eq`
- `Papers.arxiv_2402_09842.homQuad4Poly`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann_homQuad4_iff`,
  `Papers.arxiv_2402_09842.hasDerivAt_homQuad4Complex_iff`

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`):
  - Section 4 (`\label{sec:multi}`, L644--675, L800): `hasDerivAt_multiComplex_iff`.
  - Section 4 linear case (L676--703): `lin4Poly`, `satisfiesCauchyRiemann_lin4_iff`,
    `hasDerivAt_lin4Complex_iff`, `hasNoNegativeCrossEffect_lin4CR_iff`,
    `lin4CR_kinetic_decouple`.
  - Section 4 quadratic case (L705--799): `quad4Poly`, `satisfiesCauchyRiemann_quad4_pair_iff`,
    `satisfiesCauchyRiemann_quad4_iff`, `quad4_complex_eq`, `hasDerivAt_quad4Complex_iff`,
    `hasNoNegativeCrossEffect_quad4CR_iff`, `eval_quad4Kinetic_eq`,
    `hasDerivAt_quad4KineticComplex_iff`.
  - Section 4 homogeneous reduction (`\label{eq:homsecond}`, L802--835): `homQuad_Z_deriv_eq`,
    `homQuad_U_deriv_eq`, `homQuad_separable_eq`.
  - Appendix Section 6.5 (L1183--1202): `homQuad4Poly`, `satisfiesCauchyRiemann_homQuad4_iff`,
    `hasDerivAt_homQuad4Complex_iff`.

## Formalization Notes

- Section 4 (L735 of `arXiv:2402.09842v1`) counts `2 * 11` independent real parameters in the
  4-variable quadratic Cauchy--Riemann system, omitting `k₁₅, K₁₅` (giving `2 * 12 = 24`).
- Section 4 (L798 of `arXiv:2402.09842v1`) prints `(J₁ - i J₇/2) z₂²` in `\dot{z}₂`, whereas
  `J₁ = J₇ = 0` and L791--793 yield `(J₂ - i J₁₀/2) z₂²` (`hasDerivAt_quad4KineticComplex_iff`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex

/-! ### Private Algebraic Helpers for Four-Variable Polynomials -/

private lemma finsupp4_eq_iff (s m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    s = m ↔
      m (Sum.inl 0) = s (Sum.inl 0) ∧ m (Sum.inl 1) = s (Sum.inl 1) ∧
      m (Sum.inr 0) = s (Sum.inr 0) ∧ m (Sum.inr 1) = s (Sum.inr 1) := by
  rw [Finsupp.ext_iff, Sum.forall, Fin.forall_fin_two, Fin.forall_fin_two]
  tauto

private lemma coeff_add_apply4 (p q : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ)
    (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simpa only [MvPolynomial.lcoeff_apply] using map_add (MvPolynomial.lcoeff ℝ m) p q

private lemma coeff_C_mul_X4 (r : ℝ) (k : Fin 2 ⊕ Fin 2) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).coeff m =
      if Finsupp.single k 1 = m then r else 0 := by
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]

private lemma coeff_C_mul_X4_sq (r : ℝ) (k : Fin 2 ⊕ Fin 2) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k ^ 2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).coeff m =
      if Finsupp.single k 2 = m then r else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]

private lemma coeff_C_mul_X4_mul_X4 (r : ℝ) (k₁ k₂ : Fin 2 ⊕ Fin 2)
    (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k₁ * MvPolynomial.X k₂ :
        MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).coeff m =
      if Finsupp.single k₁ 1 + Finsupp.single k₂ 1 = m then r else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]

private lemma ite_nonneg_of_nonneg {P : Prop} [Decidable P] {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ if P then c else 0 := by
  split_ifs <;> linarith

/-! ## Section 4: General `2n`-Variable to `n`-Complex-Variable ODE Reduction -/

/-- **Section 4 (general `2n`-variable reduction)**: if `f : (Fin n → ℂ) → Fin n → ℂ` agrees
with `u + i v` on `z = x + i y`, then `(x, y)` solves the `2n`-variable real polynomial system
`\dot{x}ᵢ = eval (Sum.elim (x t) (y t)) (u i)`, `\dot{y}ᵢ = eval (Sum.elim (x t) (y t)) (v i)`
at `t` if and only if `z s k = x s k + i y s k` solves `\dot{z}ᵢ = f (z t) i` at `t`. -/
theorem hasDerivAt_multiComplex_iff {n : ℕ}
    {u v : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {f : (Fin n → ℂ) → Fin n → ℂ}
    (hf : ∀ (x y : Fin n → ℝ) (i : Fin n),
      f (fun k ↦ (x k : ℂ) + (y k : ℂ) * I) i =
        (MvPolynomial.eval (Sum.elim x y) (u i) : ℂ) +
          (MvPolynomial.eval (Sum.elim x y) (v i) : ℂ) * I)
    {x y : ℝ → Fin n → ℝ} {t : ℝ} :
    (∀ i : Fin n,
        HasDerivAt (fun s : ℝ ↦ (x s i : ℂ) + (y s i : ℂ) * I)
          (f (fun k ↦ (x t k : ℂ) + (y t k : ℂ) * I) i) t) ↔
      (∀ i : Fin n,
        HasDerivAt (fun s : ℝ ↦ x s i) (MvPolynomial.eval (Sum.elim (x t) (y t)) (u i)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s i) (MvPolynomial.eval (Sum.elim (x t) (y t)) (v i)) t) := by
  simp only [hf (x t) (y t)]
  exact hasDerivAt_complex_pi_of_real_pair

/-! ## Section 4: Four-Variable Linear Systems -/

/-- Four-variable homogeneous linear polynomial `c₁ x₁ + c₂ x₂ + c₃ y₁ + c₄ y₂` in
`MvPolynomial (Fin 2 ⊕ Fin 2) ℝ`, with `Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1`
representing `x₁, x₂, y₁, y₂`. -/
noncomputable def lin4Poly (c₁ c₂ c₃ c₄ : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  MvPolynomial.C c₁ * MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.C c₂ * MvPolynomial.X (Sum.inl 1) +
    MvPolynomial.C c₃ * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C c₄ * MvPolynomial.X (Sum.inr 1)

/-- Definitional unfolding of `lin4Poly`. -/
theorem lin4Poly_def (c₁ c₂ c₃ c₄ : ℝ) :
    lin4Poly c₁ c₂ c₃ c₄ =
      MvPolynomial.C c₁ * MvPolynomial.X (Sum.inl 0) +
        MvPolynomial.C c₂ * MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.C c₃ * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.C c₄ * MvPolynomial.X (Sum.inr 1) := by rfl

/-- Evaluation of `lin4Poly` at `w : Fin 2 ⊕ Fin 2 → ℝ`. -/
@[simp]
theorem eval_lin4Poly (c₁ c₂ c₃ c₄ : ℝ) (w : Fin 2 ⊕ Fin 2 → ℝ) :
    MvPolynomial.eval w (lin4Poly c₁ c₂ c₃ c₄) =
      c₁ * w (Sum.inl 0) + c₂ * w (Sum.inl 1) +
        c₃ * w (Sum.inr 0) + c₄ * w (Sum.inr 1) := by
  simp [lin4Poly_def]

private lemma pderiv_lin4Poly (c₁ c₂ c₃ c₄ : ℝ) :
    MvPolynomial.pderiv (Sum.inl 0) (lin4Poly c₁ c₂ c₃ c₄) = MvPolynomial.C c₁ ∧
    MvPolynomial.pderiv (Sum.inl 1) (lin4Poly c₁ c₂ c₃ c₄) = MvPolynomial.C c₂ ∧
    MvPolynomial.pderiv (Sum.inr 0) (lin4Poly c₁ c₂ c₃ c₄) = MvPolynomial.C c₃ ∧
    MvPolynomial.pderiv (Sum.inr 1) (lin4Poly c₁ c₂ c₃ c₄) = MvPolynomial.C c₄ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [lin4Poly_def]
     simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
       Pi.single_apply, zero_mul, zero_add]
     norm_num)

private lemma coeff_lin4Poly (c₁ c₂ c₃ c₄ : ℝ) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (lin4Poly c₁ c₂ c₃ c₄).coeff m =
      (if m (Sum.inl 0) = 1 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then c₁ else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 1 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then c₂ else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 1 ∧ m (Sum.inr 1) = 0 then c₃ else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 1 then c₄ else 0) := by
  rw [lin4Poly_def, coeff_add_apply4, coeff_add_apply4, coeff_add_apply4,
    coeff_C_mul_X4, coeff_C_mul_X4, coeff_C_mul_X4, coeff_C_mul_X4]
  simp [finsupp4_eq_iff]

private lemma neg_affine4 (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    -(MvPolynomial.C c₀ + lin4Poly c₁ c₂ c₃ c₄) =
      MvPolynomial.C (-c₀) + lin4Poly (-c₁) (-c₂) (-c₃) (-c₄) := by
  rw [lin4Poly_def, lin4Poly_def]
  simp only [map_neg]
  ring

private lemma affine4_eq_iff (c₀ c₁ c₂ c₃ c₄ d₀ d₁ d₂ d₃ d₄ : ℝ) :
    MvPolynomial.C c₀ + lin4Poly c₁ c₂ c₃ c₄ = MvPolynomial.C d₀ + lin4Poly d₁ d₂ d₃ d₄ ↔
      c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ ∧ c₄ = d₄ := by
  constructor
  · intro h
    let c (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :=
      congrArg (fun p : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ ↦ p.coeff m) h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [MvPolynomial.coeff_C, coeff_lin4Poly, finsupp4_eq_iff] using c 0
    · simpa [MvPolynomial.coeff_C, coeff_lin4Poly, finsupp4_eq_iff] using
        c (Finsupp.single (Sum.inl 0) 1)
    · simpa [MvPolynomial.coeff_C, coeff_lin4Poly, finsupp4_eq_iff] using
        c (Finsupp.single (Sum.inl 1) 1)
    · simpa [MvPolynomial.coeff_C, coeff_lin4Poly, finsupp4_eq_iff] using
        c (Finsupp.single (Sum.inr 0) 1)
    · simpa [MvPolynomial.coeff_C, coeff_lin4Poly, finsupp4_eq_iff] using
        c (Finsupp.single (Sum.inr 1) 1)
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- **Section 4 (4-variable linear Cauchy--Riemann characterization)**: the linear system
`(a x₁ + b x₂ + c y₁ + d y₂, A x₁ + B x₂ + C y₁ + D y₂)` and
`(e x₁ + f x₂ + g y₁ + h y₂, E x₁ + F x₂ + G y₁ + H y₂)` satisfies `SatisfiesCauchyRiemann 2`
if and only if `a = g, c = -e, b = h, d = -f` and `A = G, C = -E, B = H, D = -F`. -/
theorem satisfiesCauchyRiemann_lin4_iff (a b c d e f g h A B C D E F G H : ℝ) :
    SatisfiesCauchyRiemann 2
        ![lin4Poly a b c d, lin4Poly A B C D]
        ![lin4Poly e f g h, lin4Poly E F G H] ↔
      (a = g ∧ c = -e ∧ b = h ∧ d = -f) ∧ (A = G ∧ C = -E ∧ B = H ∧ D = -F) := by
  rw [satisfiesCauchyRiemann_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    (pderiv_lin4Poly a b c d).1, (pderiv_lin4Poly a b c d).2.1,
    (pderiv_lin4Poly a b c d).2.2.1, (pderiv_lin4Poly a b c d).2.2.2,
    (pderiv_lin4Poly e f g h).1, (pderiv_lin4Poly e f g h).2.1,
    (pderiv_lin4Poly e f g h).2.2.1, (pderiv_lin4Poly e f g h).2.2.2,
    (pderiv_lin4Poly A B C D).1, (pderiv_lin4Poly A B C D).2.1,
    (pderiv_lin4Poly A B C D).2.2.1, (pderiv_lin4Poly A B C D).2.2.2,
    (pderiv_lin4Poly E F G H).1, (pderiv_lin4Poly E F G H).2.1,
    (pderiv_lin4Poly E F G H).2.2.1, (pderiv_lin4Poly E F G H).2.2.2,
    ← map_neg, MvPolynomial.C_inj]
  tauto

/-- **Section 4 (4-variable linear complex ODE reduction)**: under the Cauchy--Riemann
relations, `(x₁, x₂, y₁, y₂)` solves the 4-variable real linear system at `t` if and only if
`z₁ = x₁ + i y₁`, `z₂ = x₂ + i y₂` solve `\dot{z}₁ = (a - c i) z₁ + (b - d i) z₂` and
`\dot{z}₂ = (A - C i) z₁ + (B - D i) z₂` at `t`. -/
theorem hasDerivAt_lin4Complex_iff (a b c d A B C D : ℝ)
    {x₁ x₂ y₁ y₂ : ℝ → ℝ} {t : ℝ} :
    (HasDerivAt (fun s : ℝ ↦ (x₁ s : ℂ) + (y₁ s : ℂ) * I)
        (((a : ℂ) - (c : ℂ) * I) * ((x₁ t : ℂ) + (y₁ t : ℂ) * I) +
          ((b : ℂ) - (d : ℂ) * I) * ((x₂ t : ℂ) + (y₂ t : ℂ) * I)) t ∧
      HasDerivAt (fun s : ℝ ↦ (x₂ s : ℂ) + (y₂ s : ℂ) * I)
        (((A : ℂ) - (C : ℂ) * I) * ((x₁ t : ℂ) + (y₁ t : ℂ) * I) +
          ((B : ℂ) - (D : ℂ) * I) * ((x₂ t : ℂ) + (y₂ t : ℂ) * I)) t) ↔
      (HasDerivAt x₁ (a * x₁ t + b * x₂ t + c * y₁ t + d * y₂ t) t ∧
        HasDerivAt y₁ (-c * x₁ t - d * x₂ t + a * y₁ t + b * y₂ t) t) ∧
      (HasDerivAt x₂ (A * x₁ t + B * x₂ t + C * y₁ t + D * y₂ t) t ∧
        HasDerivAt y₂ (-C * x₁ t - D * x₂ t + A * y₁ t + B * y₂ t) t) := by
  have h1 : ((a : ℂ) - (c : ℂ) * I) * ((x₁ t : ℂ) + (y₁ t : ℂ) * I) +
      ((b : ℂ) - (d : ℂ) * I) * ((x₂ t : ℂ) + (y₂ t : ℂ) * I) =
      ((a * x₁ t + b * x₂ t + c * y₁ t + d * y₂ t : ℝ) : ℂ) +
        ((-c * x₁ t - d * x₂ t + a * y₁ t + b * y₂ t : ℝ) : ℂ) * I := by
    apply Complex.ext <;>
      (simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im]; ring)
  have h2 : ((A : ℂ) - (C : ℂ) * I) * ((x₁ t : ℂ) + (y₁ t : ℂ) * I) +
      ((B : ℂ) - (D : ℂ) * I) * ((x₂ t : ℂ) + (y₂ t : ℂ) * I) =
      ((A * x₁ t + B * x₂ t + C * y₁ t + D * y₂ t : ℝ) : ℂ) +
        ((-C * x₁ t - D * x₂ t + A * y₁ t + B * y₂ t : ℝ) : ℂ) * I := by
    apply Complex.ext <;>
      (simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im]; ring)
  rw [h1, h2, hasDerivAt_complex_of_real_pair, hasDerivAt_complex_of_real_pair]

/-- **Section 4 (4-variable linear kinetic characterization)**: the Cauchy--Riemann 4-variable
linear system has no negative cross-effects if and only if `c = d = C = D = 0`, `0 ≤ b`, and
`0 ≤ A`. -/
theorem hasNoNegativeCrossEffect_lin4CR_iff (a b c d A B C D : ℝ) :
    HasNoNegativeCrossEffect
        (Sum.elim ![lin4Poly a b c d, lin4Poly A B C D]
          ![lin4Poly (-c) (-d) a b, lin4Poly (-C) (-D) A B]) ↔
      c = 0 ∧ d = 0 ∧ C = 0 ∧ D = 0 ∧ 0 ≤ b ∧ 0 ≤ A := by
  rw [hasNoNegativeCrossEffect_iff]
  let e : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 →₀ ℕ) := fun k ↦ Finsupp.single k 1
  constructor
  · intro h
    have hb : 0 ≤ b := by
      simpa [e, coeff_lin4Poly] using h (Sum.inl 0) (e (Sum.inl 1)) (by simp [e])
    have hc1 : 0 ≤ c := by
      simpa [e, coeff_lin4Poly] using h (Sum.inl 0) (e (Sum.inr 0)) (by simp [e])
    have hd1 : 0 ≤ d := by
      simpa [e, coeff_lin4Poly] using h (Sum.inl 0) (e (Sum.inr 1)) (by simp [e])
    have hA : 0 ≤ A := by
      simpa [e, coeff_lin4Poly] using h (Sum.inl 1) (e (Sum.inl 0)) (by simp [e])
    have hC1 : 0 ≤ C := by
      simpa [e, coeff_lin4Poly] using h (Sum.inl 1) (e (Sum.inr 0)) (by simp [e])
    have hD1 : 0 ≤ D := by
      simpa [e, coeff_lin4Poly] using h (Sum.inl 1) (e (Sum.inr 1)) (by simp [e])
    have hc2 : 0 ≤ -c := by
      simpa [e, coeff_lin4Poly] using h (Sum.inr 0) (e (Sum.inl 0)) (by simp [e])
    have hd2 : 0 ≤ -d := by
      simpa [e, coeff_lin4Poly] using h (Sum.inr 0) (e (Sum.inl 1)) (by simp [e])
    have hC2 : 0 ≤ -C := by
      simpa [e, coeff_lin4Poly] using h (Sum.inr 1) (e (Sum.inl 0)) (by simp [e])
    have hD2 : 0 ≤ -D := by
      simpa [e, coeff_lin4Poly] using h (Sum.inr 1) (e (Sum.inl 1)) (by simp [e])
    exact ⟨by linarith, by linarith, by linarith, by linarith, hb, hA⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hb, hA⟩ i m hm
    rcases i with i | i <;> fin_cases i
    · have hm' : m (Sum.inl 0) = 0 := hm
      change 0 ≤ (lin4Poly a b 0 0).coeff m
      rw [coeff_lin4Poly]
      simp only [hm', zero_ne_one, false_and, ↓reduceIte, ite_self, zero_add, add_zero]
      exact ite_nonneg_of_nonneg hb
    · have hm' : m (Sum.inl 1) = 0 := hm
      change 0 ≤ (lin4Poly A B 0 0).coeff m
      rw [coeff_lin4Poly]
      simp only [hm', zero_ne_one, false_and, and_false, ↓reduceIte, ite_self, add_zero]
      exact ite_nonneg_of_nonneg hA
    · have hm' : m (Sum.inr 0) = 0 := hm
      change 0 ≤ (lin4Poly (-0) (-0) a b).coeff m
      rw [coeff_lin4Poly]
      simp only [hm', neg_zero, zero_ne_one, false_and, and_false, ↓reduceIte, ite_self, zero_add]
      exact ite_nonneg_of_nonneg hb
    · have hm' : m (Sum.inr 1) = 0 := hm
      change 0 ≤ (lin4Poly (-0) (-0) A B).coeff m
      rw [coeff_lin4Poly]
      simp only [hm', neg_zero, zero_ne_one, and_false, ↓reduceIte, ite_self, zero_add, add_zero]
      exact ite_nonneg_of_nonneg hA

/-- **Section 4 (kinetic linear decoupling)**: when a 4-variable linear Cauchy--Riemann system
is kinetic, all cross-coupling coefficients vanish and `(x₁, x₂)` and `(y₁, y₂)` decouple into
two identical 2-variable linear systems with matrix `[[a, b], [A, B]]`. -/
theorem lin4CR_kinetic_decouple {a b c d A B C D : ℝ}
    (hkin : HasNoNegativeCrossEffect
      (Sum.elim ![lin4Poly a b c d, lin4Poly A B C D]
        ![lin4Poly (-c) (-d) a b, lin4Poly (-C) (-D) A B])) :
    Sum.elim ![lin4Poly a b c d, lin4Poly A B C D]
        ![lin4Poly (-c) (-d) a b, lin4Poly (-C) (-D) A B] =
      Sum.elim ![lin4Poly a b 0 0, lin4Poly A B 0 0]
        ![lin4Poly 0 0 a b, lin4Poly 0 0 A B] := by
  rcases (hasNoNegativeCrossEffect_lin4CR_iff a b c d A B C D).mp hkin with
    ⟨rfl, rfl, rfl, rfl, _, _⟩
  simp only [neg_zero]

/-! ## Section 4: Four-Variable Quadratic Systems -/

/-- General 15-term 4-variable quadratic polynomial in `MvPolynomial (Fin 2 ⊕ Fin 2) ℝ`, with
coefficients `p 0, ..., p 14` corresponding to `j₁, ..., j₁₅` multiplying
`x₁², x₂², y₁², y₂², x₁x₂, y₁y₂, x₁y₁, x₁y₂, x₂y₁, x₂y₂, x₁, x₂, y₁, y₂, 1`. -/
noncomputable def quad4Poly (p : Fin 15 → ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  MvPolynomial.C (p 0) * MvPolynomial.X (Sum.inl 0) ^ 2 +
    MvPolynomial.C (p 1) * MvPolynomial.X (Sum.inl 1) ^ 2 +
    MvPolynomial.C (p 2) * MvPolynomial.X (Sum.inr 0) ^ 2 +
    MvPolynomial.C (p 3) * MvPolynomial.X (Sum.inr 1) ^ 2 +
    MvPolynomial.C (p 4) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) +
    MvPolynomial.C (p 5) * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.C (p 6) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C (p 7) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.C (p 8) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C (p 9) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.C (p 10) * MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.C (p 11) * MvPolynomial.X (Sum.inl 1) +
    MvPolynomial.C (p 12) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C (p 13) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.C (p 14)

/-- Definitional unfolding of `quad4Poly`. -/
theorem quad4Poly_def (p : Fin 15 → ℝ) :
    quad4Poly p =
      MvPolynomial.C (p 0) * MvPolynomial.X (Sum.inl 0) ^ 2 +
        MvPolynomial.C (p 1) * MvPolynomial.X (Sum.inl 1) ^ 2 +
        MvPolynomial.C (p 2) * MvPolynomial.X (Sum.inr 0) ^ 2 +
        MvPolynomial.C (p 3) * MvPolynomial.X (Sum.inr 1) ^ 2 +
        MvPolynomial.C (p 4) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.C (p 5) * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) +
        MvPolynomial.C (p 6) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.C (p 7) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1) +
        MvPolynomial.C (p 8) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.C (p 9) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1) +
        MvPolynomial.C (p 10) * MvPolynomial.X (Sum.inl 0) +
        MvPolynomial.C (p 11) * MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.C (p 12) * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.C (p 13) * MvPolynomial.X (Sum.inr 1) +
        MvPolynomial.C (p 14) := by rfl

/-- Evaluation of `quad4Poly` at `w : Fin 2 ⊕ Fin 2 → ℝ`. -/
@[simp]
theorem eval_quad4Poly (p : Fin 15 → ℝ) (w : Fin 2 ⊕ Fin 2 → ℝ) :
    MvPolynomial.eval w (quad4Poly p) =
      p 0 * w (Sum.inl 0) ^ 2 + p 1 * w (Sum.inl 1) ^ 2 +
        p 2 * w (Sum.inr 0) ^ 2 + p 3 * w (Sum.inr 1) ^ 2 +
        p 4 * w (Sum.inl 0) * w (Sum.inl 1) + p 5 * w (Sum.inr 0) * w (Sum.inr 1) +
        p 6 * w (Sum.inl 0) * w (Sum.inr 0) + p 7 * w (Sum.inl 0) * w (Sum.inr 1) +
        p 8 * w (Sum.inl 1) * w (Sum.inr 0) + p 9 * w (Sum.inl 1) * w (Sum.inr 1) +
        p 10 * w (Sum.inl 0) + p 11 * w (Sum.inl 1) +
        p 12 * w (Sum.inr 0) + p 13 * w (Sum.inr 1) + p 14 := by
  simp [quad4Poly_def]

private lemma pderiv_quad4Poly (p : Fin 15 → ℝ) :
    MvPolynomial.pderiv (Sum.inl 0) (quad4Poly p) =
        MvPolynomial.C (p 10) + lin4Poly (2 * p 0) (p 4) (p 6) (p 7) ∧
    MvPolynomial.pderiv (Sum.inl 1) (quad4Poly p) =
        MvPolynomial.C (p 11) + lin4Poly (p 4) (2 * p 1) (p 8) (p 9) ∧
    MvPolynomial.pderiv (Sum.inr 0) (quad4Poly p) =
        MvPolynomial.C (p 12) + lin4Poly (p 6) (p 8) (2 * p 2) (p 5) ∧
    MvPolynomial.pderiv (Sum.inr 1) (quad4Poly p) =
        MvPolynomial.C (p 13) + lin4Poly (p 7) (p 9) (p 5) (2 * p 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [quad4Poly_def, lin4Poly_def]
     simp only [sq, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
       MvPolynomial.pderiv_X, Pi.single_apply, map_mul, map_ofNat]
     norm_num
     ring)

private lemma coeff_quad4Poly (p : Fin 15 → ℝ) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (quad4Poly p).coeff m =
      (if m (Sum.inl 0) = 2 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then p 0 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 2 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then p 1 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 2 ∧ m (Sum.inr 1) = 0 then p 2 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 2 then p 3 else 0) +
      (if m (Sum.inl 0) = 1 ∧ m (Sum.inl 1) = 1 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then p 4 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 1 ∧ m (Sum.inr 1) = 1 then p 5 else 0) +
      (if m (Sum.inl 0) = 1 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 1 ∧ m (Sum.inr 1) = 0 then p 6 else 0) +
      (if m (Sum.inl 0) = 1 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 1 then p 7 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 1 ∧
          m (Sum.inr 0) = 1 ∧ m (Sum.inr 1) = 0 then p 8 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 1 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 1 then p 9 else 0) +
      (if m (Sum.inl 0) = 1 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then p 10 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 1 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then p 11 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 1 ∧ m (Sum.inr 1) = 0 then p 12 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 1 then p 13 else 0) +
      (if m (Sum.inl 0) = 0 ∧ m (Sum.inl 1) = 0 ∧
          m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0 then p 14 else 0) := by
  rw [quad4Poly_def]
  repeat rw [coeff_add_apply4]
  rw [coeff_C_mul_X4_sq, coeff_C_mul_X4_sq, coeff_C_mul_X4_sq, coeff_C_mul_X4_sq,
    coeff_C_mul_X4_mul_X4, coeff_C_mul_X4_mul_X4, coeff_C_mul_X4_mul_X4,
    coeff_C_mul_X4_mul_X4, coeff_C_mul_X4_mul_X4, coeff_C_mul_X4_mul_X4,
    coeff_C_mul_X4, coeff_C_mul_X4, coeff_C_mul_X4, coeff_C_mul_X4, MvPolynomial.coeff_C]
  simp [finsupp4_eq_iff]

/-- **Section 4 (single-component 4-variable quadratic Cauchy--Riemann characterization)**: a
pair `(quad4Poly j, quad4Poly k)` satisfies the 4-variable Cauchy--Riemann equations if and
only if all 18 coefficient relations hold. -/
theorem satisfiesCauchyRiemann_quad4_pair_iff (j k : Fin 15 → ℝ) :
    (∀ m : Fin 2,
        MvPolynomial.pderiv (Sum.inl m) (quad4Poly j) =
          MvPolynomial.pderiv (Sum.inr m) (quad4Poly k) ∧
        MvPolynomial.pderiv (Sum.inr m) (quad4Poly j) =
          -MvPolynomial.pderiv (Sum.inl m) (quad4Poly k)) ↔
      k 0 = -j 6 / 2 ∧ k 1 = -j 9 / 2 ∧ k 2 = j 6 / 2 ∧ k 3 = j 9 / 2 ∧
      k 4 = -j 7 ∧ k 5 = j 7 ∧ k 6 = 2 * j 0 ∧ k 7 = j 4 ∧ k 8 = j 4 ∧
      k 9 = 2 * j 1 ∧ k 10 = -j 12 ∧ k 11 = -j 13 ∧ k 12 = j 10 ∧ k 13 = j 11 ∧
      j 2 = -j 0 ∧ j 3 = -j 1 ∧ j 5 = -j 4 ∧ j 8 = j 7 := by
  rw [Fin.forall_fin_two]
  simp only [(pderiv_quad4Poly j).1, (pderiv_quad4Poly j).2.1,
    (pderiv_quad4Poly j).2.2.1, (pderiv_quad4Poly j).2.2.2,
    (pderiv_quad4Poly k).1, (pderiv_quad4Poly k).2.1,
    (pderiv_quad4Poly k).2.2.1, (pderiv_quad4Poly k).2.2.2,
    neg_affine4, affine4_eq_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10⟩⟩,
      ⟨⟨h11, h12, h13, h14, h15⟩, ⟨h16, h17, h18, h19, h20⟩⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩⟩

/-- **Section 4 (full 4-variable quadratic Cauchy--Riemann characterization)**: the 4-variable
quadratic system `(quad4Poly j, quad4Poly J)` and `(quad4Poly k, quad4Poly K)` satisfies
`SatisfiesCauchyRiemann 2` if and only if both pairs satisfy the 18 coefficient relations. -/
theorem satisfiesCauchyRiemann_quad4_iff (j k J K : Fin 15 → ℝ) :
    SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K] ↔
      (k 0 = -j 6 / 2 ∧ k 1 = -j 9 / 2 ∧ k 2 = j 6 / 2 ∧ k 3 = j 9 / 2 ∧
        k 4 = -j 7 ∧ k 5 = j 7 ∧ k 6 = 2 * j 0 ∧ k 7 = j 4 ∧ k 8 = j 4 ∧
        k 9 = 2 * j 1 ∧ k 10 = -j 12 ∧ k 11 = -j 13 ∧ k 12 = j 10 ∧ k 13 = j 11 ∧
        j 2 = -j 0 ∧ j 3 = -j 1 ∧ j 5 = -j 4 ∧ j 8 = j 7) ∧
      (K 0 = -J 6 / 2 ∧ K 1 = -J 9 / 2 ∧ K 2 = J 6 / 2 ∧ K 3 = J 9 / 2 ∧
        K 4 = -J 7 ∧ K 5 = J 7 ∧ K 6 = 2 * J 0 ∧ K 7 = J 4 ∧ K 8 = J 4 ∧
        K 9 = 2 * J 1 ∧ K 10 = -J 12 ∧ K 11 = -J 13 ∧ K 12 = J 10 ∧ K 13 = J 11 ∧
        J 2 = -J 0 ∧ J 3 = -J 1 ∧ J 5 = -J 4 ∧ J 8 = J 7) := by
  rw [satisfiesCauchyRiemann_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, satisfiesCauchyRiemann_quad4_pair_iff]

/-- **Section 4 (complex quadratic identity)**: under the 4-variable Cauchy--Riemann
conditions, `eval (Sum.elim x y) (quad4Poly j) + i * eval (Sum.elim x y) (quad4Poly k)` equals
the complex quadratic polynomial in `z₁ = x 0 + i y 0`, `z₂ = x 1 + i y 1`. -/
theorem quad4_complex_eq (j k : Fin 15 → ℝ)
    (hCR : ∀ m : Fin 2,
      MvPolynomial.pderiv (Sum.inl m) (quad4Poly j) =
        MvPolynomial.pderiv (Sum.inr m) (quad4Poly k) ∧
      MvPolynomial.pderiv (Sum.inr m) (quad4Poly j) =
        -MvPolynomial.pderiv (Sum.inl m) (quad4Poly k))
    (x y : Fin 2 → ℝ) :
    (MvPolynomial.eval (Sum.elim x y) (quad4Poly j) : ℂ) +
        (MvPolynomial.eval (Sum.elim x y) (quad4Poly k) : ℂ) * I =
      ((j 0 : ℂ) - ((j 6 / 2 : ℝ) : ℂ) * I) * ((x 0 : ℂ) + (y 0 : ℂ) * I) ^ 2 +
        ((j 1 : ℂ) - ((j 9 / 2 : ℝ) : ℂ) * I) * ((x 1 : ℂ) + (y 1 : ℂ) * I) ^ 2 +
        ((j 4 : ℂ) - (j 7 : ℂ) * I) *
          ((x 0 : ℂ) + (y 0 : ℂ) * I) * ((x 1 : ℂ) + (y 1 : ℂ) * I) +
        ((j 10 : ℂ) - (j 12 : ℂ) * I) * ((x 0 : ℂ) + (y 0 : ℂ) * I) +
        ((j 11 : ℂ) - (j 13 : ℂ) * I) * ((x 1 : ℂ) + (y 1 : ℂ) * I) +
        ((j 14 : ℂ) + (k 14 : ℂ) * I) := by
  rcases (satisfiesCauchyRiemann_quad4_pair_iff j k).mp hCR with
    ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13,
      hj2, hj3, hj5, hj8⟩
  apply Complex.ext
  · simp only [eval_quad4Poly, Sum.elim_inl, Sum.elim_inr, sq, add_re, sub_re, mul_re,
      ofReal_re, ofReal_im, I_re, I_im, add_im, sub_im, mul_im, hj2, hj3, hj5, hj8]
    ring
  · simp only [eval_quad4Poly, Sum.elim_inl, Sum.elim_inr, sq, add_re, sub_re, mul_re,
      ofReal_re, ofReal_im, I_re, I_im, add_im, sub_im, mul_im,
      hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13]
    ring

/-- **Section 4 (4-variable quadratic complex ODE reduction)**: under the Cauchy--Riemann
conditions, `(x, y)` solves the 4-variable real quadratic ODE at `t` if and only if
`z₁ = x 0 + i y 0`, `z₂ = x 1 + i y 1` solve the 2-variable complex quadratic ODE at `t`. -/
theorem hasDerivAt_quad4Complex_iff (j k J K : Fin 15 → ℝ)
    (hCR : SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K])
    {x y : ℝ → Fin 2 → ℝ} {t : ℝ} :
    (HasDerivAt (fun s : ℝ ↦ (x s 0 : ℂ) + (y s 0 : ℂ) * I)
        (((j 0 : ℂ) - ((j 6 / 2 : ℝ) : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) ^ 2 +
          ((j 1 : ℂ) - ((j 9 / 2 : ℝ) : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) ^ 2 +
          ((j 4 : ℂ) - (j 7 : ℂ) * I) *
            ((x t 0 : ℂ) + (y t 0 : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) +
          ((j 10 : ℂ) - (j 12 : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) +
          ((j 11 : ℂ) - (j 13 : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) +
          ((j 14 : ℂ) + (k 14 : ℂ) * I)) t ∧
      HasDerivAt (fun s : ℝ ↦ (x s 1 : ℂ) + (y s 1 : ℂ) * I)
        (((J 0 : ℂ) - ((J 6 / 2 : ℝ) : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) ^ 2 +
          ((J 1 : ℂ) - ((J 9 / 2 : ℝ) : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) ^ 2 +
          ((J 4 : ℂ) - (J 7 : ℂ) * I) *
            ((x t 0 : ℂ) + (y t 0 : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) +
          ((J 10 : ℂ) - (J 12 : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) +
          ((J 11 : ℂ) - (J 13 : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) +
          ((J 14 : ℂ) + (K 14 : ℂ) * I)) t) ↔
      (HasDerivAt (fun s : ℝ ↦ x s 0)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly j)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s 0)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly k)) t) ∧
      (HasDerivAt (fun s : ℝ ↦ x s 1)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly J)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s 1)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly K)) t) := by
  have hCR0 : ∀ m : Fin 2,
      MvPolynomial.pderiv (Sum.inl m) (quad4Poly j) =
        MvPolynomial.pderiv (Sum.inr m) (quad4Poly k) ∧
      MvPolynomial.pderiv (Sum.inr m) (quad4Poly j) =
        -MvPolynomial.pderiv (Sum.inl m) (quad4Poly k) :=
    fun m ↦ by simpa using satisfiesCauchyRiemann_iff.mp hCR 0 m
  have hCR1 : ∀ m : Fin 2,
      MvPolynomial.pderiv (Sum.inl m) (quad4Poly J) =
        MvPolynomial.pderiv (Sum.inr m) (quad4Poly K) ∧
      MvPolynomial.pderiv (Sum.inr m) (quad4Poly J) =
        -MvPolynomial.pderiv (Sum.inl m) (quad4Poly K) :=
    fun m ↦ by simpa using satisfiesCauchyRiemann_iff.mp hCR 1 m
  let f : (Fin 2 → ℂ) → Fin 2 → ℂ := fun z ↦
    ![((j 0 : ℂ) - ((j 6 / 2 : ℝ) : ℂ) * I) * z 0 ^ 2 +
        ((j 1 : ℂ) - ((j 9 / 2 : ℝ) : ℂ) * I) * z 1 ^ 2 +
        ((j 4 : ℂ) - (j 7 : ℂ) * I) * z 0 * z 1 +
        ((j 10 : ℂ) - (j 12 : ℂ) * I) * z 0 +
        ((j 11 : ℂ) - (j 13 : ℂ) * I) * z 1 + ((j 14 : ℂ) + (k 14 : ℂ) * I),
      ((J 0 : ℂ) - ((J 6 / 2 : ℝ) : ℂ) * I) * z 0 ^ 2 +
        ((J 1 : ℂ) - ((J 9 / 2 : ℝ) : ℂ) * I) * z 1 ^ 2 +
        ((J 4 : ℂ) - (J 7 : ℂ) * I) * z 0 * z 1 +
        ((J 10 : ℂ) - (J 12 : ℂ) * I) * z 0 +
        ((J 11 : ℂ) - (J 13 : ℂ) * I) * z 1 + ((J 14 : ℂ) + (K 14 : ℂ) * I)]
  have hf : ∀ (a b : Fin 2 → ℝ) (i : Fin 2),
      f (fun r ↦ (a r : ℂ) + (b r : ℂ) * I) i =
        (MvPolynomial.eval (Sum.elim a b) (![quad4Poly j, quad4Poly J] i) : ℂ) +
          (MvPolynomial.eval (Sum.elim a b) (![quad4Poly k, quad4Poly K] i) : ℂ) * I := by
    intro a b i
    fin_cases i
    · exact (quad4_complex_eq j k hCR0 a b).symm
    · exact (quad4_complex_eq J K hCR1 a b).symm
  simpa only [Fin.forall_fin_two, f, Matrix.cons_val_zero, Matrix.cons_val_one] using
    hasDerivAt_multiComplex_iff hf (x := x) (y := y) (t := t)

/-- **Section 4 (4-variable quadratic kinetic characterization)**: a 4-variable quadratic
Cauchy--Riemann system has no negative cross-effects if and only if
`j₁, j₇ ≤ 0`, `j₂ = j₅ = j₈ = j₁₀ = j₁₃ = j₁₄ = 0`, `j₁₂, j₁₅, k₁₅ ≥ 0` and
`J₂, J₁₀ ≤ 0`, `J₁ = J₅ = J₇ = J₈ = J₁₃ = J₁₄ = 0`, `J₁₁, J₁₅, K₁₅ ≥ 0`. -/
theorem hasNoNegativeCrossEffect_quad4CR_iff (j k J K : Fin 15 → ℝ)
    (hCR : SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K]) :
    HasNoNegativeCrossEffect
        (Sum.elim ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K]) ↔
      (j 0 ≤ 0 ∧ j 6 ≤ 0 ∧ j 1 = 0 ∧ j 4 = 0 ∧ j 7 = 0 ∧ j 9 = 0 ∧
        j 12 = 0 ∧ j 13 = 0 ∧ 0 ≤ j 11 ∧ 0 ≤ j 14 ∧ 0 ≤ k 14) ∧
      (J 1 ≤ 0 ∧ J 9 ≤ 0 ∧ J 0 = 0 ∧ J 4 = 0 ∧ J 6 = 0 ∧ J 7 = 0 ∧
        J 12 = 0 ∧ J 13 = 0 ∧ 0 ≤ J 10 ∧ 0 ≤ J 14 ∧ 0 ≤ K 14) := by
  rcases (satisfiesCauchyRiemann_quad4_iff j k J K).mp hCR with
    ⟨⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13,
      hj2, hj3, hj5, hj8⟩,
     ⟨hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8, hK9, hK10, hK11, hK12, hK13,
      hJ2, hJ3, hJ5, hJ8⟩⟩
  rw [hasNoNegativeCrossEffect_iff]
  let e : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 →₀ ℕ) := fun v ↦ Finsupp.single v 1
  let e2 : Fin 2 ⊕ Fin 2 → (Fin 2 ⊕ Fin 2 →₀ ℕ) := fun v ↦ Finsupp.single v 2
  constructor
  · intro h
    have hj1a : 0 ≤ j 1 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inl 0) (e2 (Sum.inl 1)) (by simp [e2])
    have hj2a : 0 ≤ j 2 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inl 0) (e2 (Sum.inr 0)) (by simp [e2])
    have hj3a : 0 ≤ j 3 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inl 0) (e2 (Sum.inr 1)) (by simp [e2])
    have hj5a : 0 ≤ j 5 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inl 0) (e (Sum.inr 0) + e (Sum.inr 1)) (by simp [e])
    have hj8a : 0 ≤ j 8 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inl 0) (e (Sum.inl 1) + e (Sum.inr 0)) (by simp [e])
    have hj9a : 0 ≤ j 9 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inl 0) (e (Sum.inl 1) + e (Sum.inr 1)) (by simp [e])
    have hj11a : 0 ≤ j 11 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inl 0) (e (Sum.inl 1)) (by simp [e])
    have hj12a : 0 ≤ j 12 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inl 0) (e (Sum.inr 0)) (by simp [e])
    have hj13a : 0 ≤ j 13 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inl 0) (e (Sum.inr 1)) (by simp [e])
    have hj14a : 0 ≤ j 14 := by simpa [coeff_quad4Poly] using h (Sum.inl 0) 0 (by simp)
    have hk0a : 0 ≤ k 0 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inr 0) (e2 (Sum.inl 0)) (by simp [e2])
    have hk1a : 0 ≤ k 1 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inr 0) (e2 (Sum.inl 1)) (by simp [e2])
    have hk4a : 0 ≤ k 4 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inr 0) (e (Sum.inl 0) + e (Sum.inl 1)) (by simp [e])
    have hk7a : 0 ≤ k 7 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inr 0) (e (Sum.inl 0) + e (Sum.inr 1)) (by simp [e])
    have hk10a : 0 ≤ k 10 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inr 0) (e (Sum.inl 0)) (by simp [e])
    have hk11a : 0 ≤ k 11 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inr 0) (e (Sum.inl 1)) (by simp [e])
    have hk14a : 0 ≤ k 14 := by simpa [coeff_quad4Poly] using h (Sum.inr 0) 0 (by simp)
    have hJ0a : 0 ≤ J 0 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inl 1) (e2 (Sum.inl 0)) (by simp [e2])
    have hJ2a : 0 ≤ J 2 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inl 1) (e2 (Sum.inr 0)) (by simp [e2])
    have hJ3a : 0 ≤ J 3 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inl 1) (e2 (Sum.inr 1)) (by simp [e2])
    have hJ5a : 0 ≤ J 5 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inl 1) (e (Sum.inr 0) + e (Sum.inr 1)) (by simp [e])
    have hJ6a : 0 ≤ J 6 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inl 1) (e (Sum.inl 0) + e (Sum.inr 0)) (by simp [e])
    have hJ7a : 0 ≤ J 7 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inl 1) (e (Sum.inl 0) + e (Sum.inr 1)) (by simp [e])
    have hJ10a : 0 ≤ J 10 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inl 1) (e (Sum.inl 0)) (by simp [e])
    have hJ12a : 0 ≤ J 12 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inl 1) (e (Sum.inr 0)) (by simp [e])
    have hJ13a : 0 ≤ J 13 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inl 1) (e (Sum.inr 1)) (by simp [e])
    have hJ14a : 0 ≤ J 14 := by simpa [coeff_quad4Poly] using h (Sum.inl 1) 0 (by simp)
    have hK0a : 0 ≤ K 0 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inr 1) (e2 (Sum.inl 0)) (by simp [e2])
    have hK1a : 0 ≤ K 1 := by
      simpa [e2, coeff_quad4Poly] using h (Sum.inr 1) (e2 (Sum.inl 1)) (by simp [e2])
    have hK4a : 0 ≤ K 4 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inr 1) (e (Sum.inl 0) + e (Sum.inl 1)) (by simp [e])
    have hK8a : 0 ≤ K 8 := by
      simpa [e, coeff_quad4Poly, Finsupp.add_apply] using
        h (Sum.inr 1) (e (Sum.inl 1) + e (Sum.inr 0)) (by simp [e])
    have hK10a : 0 ≤ K 10 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inr 1) (e (Sum.inl 0)) (by simp [e])
    have hK11a : 0 ≤ K 11 := by
      simpa [e, coeff_quad4Poly] using h (Sum.inr 1) (e (Sum.inl 1)) (by simp [e])
    have hK14a : 0 ≤ K 14 := by simpa [coeff_quad4Poly] using h (Sum.inr 1) 0 (by simp)
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, hj11a, hj14a, hk14a⟩,
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, hJ10a, hJ14a, hK14a⟩⟩
  · rintro ⟨⟨hj0, hj6, hj1, hj4, hj7, hj9, hj12, hj13, hj11, hj14, hk14⟩,
      ⟨hJ1, hJ9, hJ0, hJ4, hJ6, hJ7, hJ12, hJ13, hJ10, hJ14, hK14⟩⟩ i m hm
    rcases i with i | i <;> fin_cases i
    · have hm' : m (Sum.inl 0) = 0 := hm
      change 0 ≤ (quad4Poly j).coeff m
      rw [coeff_quad4Poly]
      simp only [hm', hj2, hj3, hj5, hj8, hj1, hj4, hj7, hj9, hj12, hj13, neg_zero,
        OfNat.zero_ne_ofNat, zero_ne_one, false_and, ↓reduceIte, ite_self, zero_add, add_zero]
      exact add_nonneg (add_nonneg (ite_nonneg_of_nonneg (by linarith))
        (ite_nonneg_of_nonneg hj11)) (ite_nonneg_of_nonneg hj14)
    · have hm' : m (Sum.inl 1) = 0 := hm
      change 0 ≤ (quad4Poly J).coeff m
      rw [coeff_quad4Poly]
      simp only [hm', hJ2, hJ3, hJ5, hJ0, hJ4, hJ6, hJ7, hJ12, hJ13, neg_zero,
        OfNat.zero_ne_ofNat, zero_ne_one, false_and, and_false, ↓reduceIte, ite_self,
        zero_add, add_zero]
      exact add_nonneg (add_nonneg (ite_nonneg_of_nonneg (by linarith))
        (ite_nonneg_of_nonneg hJ10)) (ite_nonneg_of_nonneg hJ14)
    · have hm' : m (Sum.inr 0) = 0 := hm
      change 0 ≤ (quad4Poly k).coeff m
      rw [coeff_quad4Poly]
      simp only [hm', hk0, hk1, hk3, hk4, hk7, hk9, hk10, hk11, hk13,
        hj1, hj4, hj7, hj9, hj12, hj13, neg_zero, zero_div, mul_zero,
        OfNat.zero_ne_ofNat, zero_ne_one, false_and, and_false, ↓reduceIte, ite_self, add_zero]
      exact add_nonneg (add_nonneg (ite_nonneg_of_nonneg (by linarith))
        (ite_nonneg_of_nonneg hj11)) (ite_nonneg_of_nonneg hk14)
    · have hm' : m (Sum.inr 1) = 0 := hm
      change 0 ≤ (quad4Poly K).coeff m
      rw [coeff_quad4Poly]
      simp only [hm', hK0, hK1, hK2, hK4, hK6, hK8, hK10, hK11, hK12,
        hJ0, hJ4, hJ6, hJ7, hJ12, hJ13, neg_zero, zero_div, mul_zero,
        OfNat.zero_ne_ofNat, zero_ne_one, and_false, ↓reduceIte, ite_self, zero_add, add_zero]
      exact add_nonneg (add_nonneg (ite_nonneg_of_nonneg (by linarith))
        (ite_nonneg_of_nonneg hJ10)) (ite_nonneg_of_nonneg hK14)

/-- **Section 4 (simplified real kinetic quadratic system)**: under the Cauchy--Riemann and
no-negative-cross-effect conditions, the four quadratic right-hand sides simplify to the
six-term real kinetic equations. -/
theorem eval_quad4Kinetic_eq (j k J K : Fin 15 → ℝ)
    (hCR : SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K])
    (hkin : HasNoNegativeCrossEffect
      (Sum.elim ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K]))
    (x y : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (quad4Poly j) =
        j 0 * x 0 ^ 2 - j 0 * y 0 ^ 2 + j 6 * x 0 * y 0 +
          j 10 * x 0 + j 11 * x 1 + j 14 ∧
    MvPolynomial.eval (Sum.elim x y) (quad4Poly k) =
        -(j 6 / 2) * x 0 ^ 2 + (j 6 / 2) * y 0 ^ 2 + 2 * j 0 * x 0 * y 0 +
          j 10 * y 0 + j 11 * y 1 + k 14 ∧
    MvPolynomial.eval (Sum.elim x y) (quad4Poly J) =
        J 1 * x 1 ^ 2 - J 1 * y 1 ^ 2 + J 9 * x 1 * y 1 +
          J 10 * x 0 + J 11 * x 1 + J 14 ∧
    MvPolynomial.eval (Sum.elim x y) (quad4Poly K) =
        -(J 9 / 2) * x 1 ^ 2 + (J 9 / 2) * y 1 ^ 2 + 2 * J 1 * x 1 * y 1 +
          J 10 * y 0 + J 11 * y 1 + K 14 := by
  rcases (satisfiesCauchyRiemann_quad4_iff j k J K).mp hCR with
    ⟨⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13,
      hj2, hj3, hj5, hj8⟩,
     ⟨hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8, hK9, hK10, hK11, hK12, hK13,
      hJ2, hJ3, hJ5, hJ8⟩⟩
  rcases (hasNoNegativeCrossEffect_quad4CR_iff j k J K hCR).mp hkin with
    ⟨⟨_, _, hj1, hj4, hj7, hj9, hj12, hj13, _, _, _⟩,
     ⟨_, _, hJ0, hJ4, hJ6, hJ7, hJ12, hJ13, _, _, _⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [eval_quad4Poly, Sum.elim_inl, Sum.elim_inr,
      hj2, hj3, hj5, hj8, hj1, hj4, hj7, hj9, hj12, hj13]; ring
  · simp only [eval_quad4Poly, Sum.elim_inl, Sum.elim_inr,
      hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13,
      hj1, hj4, hj7, hj9, hj12, hj13]; ring
  · simp only [eval_quad4Poly, Sum.elim_inl, Sum.elim_inr,
      hJ2, hJ3, hJ5, hJ8, hJ0, hJ4, hJ6, hJ7, hJ12, hJ13]; ring
  · simp only [eval_quad4Poly, Sum.elim_inl, Sum.elim_inr,
      hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8, hK9, hK10, hK11, hK12, hK13,
      hJ0, hJ4, hJ6, hJ7, hJ12, hJ13]; ring

/-- **Section 4 (repaired complex kinetic 4-variable quadratic ODE reduction)**: under the
Cauchy--Riemann and no-negative-cross-effect conditions, `(x, y)` solves the 4-variable real
kinetic quadratic ODE at `t` if and only if `z₁ = x 0 + i y 0`, `z₂ = x 1 + i y 1` solve
`\dot{z}₁ = (j₁ - i j₇/2) z₁² + j₁₁ z₁ + j₁₂ z₂ + (j₁₅ + i k₁₅)` and
`\dot{z}₂ = (J₂ - i J₁₀/2) z₂² + J₁₁ z₁ + J₁₂ z₂ + (J₁₅ + i K₁₅)` at `t`. -/
theorem hasDerivAt_quad4KineticComplex_iff (j k J K : Fin 15 → ℝ)
    (hCR : SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K])
    (hkin : HasNoNegativeCrossEffect
      (Sum.elim ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K]))
    {x y : ℝ → Fin 2 → ℝ} {t : ℝ} :
    (HasDerivAt (fun s : ℝ ↦ (x s 0 : ℂ) + (y s 0 : ℂ) * I)
        (((j 0 : ℂ) - ((j 6 / 2 : ℝ) : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) ^ 2 +
          (j 10 : ℂ) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) +
          (j 11 : ℂ) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) +
          ((j 14 : ℂ) + (k 14 : ℂ) * I)) t ∧
      HasDerivAt (fun s : ℝ ↦ (x s 1 : ℂ) + (y s 1 : ℂ) * I)
        (((J 1 : ℂ) - ((J 9 / 2 : ℝ) : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) ^ 2 +
          (J 10 : ℂ) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) +
          (J 11 : ℂ) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) +
          ((J 14 : ℂ) + (K 14 : ℂ) * I)) t) ↔
      (HasDerivAt (fun s : ℝ ↦ x s 0)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly j)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s 0)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly k)) t) ∧
      (HasDerivAt (fun s : ℝ ↦ x s 1)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly J)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s 1)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (quad4Poly K)) t) := by
  rcases (hasNoNegativeCrossEffect_quad4CR_iff j k J K hCR).mp hkin with
    ⟨⟨_, _, hj1, hj4, hj7, hj9, hj12, hj13, _, _, _⟩,
     ⟨_, _, hJ0, hJ4, hJ6, hJ7, hJ12, hJ13, _, _, _⟩⟩
  have h := hasDerivAt_quad4Complex_iff j k J K hCR (x := x) (y := y) (t := t)
  simp only [hj1, hj4, hj7, hj9, hj12, hj13, hJ0, hJ4, hJ6, hJ7, hJ12, hJ13,
    zero_div, ofReal_zero, zero_mul, sub_zero, add_zero, zero_add] at h
  exact h

/-! ## Section 4: Homogeneous Two-Variable Complex Quadratic Reduction -/

/-- **Section 4 (time elimination for homogeneous quadratic complex ODEs)**: if `(z₁, z₂)`
solves `\dot{z}₁ = a z₁² + b z₁ z₂ + c z₂²`, `\dot{z}₂ = A z₁² + B z₁ z₂ + C z₂²` at `t`
with `z₂ = Z ∘ z₁`, `HasDerivAt Z Z' (z₁ t)`, and `U(ζ) = Z(ζ) / ζ`, then
`Z' = (A + B U(z₁ t) + C U(z₁ t)²) / (a + b U(z₁ t) + c U(z₁ t)²)` whenever `z₁ t ≠ 0` and
`a + b U(z₁ t) + c U(z₁ t)² ≠ 0`. -/
theorem homQuad_Z_deriv_eq {a b c A B C Z' : ℂ} {z₁ z₂ : ℝ → ℂ} {Z U : ℂ → ℂ} {t : ℝ}
    (hz₁ : HasDerivAt z₁ (a * z₁ t ^ 2 + b * z₁ t * z₂ t + c * z₂ t ^ 2) t)
    (hz₂ : HasDerivAt z₂ (A * z₁ t ^ 2 + B * z₁ t * z₂ t + C * z₂ t ^ 2) t)
    (hZeq : ∀ s, z₂ s = Z (z₁ s))
    (hZ : HasDerivAt Z Z' (z₁ t))
    (hUeq : ∀ ζ, U ζ = Z ζ / ζ)
    (hz₁0 : z₁ t ≠ 0)
    (hden1 : a + b * U (z₁ t) + c * U (z₁ t) ^ 2 ≠ 0) :
    Z' = (A + B * U (z₁ t) + C * U (z₁ t) ^ 2) /
      (a + b * U (z₁ t) + c * U (z₁ t) ^ 2) := by
  have hcomp : HasDerivAt z₂
      ((a * z₁ t ^ 2 + b * z₁ t * z₂ t + c * z₂ t ^ 2) * Z') t := by
    have hc := hZ.scomp t hz₁
    have heq : Z ∘ z₁ = z₂ := funext fun s ↦ (hZeq s).symm
    simpa only [heq, smul_eq_mul] using hc
  have hmul : (a * z₁ t ^ 2 + b * z₁ t * z₂ t + c * z₂ t ^ 2) * Z' =
      A * z₁ t ^ 2 + B * z₁ t * z₂ t + C * z₂ t ^ 2 :=
    hcomp.unique hz₂
  have hz₂U : z₂ t = z₁ t * U (z₁ t) := by
    rw [hZeq t, hUeq (z₁ t), mul_div_cancel₀ _ hz₁0]
  have h1 : a * z₁ t ^ 2 + b * z₁ t * z₂ t + c * z₂ t ^ 2 =
      z₁ t ^ 2 * (a + b * U (z₁ t) + c * U (z₁ t) ^ 2) := by
    rw [hz₂U]; ring
  have h2 : A * z₁ t ^ 2 + B * z₁ t * z₂ t + C * z₂ t ^ 2 =
      z₁ t ^ 2 * (A + B * U (z₁ t) + C * U (z₁ t) ^ 2) := by
    rw [hz₂U]; ring
  rw [h1, h2, mul_assoc] at hmul
  have hcancel : (a + b * U (z₁ t) + c * U (z₁ t) ^ 2) * Z' =
      A + B * U (z₁ t) + C * U (z₁ t) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 hz₁0) hmul
  rw [eq_div_iff hden1, mul_comm]
  exact hcancel

/-- **Section 4 (projective substitution `U(ζ) = Z(ζ) / ζ`)**: under the hypotheses of the
homogeneous quadratic reduction with `HasDerivAt U U' (z₁ t)`,
`z₁ t * U' + U (z₁ t) = (A + B U(z₁ t) + C U(z₁ t)²) / (a + b U(z₁ t) + c U(z₁ t)²)`. -/
theorem homQuad_U_deriv_eq {a b c A B C U' : ℂ} {z₁ z₂ : ℝ → ℂ} {Z U : ℂ → ℂ} {t : ℝ}
    (hz₁ : HasDerivAt z₁ (a * z₁ t ^ 2 + b * z₁ t * z₂ t + c * z₂ t ^ 2) t)
    (hz₂ : HasDerivAt z₂ (A * z₁ t ^ 2 + B * z₁ t * z₂ t + C * z₂ t ^ 2) t)
    (hZeq : ∀ s, z₂ s = Z (z₁ s))
    (hUeq : ∀ ζ, U ζ = Z ζ / ζ)
    (hU : HasDerivAt U U' (z₁ t))
    (hz₁0 : z₁ t ≠ 0)
    (hden1 : a + b * U (z₁ t) + c * U (z₁ t) ^ 2 ≠ 0) :
    z₁ t * U' + U (z₁ t) =
      (A + B * U (z₁ t) + C * U (z₁ t) ^ 2) /
        (a + b * U (z₁ t) + c * U (z₁ t) ^ 2) := by
  have hmulU : HasDerivAt (fun ζ : ℂ ↦ ζ * U ζ) (z₁ t * U' + U (z₁ t)) (z₁ t) := by
    simpa only [one_mul, add_comm] using (hasDerivAt_id' (z₁ t)).fun_mul hU
  have hev : Z =ᶠ[nhds (z₁ t)] fun ζ : ℂ ↦ ζ * U ζ := by
    filter_upwards [eventually_ne_nhds hz₁0] with ζ hζ
    rw [hUeq ζ, mul_div_cancel₀ _ hζ]
  have hZ : HasDerivAt Z (z₁ t * U' + U (z₁ t)) (z₁ t) :=
    hmulU.congr_of_eventuallyEq hev
  exact homQuad_Z_deriv_eq hz₁ hz₂ hZeq hZ hUeq hz₁0 hden1

/-- **Section 4 (separable ODE for `U`)**: under the homogeneous quadratic reduction and
nonvanishing denominator conditions, `U` satisfies the separable differential equation
`U' * ((a + b U + c U²) / (A + (B - a) U + (C - b) U² - c U³)) = 1 / z₁ t`. -/
theorem homQuad_separable_eq {a b c A B C U' : ℂ} {z₁ z₂ : ℝ → ℂ} {Z U : ℂ → ℂ} {t : ℝ}
    (hz₁ : HasDerivAt z₁ (a * z₁ t ^ 2 + b * z₁ t * z₂ t + c * z₂ t ^ 2) t)
    (hz₂ : HasDerivAt z₂ (A * z₁ t ^ 2 + B * z₁ t * z₂ t + C * z₂ t ^ 2) t)
    (hZeq : ∀ s, z₂ s = Z (z₁ s))
    (hUeq : ∀ ζ, U ζ = Z ζ / ζ)
    (hU : HasDerivAt U U' (z₁ t))
    (hz₁0 : z₁ t ≠ 0)
    (hden1 : a + b * U (z₁ t) + c * U (z₁ t) ^ 2 ≠ 0)
    (hden2 : A + (B - a) * U (z₁ t) + (C - b) * U (z₁ t) ^ 2 - c * U (z₁ t) ^ 3 ≠ 0) :
    U' * ((a + b * U (z₁ t) + c * U (z₁ t) ^ 2) /
        (A + (B - a) * U (z₁ t) + (C - b) * U (z₁ t) ^ 2 - c * U (z₁ t) ^ 3)) =
      1 / z₁ t := by
  have hUeq' := homQuad_U_deriv_eq hz₁ hz₂ hZeq hUeq hU hz₁0 hden1
  set u := U (z₁ t)
  have h1 : (z₁ t * U' + u) * (a + b * u + c * u ^ 2) = A + B * u + C * u ^ 2 := by
    rw [hUeq', div_mul_cancel₀ _ hden1]
  have h2 : z₁ t * U' * (a + b * u + c * u ^ 2) =
      A + (B - a) * u + (C - b) * u ^ 2 - c * u ^ 3 := by
    linear_combination h1
  rw [← mul_div_assoc, div_eq_div_iff hden2 hz₁0]
  linear_combination h2

/-! ## Appendix Section 6.5: Homogeneous Four-Variable Quadratic Example -/

/-- General 10-term homogeneous 4-variable quadratic polynomial in
`MvPolynomial (Fin 2 ⊕ Fin 2) ℝ`, with coefficients `q 0, ..., q 9` multiplying
`x₁², x₂², y₁², y₂², x₁x₂, y₁y₂, x₁y₁, x₁y₂, x₂y₁, x₂y₂`. -/
noncomputable def homQuad4Poly (q : Fin 10 → ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  MvPolynomial.C (q 0) * MvPolynomial.X (Sum.inl 0) ^ 2 +
    MvPolynomial.C (q 1) * MvPolynomial.X (Sum.inl 1) ^ 2 +
    MvPolynomial.C (q 2) * MvPolynomial.X (Sum.inr 0) ^ 2 +
    MvPolynomial.C (q 3) * MvPolynomial.X (Sum.inr 1) ^ 2 +
    MvPolynomial.C (q 4) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) +
    MvPolynomial.C (q 5) * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.C (q 6) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C (q 7) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1) +
    MvPolynomial.C (q 8) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) +
    MvPolynomial.C (q 9) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1)

/-- Definitional unfolding of `homQuad4Poly`. -/
theorem homQuad4Poly_def (q : Fin 10 → ℝ) :
    homQuad4Poly q =
      MvPolynomial.C (q 0) * MvPolynomial.X (Sum.inl 0) ^ 2 +
        MvPolynomial.C (q 1) * MvPolynomial.X (Sum.inl 1) ^ 2 +
        MvPolynomial.C (q 2) * MvPolynomial.X (Sum.inr 0) ^ 2 +
        MvPolynomial.C (q 3) * MvPolynomial.X (Sum.inr 1) ^ 2 +
        MvPolynomial.C (q 4) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.C (q 5) * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) +
        MvPolynomial.C (q 6) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.C (q 7) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1) +
        MvPolynomial.C (q 8) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.C (q 9) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1) := by rfl

/-- Evaluation of `homQuad4Poly` at `w : Fin 2 ⊕ Fin 2 → ℝ`. -/
@[simp]
theorem eval_homQuad4Poly (q : Fin 10 → ℝ) (w : Fin 2 ⊕ Fin 2 → ℝ) :
    MvPolynomial.eval w (homQuad4Poly q) =
      q 0 * w (Sum.inl 0) ^ 2 + q 1 * w (Sum.inl 1) ^ 2 +
        q 2 * w (Sum.inr 0) ^ 2 + q 3 * w (Sum.inr 1) ^ 2 +
        q 4 * w (Sum.inl 0) * w (Sum.inl 1) + q 5 * w (Sum.inr 0) * w (Sum.inr 1) +
        q 6 * w (Sum.inl 0) * w (Sum.inr 0) + q 7 * w (Sum.inl 0) * w (Sum.inr 1) +
        q 8 * w (Sum.inl 1) * w (Sum.inr 0) + q 9 * w (Sum.inl 1) * w (Sum.inr 1) := by
  simp [homQuad4Poly_def]

private def homQuad4Pad (q : Fin 10 → ℝ) : Fin 15 → ℝ :=
  fun i ↦ if h : i.val < 10 then q ⟨i.val, h⟩ else 0

private lemma homQuad4Poly_eq_quad4Poly (q : Fin 10 → ℝ) :
    homQuad4Poly q = quad4Poly (homQuad4Pad q) := by
  rw [homQuad4Poly_def, quad4Poly_def]
  simp [homQuad4Pad]

/-- **Appendix Section 6.5 (homogeneous 4-variable Cauchy--Riemann characterization)**: the
homogeneous 4-variable quadratic system `(homQuad4Poly p, homQuad4Poly P)` and
`(homQuad4Poly q, homQuad4Poly Q)` satisfies `SatisfiesCauchyRiemann 2` if and only if both
pairs satisfy the 14 homogeneous quadratic Cauchy--Riemann relations. -/
theorem satisfiesCauchyRiemann_homQuad4_iff (p q P Q : Fin 10 → ℝ) :
    SatisfiesCauchyRiemann 2
        ![homQuad4Poly p, homQuad4Poly P]
        ![homQuad4Poly q, homQuad4Poly Q] ↔
      (q 0 = -p 6 / 2 ∧ q 1 = -p 9 / 2 ∧ q 2 = p 6 / 2 ∧ q 3 = p 9 / 2 ∧
        q 4 = -p 7 ∧ q 5 = p 7 ∧ q 6 = 2 * p 0 ∧ q 7 = p 4 ∧ q 8 = p 4 ∧
        q 9 = 2 * p 1 ∧ p 2 = -p 0 ∧ p 3 = -p 1 ∧ p 5 = -p 4 ∧ p 8 = p 7) ∧
      (Q 0 = -P 6 / 2 ∧ Q 1 = -P 9 / 2 ∧ Q 2 = P 6 / 2 ∧ Q 3 = P 9 / 2 ∧
        Q 4 = -P 7 ∧ Q 5 = P 7 ∧ Q 6 = 2 * P 0 ∧ Q 7 = P 4 ∧ Q 8 = P 4 ∧
        Q 9 = 2 * P 1 ∧ P 2 = -P 0 ∧ P 3 = -P 1 ∧ P 5 = -P 4 ∧ P 8 = P 7) := by
  have h1 : ![homQuad4Poly p, homQuad4Poly P] =
      ![quad4Poly (homQuad4Pad p), quad4Poly (homQuad4Pad P)] := by
    simp only [homQuad4Poly_eq_quad4Poly]
  have h2 : ![homQuad4Poly q, homQuad4Poly Q] =
      ![quad4Poly (homQuad4Pad q), quad4Poly (homQuad4Pad Q)] := by
    simp only [homQuad4Poly_eq_quad4Poly]
  rw [h1, h2, satisfiesCauchyRiemann_quad4_iff]
  simp [homQuad4Pad]

/-- **Appendix Section 6.5 (homogeneous 4-variable complex ODE reduction)**: under the
Cauchy--Riemann conditions, `(x, y)` solves the homogeneous 4-variable real quadratic ODE at
`t` if and only if `z₁ = x 0 + i y 0`, `z₂ = x 1 + i y 1` solve
`\dot{z}₁ = (p 0 - i p 6 / 2) z₁² + (p 1 - i p 9 / 2) z₂² + (p 4 - i p 7) z₁ z₂` and
`\dot{z}₂ = (P 0 - i P 6 / 2) z₁² + (P 1 - i P 9 / 2) z₂² + (P 4 - i P 7) z₁ z₂` at `t`. -/
theorem hasDerivAt_homQuad4Complex_iff (p q P Q : Fin 10 → ℝ)
    (hCR : SatisfiesCauchyRiemann 2
      ![homQuad4Poly p, homQuad4Poly P] ![homQuad4Poly q, homQuad4Poly Q])
    {x y : ℝ → Fin 2 → ℝ} {t : ℝ} :
    (HasDerivAt (fun s : ℝ ↦ (x s 0 : ℂ) + (y s 0 : ℂ) * I)
        (((p 0 : ℂ) - ((p 6 / 2 : ℝ) : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) ^ 2 +
          ((p 1 : ℂ) - ((p 9 / 2 : ℝ) : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) ^ 2 +
          ((p 4 : ℂ) - (p 7 : ℂ) * I) *
            ((x t 0 : ℂ) + (y t 0 : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I)) t ∧
      HasDerivAt (fun s : ℝ ↦ (x s 1 : ℂ) + (y s 1 : ℂ) * I)
        (((P 0 : ℂ) - ((P 6 / 2 : ℝ) : ℂ) * I) * ((x t 0 : ℂ) + (y t 0 : ℂ) * I) ^ 2 +
          ((P 1 : ℂ) - ((P 9 / 2 : ℝ) : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I) ^ 2 +
          ((P 4 : ℂ) - (P 7 : ℂ) * I) *
            ((x t 0 : ℂ) + (y t 0 : ℂ) * I) * ((x t 1 : ℂ) + (y t 1 : ℂ) * I)) t) ↔
      (HasDerivAt (fun s : ℝ ↦ x s 0)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (homQuad4Poly p)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s 0)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (homQuad4Poly q)) t) ∧
      (HasDerivAt (fun s : ℝ ↦ x s 1)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (homQuad4Poly P)) t ∧
        HasDerivAt (fun s : ℝ ↦ y s 1)
          (MvPolynomial.eval (Sum.elim (x t) (y t)) (homQuad4Poly Q)) t) := by
  have hCR' : SatisfiesCauchyRiemann 2
      ![quad4Poly (homQuad4Pad p), quad4Poly (homQuad4Pad P)]
      ![quad4Poly (homQuad4Pad q), quad4Poly (homQuad4Pad Q)] := by
    simpa only [homQuad4Poly_eq_quad4Poly] using hCR
  have h := hasDerivAt_quad4Complex_iff (homQuad4Pad p) (homQuad4Pad q)
    (homQuad4Pad P) (homQuad4Pad Q) hCR' (x := x) (y := y) (t := t)
  simp only [← homQuad4Poly_eq_quad4Poly] at h
  simpa [homQuad4Pad] using h

end Papers.arxiv_2402_09842
