module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Murat
   Tosun, "Generalized Tribonacci Hyperbolic Spinors", arXiv:2405.13184 (v1),
   https://arxiv.org/abs/2405.13184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13184.Defs
public import PaperLib.Algebra.LinearRecurrence.KalmanBinet
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination

/-!
# Binet Formula, Exponential and Poisson Generating Functions

This module formalizes the characteristic cubic analysis, Binet formulas, exponential generating
function, and Poisson generating function for generalized Tribonacci numbers and generalized
Tribonacci hyperbolic spinors from *Generalized Tribonacci Hyperbolic Spinors*
(`arXiv:2405.13184v1`):

1. **Characteristic cubic, Vieta formulas, and Cardano identity (`main.tex:360–390`)**:
   relates `X^3 - r X^2 - s X - t = (X - σ₁)(X - σ₂)(X - σ₃)` to Vieta's elementary symmetric
   relations, root identities `σᵢ^3 = r σᵢ^2 + s σᵢ + t`, and the depressed-cubic Cardano
   factorization (including an explicit instantiation over `ℂ`).
2. **Binet formula for `genTribSeq` (`\eqref{generalized Tribonaccibinet}`, `main.tex:392–406`)**:
   defines `genTribPhi` (`Φ₁, Φ₂, Φ₃`), connects the cubic denominators to
   `LinearRecurrence.eval_derivative_charPoly_eq_prod_sub`, and proves `genTribSeq_binet` over any
   field `K` with distinct characteristic roots.
3. **Binet formula for `genTribSpinor` (`\eqref{generalized Tribonaccispinorbinet}`,
   `main.tex:1049–1104`)**: defines `binetZeta`, proves the repaired Binet formula
   `genTribSpinor_binet` using `hypJ` in `ζ₂`, and gives a counterexample over `ℂ` (with
   `r, s, t : ℝ`, `a, b, c : ℤ`, and Cardano `Υ > 0` roots) refuting the misprinted
   `(-1 + σ₂ i) σ₂` in `main.tex:1064`.
4. **Exponential generating function (`\eqref{egf}`, `main.tex:1107–1125`)**: proves the formal
   `(SplitComplex K)⟦X⟧` identity, the analytic `HasSum`/`tsum` identities over `ℂ` for all `y`,
   and a counterexample refuting the repeated `e^{σ₁ y}` in `main.tex:1111`.
5. **Poisson generating function (`main.tex:1128–1138`)**: proves the formal power-series identity,
   the analytic `HasSum`/`tsum` identities over `ℂ` for all `y`, and a counterexample refuting the
   repeated `e^{σ₁ y}` in `main.tex:1132`.

All results are proved under standard Lean axioms without introducing topological instances on
`SplitComplex`.

## Main declarations

* `Papers.arxiv_2405_13184.vieta_of_charPoly_genTribRec`,
  `Papers.arxiv_2405_13184.cardano_cubic_factorization`,
  `Papers.arxiv_2405_13184.exists_cardano_roots_complex`: Vieta relations and Cardano cubic
  factorization.
* `Papers.arxiv_2405_13184.genTribPhi`, `Papers.arxiv_2405_13184.genTribSeq_binet`,
  `Papers.arxiv_2405_13184.eval_derivative_charPoly_genTribRec`: Binet formula for `genTribSeq`
  and its connection to `LinearRecurrence.KalmanBinet`.
* `Papers.arxiv_2405_13184.binetZeta`, `Papers.arxiv_2405_13184.genTribSpinor_binet`,
  `Papers.arxiv_2405_13184.not_genTribSpinor_binet_literal_zeta2_I`: repaired Binet formula for
  `genTribSpinor` and refutation of the literal `ζ₂` display.
* `Papers.arxiv_2405_13184.genTribSpinorEGF`,
  `Papers.arxiv_2405_13184.genTribSpinorEGF_eq`,
  `Papers.arxiv_2405_13184.hasSum_genTribSpinor_re_egf`,
  `Papers.arxiv_2405_13184.hasSum_genTribSpinor_im_egf`,
  `Papers.arxiv_2405_13184.not_genTribSpinor_egf_literal_sigma1`: formal and analytic EGFs
  and refutation of the repeated `e^{σ₁ y}`.
* `Papers.arxiv_2405_13184.genTribSpinorPGF_eq`,
  `Papers.arxiv_2405_13184.hasSum_genTribSpinor_re_pgf`,
  `Papers.arxiv_2405_13184.hasSum_genTribSpinor_im_pgf`,
  `Papers.arxiv_2405_13184.not_genTribSpinor_pgf_literal_sigma1`: formal and analytic PGFs
  and refutation of the repeated `e^{σ₁ y}`.

## Source correspondence

* Section 2.4 (`main.tex:360–406`): characteristic equation (2.10), Cardano roots, Vieta
  identities, (2.11), (2.12).
* Section 3 (`main.tex:1049–1138`): Theorems 3.9–3.11 (eqs. (3.6), (3.7), and Poisson
  generating function).

## Formalization notes

* `main.tex:1064`: `ζ₂` displays `(-1 + σ₂ i) σ₂` instead of `(-1 + σ₂ j) σ₂` (refuted by
  `not_genTribSpinor_binet_literal_zeta2_I` under standing `r, s, t ∈ ℝ`, `a, b, c ∈ ℤ`, and
  Cardano `Υ > 0`; repaired in `genTribSpinor_binet`).
* `main.tex:1083`: intermediate proof display omits a minus sign and writes `σ₁^{n+1}` in the
  second denominator-paired term.
* `main.tex:1111, 1122`: eq. (3.7) prints `e^{σ₁ y}` in all three terms instead of `e^{σ₁ y}`,
  `e^{σ₂ y}`, `e^{σ₃ y}` (refuted by `not_genTribSpinor_egf_literal_sigma1`; repaired in
  `hasSum_genTribSpinor_re_egf` and `hasSum_genTribSpinor_im_egf`).
* `main.tex:1132`: Poisson generating function prints `e^{σ₁ y}` in all three terms (refuted by
  `not_genTribSpinor_pgf_literal_sigma1`; repaired in `hasSum_genTribSpinor_re_pgf` and
  `hasSum_genTribSpinor_im_pgf`).
-/

public section

namespace Papers.arxiv_2405_13184

open Polynomial
open scoped PowerSeries QuadraticAlgebra

section CharacteristicCubic

section Vieta

variable {R : Type*} [CommRing R]

/-- Expansion of the monic cubic polynomial `(X - C σ₁) * (X - C σ₂) * (X - C σ₃)`. -/
theorem prod_X_sub_C_three (σ₁ σ₂ σ₃ : R) :
    (X - C σ₁) * (X - C σ₂) * (X - C σ₃) =
      X ^ 3 - C (σ₁ + σ₂ + σ₃) * X ^ 2 +
        C (σ₁ * σ₂ + σ₁ * σ₃ + σ₂ * σ₃) * X - C (σ₁ * σ₂ * σ₃) := by
  simp only [map_add, map_mul]
  ring

/-- Vieta's formulas from a cubic factorization
`X ^ 3 - C r * X ^ 2 - C s * X - C t = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)`. -/
theorem vieta_of_cubic_eq_prod {r s t σ₁ σ₂ σ₃ : R}
    (h : X ^ 3 - C r * X ^ 2 - C s * X - C t = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    σ₁ + σ₂ + σ₃ = r ∧ σ₁ * σ₂ + σ₁ * σ₃ + σ₂ * σ₃ = -s ∧ σ₁ * σ₂ * σ₃ = t := by
  rw [prod_X_sub_C_three] at h
  have hc2 := congrArg (fun p ↦ p.coeff 2) h
  have hc1 := congrArg (fun p ↦ p.coeff 1) h
  have hc0 := congrArg (fun p ↦ p.coeff 0) h
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  refine ⟨by linear_combination hc2, by linear_combination -hc1, hc0.symm⟩

/-- Vieta's formulas for a factored characteristic polynomial of `genTribRec r s t`. -/
theorem vieta_of_charPoly_genTribRec {r s t σ₁ σ₂ σ₃ : R}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    σ₁ + σ₂ + σ₃ = r ∧ σ₁ * σ₂ + σ₁ * σ₃ + σ₂ * σ₃ = -s ∧ σ₁ * σ₂ * σ₃ = t := by
  rw [charPoly_genTribRec] at hchar
  exact vieta_of_cubic_eq_prod hchar

/-- Each root `σᵢ` of `X ^ 3 - C r * X ^ 2 - C s * X - C t = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)`
satisfies `σᵢ ^ 3 = r * σᵢ ^ 2 + s * σᵢ + t`. -/
theorem pow_three_eq_of_cubic_eq_prod {r s t σ₁ σ₂ σ₃ : R}
    (h : X ^ 3 - C r * X ^ 2 - C s * X - C t = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    σ₁ ^ 3 = r * σ₁ ^ 2 + s * σ₁ + t ∧
      σ₂ ^ 3 = r * σ₂ ^ 2 + s * σ₂ + t ∧
      σ₃ ^ 3 = r * σ₃ ^ 2 + s * σ₃ + t := by
  have hev : ∀ x : R,
      x ^ 3 - r * x ^ 2 - s * x - t = (x - σ₁) * (x - σ₂) * (x - σ₃) := fun x ↦ by
    have hx := congrArg (eval x) h
    simpa only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] using hx
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hev σ₁
    simp only [sub_self, zero_mul] at h1
    linear_combination h1
  · have h2 := hev σ₂
    simp only [sub_self, zero_mul, mul_zero] at h2
    linear_combination h2
  · have h3 := hev σ₃
    simp only [sub_self, mul_zero] at h3
    linear_combination h3

/-- Each root `σᵢ` of `(genTribRec r s t).charPoly` satisfies
`σᵢ ^ 3 = r * σᵢ ^ 2 + s * σᵢ + t`. -/
theorem pow_three_eq_of_charPoly_genTribRec {r s t σ₁ σ₂ σ₃ : R}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    σ₁ ^ 3 = r * σ₁ ^ 2 + s * σ₁ + t ∧
      σ₂ ^ 3 = r * σ₂ ^ 2 + s * σ₂ + t ∧
      σ₃ ^ 3 = r * σ₃ ^ 2 + s * σ₃ + t := by
  rw [charPoly_genTribRec] at hchar
  exact pow_three_eq_of_cubic_eq_prod hchar

/-- Characteristic root predicates `IsRoot` from a cubic factorization of `genTribRec`. -/
theorem isRoots_of_charPoly_genTribRec {r s t σ₁ σ₂ σ₃ : R}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    (genTribRec r s t).charPoly.IsRoot σ₁ ∧
      (genTribRec r s t).charPoly.IsRoot σ₂ ∧
      (genTribRec r s t).charPoly.IsRoot σ₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IsRoot.def, hchar]

end Vieta

section Cardano

variable {K : Type*} [Field K] [CharZero K]

/-- Discriminant-compatibility identity for Cardano's depressed cubic (`main.tex:377–380`):
if `w ^ 2 = r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4`,
`ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + w`, and `γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - w`,
then `(ξ * γ) ^ 3 = (r ^ 2 / 9 + s / 3) ^ 3`. -/
theorem cardano_prod_cube_eq {r s t ξ γ w : K}
    (hw : w ^ 2 =
      r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4)
    (hξ : ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + w)
    (hγ : γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - w) :
    (ξ * γ) ^ 3 = (r ^ 2 / 9 + s / 3) ^ 3 := by
  rw [mul_pow, hξ, hγ]
  have hdiff : (r ^ 3 / 27 + r * s / 6 + t / 2 + w) * (r ^ 3 / 27 + r * s / 6 + t / 2 - w) =
      (r ^ 3 / 27 + r * s / 6 + t / 2) ^ 2 - w ^ 2 := by ring
  rw [hdiff, hw]
  field_simp
  ring

/-- **Cardano depressed-cubic factorization (`main.tex:366–383`)**:
over a characteristic-zero field `K`, given `ξ, γ, w, ε : K` satisfying
`ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + w`,
`γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - w`,
`ξ * γ = r ^ 2 / 9 + s / 3`, and `ε ^ 2 + ε + 1 = 0`,
the Cardano expressions `σ₁ = r / 3 + ξ + γ`, `σ₂ = r / 3 + ε * ξ + ε ^ 2 * γ`, and
`σ₃ = r / 3 + ε ^ 2 * ξ + ε * γ` factor `X ^ 3 - C r * X ^ 2 - C s * X - C t`. -/
theorem cardano_cubic_factorization {r s t ξ γ w ε : K}
    (hξ : ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + w)
    (hγ : γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - w)
    (hξγ : ξ * γ = r ^ 2 / 9 + s / 3)
    (hε : ε ^ 2 + ε + 1 = 0) :
    let σ₁ : K := r / 3 + ξ + γ
    let σ₂ : K := r / 3 + ε * ξ + ε ^ 2 * γ
    let σ₃ : K := r / 3 + ε ^ 2 * ξ + ε * γ
    (X - C σ₁) * (X - C σ₂) * (X - C σ₃) = X ^ 3 - C r * X ^ 2 - C s * X - C t := by
  dsimp only
  rw [prod_X_sub_C_three]
  have hε2 : ε ^ 2 = -ε - 1 := by linear_combination hε
  have hsum : (r / 3 + ξ + γ) + (r / 3 + ε * ξ + ε ^ 2 * γ) +
      (r / 3 + ε ^ 2 * ξ + ε * γ) = r := by
    rw [hε2]
    ring
  have hsym : (r / 3 + ξ + γ) * (r / 3 + ε * ξ + ε ^ 2 * γ) +
      (r / 3 + ξ + γ) * (r / 3 + ε ^ 2 * ξ + ε * γ) +
      (r / 3 + ε * ξ + ε ^ 2 * γ) * (r / 3 + ε ^ 2 * ξ + ε * γ) = -s := by
    have hexp : (r / 3 + ξ + γ) * (r / 3 + ε * ξ + ε ^ 2 * γ) +
        (r / 3 + ξ + γ) * (r / 3 + ε ^ 2 * ξ + ε * γ) +
        (r / 3 + ε * ξ + ε ^ 2 * γ) * (r / 3 + ε ^ 2 * ξ + ε * γ) =
        r ^ 2 / 3 - 3 * (ξ * γ) := by
      rw [hε2]
      ring_nf
      simp only [hε2]
      ring
    rw [hexp, hξγ]
    ring
  have hprod : (r / 3 + ξ + γ) * (r / 3 + ε * ξ + ε ^ 2 * γ) *
      (r / 3 + ε ^ 2 * ξ + ε * γ) = t := by
    have hexp : (r / 3 + ξ + γ) * (r / 3 + ε * ξ + ε ^ 2 * γ) *
        (r / 3 + ε ^ 2 * ξ + ε * γ) =
        r ^ 3 / 27 - r * (ξ * γ) + (ξ ^ 3 + γ ^ 3) := by
      rw [hε2]
      ring_nf
      simp only [hε2]
      ring
    rw [hexp, hξγ, hξ, hγ]
    ring
  rw [hsum, hsym, hprod, map_neg]
  ring

/-- Existence of Cardano roots over `ℂ` using `ε = (-1 + I * √3) / 2` (`main.tex:377–383`). -/
theorem exists_cardano_roots_complex (r s t : ℂ) :
    ∃ ξ γ w : ℂ,
      let ε : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
      let σ₁ : ℂ := r / 3 + ξ + γ
      let σ₂ : ℂ := r / 3 + ε * ξ + ε ^ 2 * γ
      let σ₃ : ℂ := r / 3 + ε ^ 2 * ξ + ε * γ
      w ^ 2 = r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4 ∧
        ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + w ∧
        γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - w ∧
        ξ * γ = r ^ 2 / 9 + s / 3 ∧
        ε ^ 2 + ε + 1 = 0 ∧
        (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃) := by
  let q : ℂ := r ^ 3 / 27 + r * s / 6 + t / 2
  let p : ℂ := r ^ 2 / 9 + s / 3
  let u : ℂ := r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4
  have hu_id : q ^ 2 - u = p ^ 3 := by
    dsimp only [q, p, u]
    field_simp
    ring
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (q + w) (by norm_num : 0 < 3)
  have hε' : ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 2 +
      (-1 + Complex.I * Real.sqrt 3) / 2 + 1 = 0 := by
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 2 +
          (-1 + Complex.I * Real.sqrt 3) / 2 + 1
        = (1 - 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 -
            2 + 2 * Complex.I * Real.sqrt 3 + 4) / 4 := by ring
      _ = 0 := by rw [Complex.I_sq, hsq]; ring
  by_cases hξ0 : ξ = 0
  · obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (q - w) (by norm_num : 0 < 3)
    have hp0 : p = 0 := by
      have hqw0 : q + w = 0 := by rw [← hξ, hξ0]; norm_num
      have hp3 : p ^ 3 = 0 := by
        rw [← hu_id, ← hw]
        linear_combination (q - w) * hqw0
      exact eq_zero_of_pow_eq_zero hp3
    have hξγ : ξ * γ = p := by
      rw [hξ0, zero_mul]
      exact hp0.symm
    refine ⟨ξ, γ, w, hw, hξ, hγ, hξγ, hε', ?_⟩
    rw [charPoly_genTribRec]
    exact (cardano_cubic_factorization hξ hγ hξγ hε').symm
  · let γ : ℂ := p / ξ
    have hξγ : ξ * γ = p := mul_div_cancel₀ p hξ0
    have hγ : γ ^ 3 = q - w := by
      have hqw : q + w ≠ 0 := by rw [← hξ]; exact pow_ne_zero 3 hξ0
      rw [show γ = p / ξ from rfl, div_pow, hξ, div_eq_iff hqw, ← hu_id, ← hw]
      ring
    refine ⟨ξ, γ, w, hw, hξ, hγ, hξγ, hε', ?_⟩
    rw [charPoly_genTribRec]
    exact (cardano_cubic_factorization hξ hγ hξγ hε').symm

end Cardano

end CharacteristicCubic

section GenTribSeqBinet

section Phi

variable {R : Type*} [CommRing R]

/-- The Binet numerator coefficient `Φ(u, v; a, b, c) = c - (u + v) * b + u * v * a`
(`\eqref{etalar}`, `main.tex:398–406`). -/
def genTribPhi (u v a b c : R) : R :=
  c - (u + v) * b + u * v * a

/-- Definitional expansion of `genTribPhi`. -/
theorem genTribPhi_def (u v a b c : R) :
    genTribPhi u v a b c = c - (u + v) * b + u * v * a := by rfl

/-- Compatibility of `genTribPhi` with ring homomorphisms. -/
theorem map_genTribPhi {S : Type*} [CommRing S] (f : R →+* S) (u v a b c : R) :
    f (genTribPhi u v a b c) = genTribPhi (f u) (f v) (f a) (f b) (f c) := by
  simp [genTribPhi_def]

/-- Expression of `genTribPhi σ₂ σ₃ a b c` in terms of the generating-function numerator
coefficients `a, b - r * a, c - r * b - s * a` via Vieta's formulas. -/
theorem genTribPhi_eq_gf_eval {r s t σ₁ σ₂ σ₃ a b c : R}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    genTribPhi σ₂ σ₃ a b c = a * σ₁ ^ 2 + (b - r * a) * σ₁ + (c - r * b - s * a) := by
  rcases vieta_of_charPoly_genTribRec hchar with ⟨hsum, hsym, _⟩
  rw [genTribPhi_def, ← hsum]
  have hs : s = -(σ₁ * σ₂ + σ₁ * σ₃ + σ₂ * σ₃) := by linear_combination hsym
  rw [hs]
  ring

end Phi

section SeqBinet

variable {K : Type*} [Field K]

/-- Characteristic polynomial factorization in indexed `Fin 3` product form. -/
theorem charPoly_genTribRec_eq_prod_fin {r s t σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    (genTribRec r s t).charPoly =
      ∏ i : Fin (genTribRec r s t).order, (X - C (![σ₁, σ₂, σ₃] i)) := by
  let e : Fin (genTribRec r s t).order ≃ Fin 3 := finCongr (genTribRec_order r s t)
  rw [hchar, Fintype.prod_equiv e (fun i ↦ X - C (![σ₁, σ₂, σ₃] i))
    (fun j ↦ X - C (![σ₁, σ₂, σ₃] j)) (fun _ ↦ rfl), Fin.prod_univ_three]
  rfl

/-- Derivative evaluation at each root `σ₁, σ₂, σ₃` via
`LinearRecurrence.eval_derivative_charPoly_eq_prod_sub`. -/
theorem eval_derivative_charPoly_genTribRec {r s t σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    (genTribRec r s t).charPoly.derivative.eval σ₁ = (σ₁ - σ₂) * (σ₁ - σ₃) ∧
      (genTribRec r s t).charPoly.derivative.eval σ₂ = (σ₂ - σ₁) * (σ₂ - σ₃) ∧
      (genTribRec r s t).charPoly.derivative.eval σ₃ = (σ₃ - σ₁) * (σ₃ - σ₂) := by
  rw [hchar]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  refine ⟨by ring, by ring, by ring⟩

/-- **Binet formula for `genTribSeq` (`\eqref{generalized Tribonaccibinet}`, `main.tex:393–406`)**:
over any field `K`, if `(genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)`
with pairwise distinct roots `σ₁, σ₂, σ₃`, then for every `n : ℕ`,
`V_n = Φ₁ σ₁^n / ((σ₁ - σ₂)(σ₁ - σ₃)) + Φ₂ σ₂^n / ((σ₂ - σ₁)(σ₂ - σ₃)) +`
`Φ₃ σ₃^n / ((σ₃ - σ₁)(σ₃ - σ₂))`. -/
theorem genTribSeq_binet (r s t a b c : K) {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (n : ℕ) :
    genTribSeq r s t a b c n =
      genTribPhi σ₂ σ₃ a b c * σ₁ ^ n / ((σ₁ - σ₂) * (σ₁ - σ₃)) +
        genTribPhi σ₁ σ₃ a b c * σ₂ ^ n / ((σ₂ - σ₁) * (σ₂ - σ₃)) +
        genTribPhi σ₁ σ₂ a b c * σ₃ ^ n / ((σ₃ - σ₁) * (σ₃ - σ₂)) := by
  let E := genTribRec r s t
  let c₁ : K := genTribPhi σ₂ σ₃ a b c / ((σ₁ - σ₂) * (σ₁ - σ₃))
  let c₂ : K := genTribPhi σ₁ σ₃ a b c / ((σ₂ - σ₁) * (σ₂ - σ₃))
  let c₃ : K := genTribPhi σ₁ σ₂ a b c / ((σ₃ - σ₁) * (σ₃ - σ₂))
  let v : ℕ → K := fun m ↦ c₁ * σ₁ ^ m + c₂ * σ₂ ^ m + c₃ * σ₃ ^ m
  rcases isRoots_of_charPoly_genTribRec hchar with ⟨hr1, hr2, hr3⟩
  have hgeom1 : E.IsSolution (fun m ↦ σ₁ ^ m) := (E.geom_sol_iff_root_charPoly σ₁).mpr hr1
  have hgeom2 : E.IsSolution (fun m ↦ σ₂ ^ m) := (E.geom_sol_iff_root_charPoly σ₂).mpr hr2
  have hgeom3 : E.IsSolution (fun m ↦ σ₃ ^ m) := (E.geom_sol_iff_root_charPoly σ₃).mpr hr3
  have hv_sol : E.IsSolution v := by
    rw [E.is_sol_iff_mem_solSpace]
    have hsm1 : (fun m ↦ c₁ * σ₁ ^ m) ∈ E.solSpace :=
      E.solSpace.smul_mem c₁ ((E.is_sol_iff_mem_solSpace _).mp hgeom1)
    have hsm2 : (fun m ↦ c₂ * σ₂ ^ m) ∈ E.solSpace :=
      E.solSpace.smul_mem c₂ ((E.is_sol_iff_mem_solSpace _).mp hgeom2)
    have hsm3 : (fun m ↦ c₃ * σ₃ ^ m) ∈ E.solSpace :=
      E.solSpace.smul_mem c₃ ((E.is_sol_iff_mem_solSpace _).mp hgeom3)
    exact E.solSpace.add_mem (E.solSpace.add_mem hsm1 hsm2) hsm3
  have d12 : σ₁ - σ₂ ≠ 0 := sub_ne_zero.mpr h12
  have d13 : σ₁ - σ₃ ≠ 0 := sub_ne_zero.mpr h13
  have d21 : σ₂ - σ₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have d23 : σ₂ - σ₃ ≠ 0 := sub_ne_zero.mpr h23
  have d31 : σ₃ - σ₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have d32 : σ₃ - σ₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have heq : genTribSeq r s t a b c = v := by
    refine (E.eq_iff_eqOn_range_order (genTribSeq r s t a b c) v
      (isSolution_genTribSeq r s t a b c) hv_sol).mpr fun d hd ↦ ?_
    have hd3 : d < 3 := by simpa [E, genTribRec_order] using hd
    rcases d with _ | _ | _ | d
    · change genTribSeq r s t a b c 0 = v 0
      rw [genTribSeq_zero]
      dsimp only [v, c₁, c₂, c₃]
      simp only [genTribPhi_def, pow_zero, mul_one]
      field_simp
      ring
    · change genTribSeq r s t a b c 1 = v 1
      rw [genTribSeq_one]
      dsimp only [v, c₁, c₂, c₃]
      simp only [genTribPhi_def, pow_one]
      field_simp
      ring
    · change genTribSeq r s t a b c 2 = v 2
      rw [genTribSeq_two]
      dsimp only [v, c₁, c₂, c₃]
      simp only [genTribPhi_def]
      field_simp
      ring
    · omega
  have hvn := congrFun heq n
  dsimp only [v, c₁, c₂, c₃] at hvn
  simpa only [div_mul_eq_mul_div] using hvn

/-- Binet formula for `genTribSeq` written using `charPoly.derivative.eval` denominators
(via `LinearRecurrence.eval_derivative_charPoly_eq_prod_sub`). -/
theorem genTribSeq_binet_derivative (r s t a b c : K) {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (n : ℕ) :
    genTribSeq r s t a b c n =
      genTribPhi σ₂ σ₃ a b c * σ₁ ^ n / (genTribRec r s t).charPoly.derivative.eval σ₁ +
        genTribPhi σ₁ σ₃ a b c * σ₂ ^ n / (genTribRec r s t).charPoly.derivative.eval σ₂ +
        genTribPhi σ₁ σ₂ a b c * σ₃ ^ n / (genTribRec r s t).charPoly.derivative.eval σ₃ := by
  rcases eval_derivative_charPoly_genTribRec hchar with ⟨hd1, hd2, hd3⟩
  rw [hd1, hd2, hd3]
  exact genTribSeq_binet r s t a b c hchar h12 h13 h23 n

end SeqBinet

end GenTribSeqBinet

section GenTribSpinorBinet

section Zeta

variable {R : Type*} [CommRing R]

/-- The Binet basis spinor `ζ(σ) = [1 + σ^3 j, (-1 + σ j) * σ] = [⟨1, σ^3⟩, ⟨-σ, σ^2⟩]` in
`Fin 2 → SplitComplex R` (`main.tex:1058–1070`, repairing `ζ₂`'s `i` to `j = hypJ`). -/
def binetZeta (σ : R) : Fin 2 → SplitComplex R :=
  ![⟨1, σ ^ 3⟩, ⟨-σ, σ ^ 2⟩]

/-- Definitional expansion of `binetZeta`. -/
theorem binetZeta_def (σ : R) :
    binetZeta σ = ![⟨1, σ ^ 3⟩, ⟨-σ, σ ^ 2⟩] := by rfl

@[simp, grind =]
theorem binetZeta_zero (σ : R) : binetZeta σ 0 = ⟨1, σ ^ 3⟩ := by rfl

@[simp, grind =]
theorem binetZeta_one (σ : R) : binetZeta σ 1 = ⟨-σ, σ ^ 2⟩ := by rfl

/-- Explicit split-complex unit presentation of `binetZeta σ` using `hypJ`. -/
theorem binetZeta_eq (σ : R) :
    binetZeta σ =
      ![1 + algebraMap R (SplitComplex R) (σ ^ 3) * hypJ,
        (-1 + algebraMap R (SplitComplex R) σ * hypJ) * algebraMap R (SplitComplex R) σ] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> ext <;>
    simp [hypJ_def, -map_pow]; ring

end Zeta

section SpinorBinet

variable {K : Type*} [Field K]

/-- **Theorem (`\eqref{generalized Tribonaccispinorbinet}`, `main.tex:1049–1104`, repaired)**:
Binet formula for `genTribSpinor` over any field `K` with distinct characteristic roots
`σ₁, σ₂, σ₃`, using `binetZeta σ₂` with `hypJ` instead of `Complex.I`. -/
theorem genTribSpinor_binet (r s t a b c : K) {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (n : ℕ) :
    genTribSpinor r s t a b c n =
      (genTribPhi σ₂ σ₃ a b c * σ₁ ^ n / ((σ₁ - σ₂) * (σ₁ - σ₃))) • binetZeta σ₁ +
        (genTribPhi σ₁ σ₃ a b c * σ₂ ^ n / ((σ₂ - σ₁) * (σ₂ - σ₃))) • binetZeta σ₂ +
        (genTribPhi σ₁ σ₂ a b c * σ₃ ^ n / ((σ₃ - σ₁) * (σ₃ - σ₂))) • binetZeta σ₃ := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · ext
    · simpa [genTribSpinor_zero_comp] using
        genTribSeq_binet r s t a b c hchar h12 h13 h23 n
    · have h3 := genTribSeq_binet r s t a b c hchar h12 h13 h23 (n + 3)
      simp only [genTribSpinor_zero_comp, Pi.add_apply, Pi.smul_apply,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul, binetZeta_zero]
      rw [h3]
      simp only [pow_add]
      ring
  · ext
    · have h1 := genTribSeq_binet r s t a b c hchar h12 h13 h23 (n + 1)
      simp only [genTribSpinor_one_comp, Pi.add_apply, Pi.smul_apply,
        QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul, binetZeta_one]
      rw [h1]
      simp only [pow_succ]
      ring
    · have h2 := genTribSeq_binet r s t a b c hchar h12 h13 h23 (n + 2)
      simp only [genTribSpinor_one_comp, Pi.add_apply, Pi.smul_apply,
        QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul, binetZeta_one]
      rw [h2]
      simp only [pow_add]
      ring

private theorem cardano_witness_jacPad :
    ∃ (ξ γ : ℝ) (σ₁ σ₂ σ₃ : ℂ),
      let upsilon : ℝ :=
        (0 : ℝ) ^ 3 * 2 / 27 - 0 ^ 2 * 1 ^ 2 / 108 + 0 * 1 * 2 / 6 - 1 ^ 3 / 27 + 2 ^ 2 / 4
      let eps : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
      0 < upsilon ∧
      ξ ^ 3 = (0 : ℝ) ^ 3 / 27 + 0 * 1 / 6 + 2 / 2 + Real.sqrt upsilon ∧
      γ ^ 3 = (0 : ℝ) ^ 3 / 27 + 0 * 1 / 6 + 2 / 2 - Real.sqrt upsilon ∧
      ξ * γ = (0 : ℝ) ^ 2 / 9 + 1 / 3 ∧
      σ₁ = ((0 : ℝ) : ℂ) / 3 + (ξ : ℂ) + (γ : ℂ) ∧
      σ₂ = ((0 : ℝ) : ℂ) / 3 + eps * (ξ : ℂ) + eps ^ 2 * (γ : ℂ) ∧
      σ₃ = ((0 : ℝ) : ℂ) / 3 + eps ^ 2 * (ξ : ℂ) + eps * (γ : ℂ) ∧
      (genTribRec ((0 : ℝ) : ℂ) (1 : ℝ) (2 : ℝ)).charPoly =
        (X - C σ₁) * (X - C σ₂) * (X - C σ₃) ∧
      σ₁ ≠ σ₂ ∧ σ₁ ≠ σ₃ ∧ σ₂ ≠ σ₃ := by
  have hsqrt78_pos : 0 < Real.sqrt 78 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt78_lt9 : Real.sqrt 78 < 9 := by
    have h : Real.sqrt 78 < Real.sqrt (9 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using h
  have h1p : 0 < 1 + Real.sqrt 78 / 9 := by linarith
  have h1m : 0 < 1 - Real.sqrt 78 / 9 := by linarith
  let upsilon : ℝ :=
    (0 : ℝ) ^ 3 * 2 / 27 - 0 ^ 2 * 1 ^ 2 / 108 + 0 * 1 * 2 / 6 - 1 ^ 3 / 27 + 2 ^ 2 / 4
  have hupsilon_eq : upsilon = (Real.sqrt 78 / 9) ^ 2 := by
    have hsq : Real.sqrt 78 ^ 2 = 78 := Real.sq_sqrt (by norm_num)
    dsimp only [upsilon]
    calc (0 : ℝ) ^ 3 * 2 / 27 - 0 ^ 2 * 1 ^ 2 / 108 + 0 * 1 * 2 / 6 - 1 ^ 3 / 27 + 2 ^ 2 / 4
        = 78 / 81 := by norm_num
      _ = Real.sqrt 78 ^ 2 / 81 := by rw [hsq]
      _ = (Real.sqrt 78 / 9) ^ 2 := by ring
  have hupsilon : 0 < upsilon := by rw [hupsilon_eq]; positivity
  have hsqrt_upsilon : Real.sqrt upsilon = Real.sqrt 78 / 9 := by
    rw [hupsilon_eq, Real.sqrt_sq (by positivity)]
  let ξ : ℝ := (1 + Real.sqrt 78 / 9) ^ ((1 : ℝ) / 3)
  let γ : ℝ := (1 - Real.sqrt 78 / 9) ^ ((1 : ℝ) / 3)
  let eps : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  let σ₁ : ℂ := ((0 : ℝ) : ℂ) / 3 + (ξ : ℂ) + (γ : ℂ)
  let σ₂ : ℂ := ((0 : ℝ) : ℂ) / 3 + eps * (ξ : ℂ) + eps ^ 2 * (γ : ℂ)
  let σ₃ : ℂ := ((0 : ℝ) : ℂ) / 3 + eps ^ 2 * (ξ : ℂ) + eps * (γ : ℂ)
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos h1p _
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos h1m _
  have hξ3 : ξ ^ 3 = 1 + Real.sqrt 78 / 9 := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1p.le]
    norm_num
  have hγ3 : γ ^ 3 = 1 - Real.sqrt 78 / 9 := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]
    norm_num
  have hξγ_real : ξ * γ = 1 / 3 := by
    dsimp only [ξ, γ]
    rw [← Real.mul_rpow h1p.le h1m.le]
    have hsq : Real.sqrt 78 ^ 2 = 78 := Real.sq_sqrt (by norm_num)
    have hprod : (1 + Real.sqrt 78 / 9) * (1 - Real.sqrt 78 / 9) = (1 / 3 : ℝ) ^ (3 : ℕ) := by
      calc (1 + Real.sqrt 78 / 9) * (1 - Real.sqrt 78 / 9)
          = 1 - Real.sqrt 78 ^ 2 / 81 := by ring
        _ = 1 - 78 / 81 := by rw [hsq]
        _ = (1 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hξC : (ξ : ℂ) ^ 3 =
      ((0 : ℝ) : ℂ) ^ 3 / 27 + ((0 : ℝ) : ℂ) * (1 : ℝ) / 6 + (2 : ℝ) / 2 +
        (Real.sqrt 78 / 9 : ℂ) := by
    have hc := congrArg ((↑) : ℝ → ℂ) hξ3
    push_cast at hc
    rw [hc]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hγC : (γ : ℂ) ^ 3 =
      ((0 : ℝ) : ℂ) ^ 3 / 27 + ((0 : ℝ) : ℂ) * (1 : ℝ) / 6 + (2 : ℝ) / 2 -
        (Real.sqrt 78 / 9 : ℂ) := by
    have hc := congrArg ((↑) : ℝ → ℂ) hγ3
    push_cast at hc
    rw [hc]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hξγC : (ξ : ℂ) * (γ : ℂ) = ((0 : ℝ) : ℂ) ^ 2 / 9 + ((1 : ℝ) : ℂ) / 3 := by
    have hc := congrArg ((↑) : ℝ → ℂ) hξγ_real
    push_cast at hc
    rw [hc]
    simp only [Complex.ofReal_zero, Complex.ofReal_one]
    ring
  have hε : eps ^ 2 + eps + 1 = 0 := by
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    dsimp only [eps]
    calc ((-1 + Complex.I * Real.sqrt 3) / 2) ^ 2 +
          (-1 + Complex.I * Real.sqrt 3) / 2 + 1
        = (1 - 2 * Complex.I * Real.sqrt 3 + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 -
            2 + 2 * Complex.I * Real.sqrt 3 + 4) / 4 := by ring
      _ = 0 := by rw [Complex.I_sq, hsq]; ring
  have hchar : (genTribRec ((0 : ℝ) : ℂ) (1 : ℝ) (2 : ℝ)).charPoly =
      (X - C σ₁) * (X - C σ₂) * (X - C σ₃) := by
    rw [charPoly_genTribRec]
    exact (cardano_cubic_factorization hξC hγC hξγC hε).symm
  have hdiff_cube : 0 < ξ ^ 3 - γ ^ 3 := by linarith [hξ3, hγ3, hsqrt78_pos]
  have hdiff_factor : ξ ^ 3 - γ ^ 3 = (ξ - γ) * (ξ ^ 2 + ξ * γ + γ ^ 2) := by ring
  have hpos_quad : 0 < ξ ^ 2 + ξ * γ + γ ^ 2 := by positivity
  have hdiff : 0 < ξ - γ := by nlinarith
  have heps_re : eps.re = -1 / 2 := by
    dsimp only [eps]; simp [Complex.div_ofNat_re]
  have heps_im : eps.im = Real.sqrt 3 / 2 := by
    dsimp only [eps]; simp [Complex.div_ofNat_im]
  have heps2_im : (eps ^ 2).im = -Real.sqrt 3 / 2 := by
    rw [sq, Complex.mul_im, heps_re, heps_im]; ring
  have him1 : σ₁.im = 0 := by
    dsimp only [σ₁]; simp
  have him2 : σ₂.im = (Real.sqrt 3 / 2) * (ξ - γ) := by
    dsimp only [σ₂]
    simp only [Complex.ofReal_zero, zero_div, zero_add, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, heps_im, heps2_im]
    ring
  have him3 : σ₃.im = -(Real.sqrt 3 / 2) * (ξ - γ) := by
    dsimp only [σ₃]
    simp only [Complex.ofReal_zero, zero_div, zero_add, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, heps_im, heps2_im]
    ring
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him2_pos : 0 < σ₂.im := by rw [him2]; positivity
  have him3_neg : σ₃.im < 0 := by rw [him3]; nlinarith
  refine ⟨ξ, γ, σ₁, σ₂, σ₃, hupsilon, ?_, ?_, ?_, rfl, rfl, rfl, hchar, ?_, ?_, ?_⟩
  · rw [hξ3, hsqrt_upsilon]; ring
  · rw [hγ3, hsqrt_upsilon]; ring
  · rw [hξγ_real]; ring
  · intro h; have := congrArg Complex.im h; linarith
  · intro h; have := congrArg Complex.im h; linarith
  · intro h; have := congrArg Complex.im h; linarith

/-- Counterexample refuting the literal `ζ₂` formula in `main.tex:1064`, where `(-1 + σ₂ j) σ₂` is
misprinted as `(-1 + σ₂ i) σ₂`, under all §1/§2 standing hypotheses (`r, s, t : ℝ`,
`a, b, c : ℤ`, Cardano `Υ > 0` roots): instantiated at `(0, 1, 2, 1, 1, 1)` (`Υ = 26/27 > 0`),
at `n = 0` component `1` `.im` isolates `((σ₂ + 1) * σ₂^3) / ((σ₂ - σ₁)(σ₂ - σ₃)) = 0`,
contradicting `σ₂^3 = σ₂ + 2`. -/
theorem not_genTribSpinor_binet_literal_zeta2_I :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ) (ξ γ : ℝ) (σ₁ σ₂ σ₃ : ℂ),
      let upsilon : ℝ :=
        r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4
      let eps : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
      0 < upsilon →
      ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + Real.sqrt upsilon →
      γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - Real.sqrt upsilon →
      ξ * γ = r ^ 2 / 9 + s / 3 →
      σ₁ = (r : ℂ) / 3 + (ξ : ℂ) + (γ : ℂ) →
      σ₂ = (r : ℂ) / 3 + eps * (ξ : ℂ) + eps ^ 2 * (γ : ℂ) →
      σ₃ = (r : ℂ) / 3 + eps ^ 2 * (ξ : ℂ) + eps * (γ : ℂ) →
      (genTribRec (r : ℂ) s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃) →
      σ₁ ≠ σ₂ → σ₁ ≠ σ₃ → σ₂ ≠ σ₃ →
      ∀ n : ℕ,
        let ζ₂ : Fin 2 → SplitComplex ℂ :=
          ![1 + algebraMap ℂ (SplitComplex ℂ) (σ₂ ^ 3) * hypJ,
            algebraMap ℂ (SplitComplex ℂ) ((-1 + σ₂ * Complex.I) * σ₂)]
        genTribSpinor (r : ℂ) s t a b c n =
          (genTribPhi σ₂ σ₃ a b c * σ₁ ^ n / ((σ₁ - σ₂) * (σ₁ - σ₃))) • binetZeta σ₁ +
            (genTribPhi σ₁ σ₃ a b c * σ₂ ^ n / ((σ₂ - σ₁) * (σ₂ - σ₃))) • ζ₂ +
            (genTribPhi σ₁ σ₂ a b c * σ₃ ^ n / ((σ₃ - σ₁) * (σ₃ - σ₂))) • binetZeta σ₃) := by
  intro h
  rcases cardano_witness_jacPad with
    ⟨ξ, γ, σ₁, σ₂, σ₃, hupsilon, hξ, hγ, hξγ, hσ1, hσ2, hσ3, hchar, h12, h13, h23⟩
  have hlit := h 0 1 2 1 1 1 ξ γ σ₁ σ₂ σ₃ hupsilon hξ hγ hξγ hσ1 hσ2 hσ3 hchar h12 h13 h23 0
  have hchar' : (genTribRec (0 : ℂ) 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃) := by
    simpa using hchar
  have htrue := genTribSpinor_binet (0 : ℂ) 1 2 1 1 1 hchar' h12 h13 h23 0
  simp only [Int.cast_one, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_ofNat] at hlit
  have him := congrArg (fun ψ ↦ (ψ 1).im) (htrue.symm.trans hlit)
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
    smul_eq_mul, binetZeta_one, Matrix.cons_val_one, Matrix.cons_val_zero,
    QuadraticAlgebra.algebraMap_im, mul_zero, add_zero, pow_zero, mul_one] at him
  have hzero : genTribPhi σ₁ σ₃ (1 : ℂ) 1 1 / ((σ₂ - σ₁) * (σ₂ - σ₃)) * σ₂ ^ 2 = 0 := by
    linear_combination him
  have hphi2 : genTribPhi σ₁ σ₃ (1 : ℂ) 1 1 = (σ₂ + 1) * σ₂ := by
    have hchar2 : (genTribRec (0 : ℂ) 1 2).charPoly =
        (X - C σ₂) * (X - C σ₁) * (X - C σ₃) := by rw [hchar']; ring
    rw [genTribPhi_eq_gf_eval hchar2]
    ring
  rw [hphi2] at hzero
  have hden : (σ₂ - σ₁) * (σ₂ - σ₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23)
  have hnum : ((σ₂ + 1) * σ₂) * σ₂ ^ 2 = 0 := by
    rwa [div_mul_eq_mul_div, div_eq_zero_iff, or_iff_left hden] at hzero
  have hcub := (pow_three_eq_of_charPoly_genTribRec hchar').2.1
  simp only [zero_mul, zero_add, one_mul] at hcub
  rcases mul_eq_zero.mp hnum with hfac | hsq
  · rcases mul_eq_zero.mp hfac with hs | hs
    · have hs2 : σ₂ = -1 := eq_neg_of_add_eq_zero_left hs
      rw [hs2] at hcub; norm_num at hcub
    · rw [hs] at hcub; norm_num at hcub
  · have hs2 : σ₂ = 0 := sq_eq_zero_iff.mp hsq
    rw [hs2] at hcub; norm_num at hcub

end SpinorBinet

end GenTribSpinorBinet

section ExponentialGeneratingFunction

section FormalEGF

variable {K : Type*} [Field K] [CharZero K]

private theorem inv_natCast_factorial_splitComplex (n : ℕ) :
    ((n.factorial : SplitComplex K)⁻¹) =
      algebraMap K (SplitComplex K) (n.factorial : K)⁻¹ := by
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  ext
  · change (QuadraticAlgebra.norm (n.factorial : SplitComplex K))⁻¹ *
        (star (n.factorial : SplitComplex K)).re = (n.factorial : K)⁻¹
    simp only [QuadraticAlgebra.norm_natCast, QuadraticAlgebra.re_star,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, mul_zero, add_zero, sq,
      mul_inv_rev]
    field_simp
  · change (QuadraticAlgebra.norm (n.factorial : SplitComplex K))⁻¹ *
        (star (n.factorial : SplitComplex K)).im = 0
    simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.im_natCast, neg_zero, mul_zero]

private theorem algebraMap_rat_one_div_factorial_splitComplex (n : ℕ) :
    algebraMap ℚ (SplitComplex K) (1 / n.factorial) = (n.factorial : SplitComplex K)⁻¹ := by
  have hq : algebraMap ℚ (SplitComplex K) (1 / n.factorial) =
      algebraMap K (SplitComplex K) (algebraMap ℚ K (1 / n.factorial)) := by
    exact (IsScalarTower.algebraMap_apply ℚ K (SplitComplex K) (1 / n.factorial)).symm
  rw [hq, inv_natCast_factorial_splitComplex]
  congr 1
  simp [one_div]

/-- Formal exponential power series `PowerSeries.rescale (algebraMap K _ σ) PowerSeries.exp`
in `(SplitComplex K)⟦X⟧` written explicitly with `(n ! : SplitComplex K)⁻¹` coefficients. -/
theorem rescale_exp_splitComplex_eq_mk (σ : K) :
    PowerSeries.rescale (algebraMap K (SplitComplex K) σ) (PowerSeries.exp (SplitComplex K)) =
      PowerSeries.mk fun n ↦
        (n.factorial : SplitComplex K)⁻¹ * algebraMap K (SplitComplex K) (σ ^ n) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mk,
    algebraMap_rat_one_div_factorial_splitComplex, ← map_pow, mul_comm]

/-- Componentwise formal exponential generating function `∑_{n ≥ 0} (φ_n k / n!) X^n` in
`(SplitComplex K)⟦X⟧`. -/
noncomputable def genTribSpinorEGF {R : Type*} [CommRing R] [Inv (SplitComplex R)]
    (r s t a b c : R) (k : Fin 2) : (SplitComplex R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : SplitComplex R)⁻¹ * genTribSpinor r s t a b c n k

/-- Definitional expansion of `genTribSpinorEGF`. -/
theorem genTribSpinorEGF_def {R : Type*} [CommRing R] [Inv (SplitComplex R)]
    (r s t a b c : R) (k : Fin 2) :
    genTribSpinorEGF r s t a b c k =
      PowerSeries.mk fun n ↦
        (n.factorial : SplitComplex R)⁻¹ * genTribSpinor r s t a b c n k := by
  rfl

/-- The `n`-th coefficient of `genTribSpinorEGF r s t a b c k` is
`(n ! : SplitComplex R)⁻¹ * φ_n k`. -/
@[simp, grind =]
theorem coeff_genTribSpinorEGF {R : Type*} [CommRing R] [Inv (SplitComplex R)]
    (r s t a b c : R) (k : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (genTribSpinorEGF r s t a b c k) =
      (n.factorial : SplitComplex R)⁻¹ * genTribSpinor r s t a b c n k := by
  rw [genTribSpinorEGF_def, PowerSeries.coeff_mk]

/-- **Formal Exponential Generating Function (`\eqref{egf}`, `main.tex:1107–1125`)** in
`(SplitComplex K)⟦X⟧`. -/
theorem genTribSpinorEGF_eq (r s t a b c : K) {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (k : Fin 2) :
    genTribSpinorEGF r s t a b c k =
      PowerSeries.C
          ((genTribPhi σ₂ σ₃ a b c / ((σ₁ - σ₂) * (σ₁ - σ₃))) • binetZeta σ₁ k) *
        PowerSeries.rescale (algebraMap K (SplitComplex K) σ₁)
          (PowerSeries.exp (SplitComplex K)) +
        PowerSeries.C
            ((genTribPhi σ₁ σ₃ a b c / ((σ₂ - σ₁) * (σ₂ - σ₃))) • binetZeta σ₂ k) *
          PowerSeries.rescale (algebraMap K (SplitComplex K) σ₂)
            (PowerSeries.exp (SplitComplex K)) +
        PowerSeries.C
            ((genTribPhi σ₁ σ₂ a b c / ((σ₃ - σ₁) * (σ₃ - σ₂))) • binetZeta σ₃ k) *
          PowerSeries.rescale (algebraMap K (SplitComplex K) σ₃)
            (PowerSeries.exp (SplitComplex K)) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [coeff_genTribSpinorEGF, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, algebraMap_rat_one_div_factorial_splitComplex]
  have hbin := congrFun (genTribSpinor_binet r s t a b c hchar h12 h13 h23 n) k
  rw [hbin]
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [div_eq_mul_inv, mul_assoc, Algebra.smul_def, map_mul, map_pow]
  ring

end FormalEGF

section AnalyticEGF

private theorem hasSum_linComb_pow_egf (α₁ α₂ α₃ σ₁ σ₂ σ₃ y : ℂ) :
    HasSum
      (fun n : ℕ ↦ (α₁ * σ₁ ^ n + α₂ * σ₂ ^ n + α₃ * σ₃ ^ n) * (y ^ n / (n.factorial : ℂ)))
      (α₁ * Complex.exp (σ₁ * y) + α₂ * Complex.exp (σ₂ * y) + α₃ * Complex.exp (σ₃ * y)) := by
  have he1 : HasSum (fun n : ℕ ↦ (σ₁ * y) ^ n / (n.factorial : ℂ)) (Complex.exp (σ₁ * y)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (σ₁ * y)
  have he2 : HasSum (fun n : ℕ ↦ (σ₂ * y) ^ n / (n.factorial : ℂ)) (Complex.exp (σ₂ * y)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (σ₂ * y)
  have he3 : HasSum (fun n : ℕ ↦ (σ₃ * y) ^ n / (n.factorial : ℂ)) (Complex.exp (σ₃ * y)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (σ₃ * y)
  have hsum := ((he1.mul_left α₁).add (he2.mul_left α₂)).add (he3.mul_left α₃)
  refine hsum.congr_fun fun n ↦ ?_
  simp only [mul_pow]
  ring

/-- Analytic exponential generating function (`HasSum`) for `genTribSeq` over `ℂ` for all
`y : ℂ`. -/
theorem hasSum_genTribSeq_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) :
    HasSum (fun n : ℕ ↦ genTribSeq r s t a b c n * (y ^ n / (n.factorial : ℂ)))
      (genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃)) +
        genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃)) +
        genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) := by
  have h := hasSum_linComb_pow_egf
    (genTribPhi σ₂ σ₃ a b c / ((σ₁ - σ₂) * (σ₁ - σ₃)))
    (genTribPhi σ₁ σ₃ a b c / ((σ₂ - σ₁) * (σ₂ - σ₃)))
    (genTribPhi σ₁ σ₂ a b c / ((σ₃ - σ₁) * (σ₃ - σ₂))) σ₁ σ₂ σ₃ y
  convert h using 1
  · funext n
    rw [genTribSeq_binet r s t a b c hchar h12 h13 h23 n]
    ring
  · ring

/-- Analytic `tsum` exponential generating function for `genTribSeq` over `ℂ`. -/
theorem tsum_genTribSeq_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) :
    (∑' n : ℕ, genTribSeq r s t a b c n * (y ^ n / (n.factorial : ℂ))) =
      genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃)) +
        genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃)) +
        genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂)) :=
  (hasSum_genTribSeq_egf r s t a b c hchar h12 h13 h23 y).tsum_eq

/-- **Analytic Theorem (`\eqref{egf}`, real part, `HasSum`)**: for all `y : ℂ` and `k : Fin 2`,
the real part of `∑_{n ≥ 0} φ_n(k) y^n / n!` sums to the real part of the repaired Binet EGF
with distinct exponentials `exp (σ₁ y)`, `exp (σ₂ y)`, `exp (σ₃ y)`. -/
theorem hasSum_genTribSpinor_re_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    HasSum (fun n : ℕ ↦ (genTribSpinor r s t a b c n k).re * (y ^ n / (n.factorial : ℂ)))
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃))) •
          binetZeta σ₁ +
        (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃))) •
          binetZeta σ₂ +
        (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) •
          binetZeta σ₃) k).re := by
  revert k
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h := hasSum_linComb_pow_egf
      (genTribPhi σ₂ σ₃ a b c / ((σ₁ - σ₂) * (σ₁ - σ₃)))
      (genTribPhi σ₁ σ₃ a b c / ((σ₂ - σ₁) * (σ₂ - σ₃)))
      (genTribPhi σ₁ σ₂ a b c / ((σ₃ - σ₁) * (σ₃ - σ₂))) σ₁ σ₂ σ₃ y
    convert h using 1
    · funext n
      simp only [genTribSpinor_zero_comp]
      rw [genTribSeq_binet r s t a b c hchar h12 h13 h23 n]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul, binetZeta_zero]
      ring
  · have h := hasSum_linComb_pow_egf
      (-(genTribPhi σ₂ σ₃ a b c * σ₁ / ((σ₁ - σ₂) * (σ₁ - σ₃))))
      (-(genTribPhi σ₁ σ₃ a b c * σ₂ / ((σ₂ - σ₁) * (σ₂ - σ₃))))
      (-(genTribPhi σ₁ σ₂ a b c * σ₃ / ((σ₃ - σ₁) * (σ₃ - σ₂)))) σ₁ σ₂ σ₃ y
    convert h using 1
    · funext n
      simp only [genTribSpinor_one_comp]
      rw [genTribSeq_binet r s t a b c hchar h12 h13 h23 (n + 1)]
      simp only [pow_succ]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul, binetZeta_one]
      ring

/-- **Analytic Theorem (`\eqref{egf}`, hyperbolic-imaginary part, `HasSum`)**: for all `y : ℂ`
and `k : Fin 2`, the `j`-part of `∑_{n ≥ 0} φ_n(k) y^n / n!` sums to the `j`-part of the
repaired Binet EGF. -/
theorem hasSum_genTribSpinor_im_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    HasSum (fun n : ℕ ↦ (genTribSpinor r s t a b c n k).im * (y ^ n / (n.factorial : ℂ)))
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃))) •
          binetZeta σ₁ +
        (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃))) •
          binetZeta σ₂ +
        (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) •
          binetZeta σ₃) k).im := by
  revert k
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h := hasSum_linComb_pow_egf
      (genTribPhi σ₂ σ₃ a b c * σ₁ ^ 3 / ((σ₁ - σ₂) * (σ₁ - σ₃)))
      (genTribPhi σ₁ σ₃ a b c * σ₂ ^ 3 / ((σ₂ - σ₁) * (σ₂ - σ₃)))
      (genTribPhi σ₁ σ₂ a b c * σ₃ ^ 3 / ((σ₃ - σ₁) * (σ₃ - σ₂))) σ₁ σ₂ σ₃ y
    convert h using 1
    · funext n
      simp only [genTribSpinor_zero_comp]
      rw [genTribSeq_binet r s t a b c hchar h12 h13 h23 (n + 3)]
      simp only [pow_add]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul, binetZeta_zero]
      ring
  · have h := hasSum_linComb_pow_egf
      (genTribPhi σ₂ σ₃ a b c * σ₁ ^ 2 / ((σ₁ - σ₂) * (σ₁ - σ₃)))
      (genTribPhi σ₁ σ₃ a b c * σ₂ ^ 2 / ((σ₂ - σ₁) * (σ₂ - σ₃)))
      (genTribPhi σ₁ σ₂ a b c * σ₃ ^ 2 / ((σ₃ - σ₁) * (σ₃ - σ₂))) σ₁ σ₂ σ₃ y
    convert h using 1
    · funext n
      simp only [genTribSpinor_one_comp]
      rw [genTribSeq_binet r s t a b c hchar h12 h13 h23 (n + 2)]
      simp only [pow_add]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul, binetZeta_one]
      ring

/-- Analytic `tsum` EGF identity for the real part of `genTribSpinor`. -/
theorem tsum_genTribSpinor_re_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    (∑' n : ℕ, (genTribSpinor r s t a b c n k).re * (y ^ n / (n.factorial : ℂ))) =
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃))) •
          binetZeta σ₁ +
        (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃))) •
          binetZeta σ₂ +
        (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) •
          binetZeta σ₃) k).re :=
  (hasSum_genTribSpinor_re_egf r s t a b c hchar h12 h13 h23 y k).tsum_eq

/-- Analytic `tsum` EGF identity for the hyperbolic-imaginary part of `genTribSpinor`. -/
theorem tsum_genTribSpinor_im_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    (∑' n : ℕ, (genTribSpinor r s t a b c n k).im * (y ^ n / (n.factorial : ℂ))) =
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃))) •
          binetZeta σ₁ +
        (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃))) •
          binetZeta σ₂ +
        (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) •
          binetZeta σ₃) k).im :=
  (hasSum_genTribSpinor_im_egf r s t a b c hchar h12 h13 h23 y k).tsum_eq

/-- Combined `SplitComplex ℂ` componentwise `tsum` equality for the EGF of `genTribSpinor`. -/
theorem mk_tsum_genTribSpinor_egf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    (⟨∑' n : ℕ, (genTribSpinor r s t a b c n k).re * (y ^ n / (n.factorial : ℂ)),
        ∑' n : ℕ, (genTribSpinor r s t a b c n k).im * (y ^ n / (n.factorial : ℂ))⟩ :
        SplitComplex ℂ) =
      ((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃))) •
          binetZeta σ₁ +
        (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃))) •
          binetZeta σ₂ +
        (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) •
          binetZeta σ₃) k := by
  ext
  · exact tsum_genTribSpinor_re_egf r s t a b c hchar h12 h13 h23 y k
  · exact tsum_genTribSpinor_im_egf r s t a b c hchar h12 h13 h23 y k

/-- Counterexample refuting the repeated `e^{σ₁ y}` in `\eqref{egf}` (`main.tex:1111, 1122`) under
all §1/§2 standing hypotheses (`r, s, t : ℝ`, `a, b, c : ℤ`, Cardano `Υ > 0` roots):
instantiated at `(0, 1, 2, 1, 1, 1)` (`Υ = 26/27 > 0`), comparing derivatives in `y` at `0` on
component `k = 0` yields `1 = σ₁`, contradicting `σ₁^3 = σ₁ + 2`. -/
theorem not_genTribSpinor_egf_literal_sigma1 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ) (ξ γ : ℝ) (σ₁ σ₂ σ₃ y : ℂ),
      let upsilon : ℝ :=
        r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4
      let eps : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
      0 < upsilon →
      ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + Real.sqrt upsilon →
      γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - Real.sqrt upsilon →
      ξ * γ = r ^ 2 / 9 + s / 3 →
      σ₁ = (r : ℂ) / 3 + (ξ : ℂ) + (γ : ℂ) →
      σ₂ = (r : ℂ) / 3 + eps * (ξ : ℂ) + eps ^ 2 * (γ : ℂ) →
      σ₃ = (r : ℂ) / 3 + eps ^ 2 * (ξ : ℂ) + eps * (γ : ℂ) →
      (genTribRec (r : ℂ) s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃) →
      σ₁ ≠ σ₂ → σ₁ ≠ σ₃ → σ₂ ≠ σ₃ →
      ∀ k : Fin 2,
        (∑' n : ℕ,
            (genTribSpinor (r : ℂ) s t a b c n k).re * (y ^ n / (n.factorial : ℂ))) =
          (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₁ - σ₂) * (σ₁ - σ₃))) •
              binetZeta σ₁ +
            (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₁ * y) / ((σ₂ - σ₁) * (σ₂ - σ₃))) •
              binetZeta σ₂ +
            (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₁ * y) / ((σ₃ - σ₁) * (σ₃ - σ₂))) •
              binetZeta σ₃) k).re) := by
  intro h
  rcases cardano_witness_jacPad with
    ⟨ξ, γ, σ₁, σ₂, σ₃, hupsilon, hξ, hγ, hξγ, hσ1, hσ2, hσ3, hchar, h12, h13, h23⟩
  have hchar' : (genTribRec (0 : ℂ) 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃) := by
    simpa using hchar
  let c₁ : ℂ := genTribPhi σ₂ σ₃ (1 : ℂ) 1 1 / ((σ₁ - σ₂) * (σ₁ - σ₃))
  let c₂ : ℂ := genTribPhi σ₁ σ₃ (1 : ℂ) 1 1 / ((σ₂ - σ₁) * (σ₂ - σ₃))
  let c₃ : ℂ := genTribPhi σ₁ σ₂ (1 : ℂ) 1 1 / ((σ₃ - σ₁) * (σ₃ - σ₂))
  let f : ℂ → ℂ := fun y ↦
    c₁ * Complex.exp (σ₁ * y) + c₂ * Complex.exp (σ₂ * y) + c₃ * Complex.exp (σ₃ * y)
  let g : ℂ → ℂ := fun y ↦ (c₁ + c₂ + c₃) * Complex.exp (σ₁ * y)
  have hfg : f = g := by
    funext y
    have hlit := h 0 1 2 1 1 1 ξ γ σ₁ σ₂ σ₃ y hupsilon hξ hγ hξγ hσ1 hσ2 hσ3 hchar h12 h13 h23 0
    have htrue := tsum_genTribSpinor_re_egf (0 : ℂ) 1 2 1 1 1 hchar' h12 h13 h23 y 0
    simp only [Int.cast_one, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hlit
    have heq := htrue.symm.trans hlit
    simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
      smul_eq_mul, binetZeta_zero, mul_one] at heq
    dsimp only [f, g, c₁, c₂, c₃]
    linear_combination heq
  have hderiv_exp : ∀ σ : ℂ, HasDerivAt (fun y : ℂ ↦ Complex.exp (σ * y)) σ 0 := fun σ ↦ by
    have hd := (Complex.hasDerivAt_exp (σ * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul σ)
    simp only [mul_zero, Complex.exp_zero, mul_one, one_mul] at hd
    exact hd
  have hf : HasDerivAt f (c₁ * σ₁ + c₂ * σ₂ + c₃ * σ₃) 0 :=
    (((hderiv_exp σ₁).const_mul c₁).add ((hderiv_exp σ₂).const_mul c₂)).add
      ((hderiv_exp σ₃).const_mul c₃)
  have hg : HasDerivAt g ((c₁ + c₂ + c₃) * σ₁) 0 :=
    (hderiv_exp σ₁).const_mul (c₁ + c₂ + c₃)
  have hderiv_eq : c₁ * σ₁ + c₂ * σ₂ + c₃ * σ₃ = (c₁ + c₂ + c₃) * σ₁ :=
    hf.unique (hfg ▸ hg)
  have hV0 : c₁ + c₂ + c₃ = 1 := by
    have hb0 := genTribSeq_binet (0 : ℂ) 1 2 1 1 1 hchar' h12 h13 h23 0
    rw [genTribSeq_zero] at hb0
    dsimp only [c₁, c₂, c₃]
    simpa only [pow_zero, mul_one] using hb0.symm
  have hV1 : c₁ * σ₁ + c₂ * σ₂ + c₃ * σ₃ = 1 := by
    have hb1 := genTribSeq_binet (0 : ℂ) 1 2 1 1 1 hchar' h12 h13 h23 1
    rw [genTribSeq_one] at hb1
    dsimp only [c₁, c₂, c₃]
    simpa only [pow_one, div_mul_eq_mul_div] using hb1.symm
  have hσ1_eq : σ₁ = 1 := by linear_combination -hderiv_eq + hV1 - hV0 * σ₁
  have hcub := (pow_three_eq_of_charPoly_genTribRec hchar').1
  simp only [zero_mul, zero_add, one_mul, hσ1_eq] at hcub
  norm_num at hcub

end AnalyticEGF

end ExponentialGeneratingFunction

section PoissonGeneratingFunction

section FormalPGF

variable {K : Type*} [Field K] [CharZero K]

/-- **Formal Poisson Generating Function (`main.tex:1128–1138`)** in `(SplitComplex K)⟦X⟧`:
multiplying `genTribSpinorEGF` by `e^{-X} = PowerSeries.rescale (-1) PowerSeries.exp` yields the
linear combination of `e^{(σᵢ - 1) X}`. -/
theorem genTribSpinorPGF_eq (r s t a b c : K) {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (k : Fin 2) :
    PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K)) *
        genTribSpinorEGF r s t a b c k =
      PowerSeries.C
          ((genTribPhi σ₂ σ₃ a b c / ((σ₁ - σ₂) * (σ₁ - σ₃))) • binetZeta σ₁ k) *
        PowerSeries.rescale (algebraMap K (SplitComplex K) (σ₁ - 1))
          (PowerSeries.exp (SplitComplex K)) +
        PowerSeries.C
            ((genTribPhi σ₁ σ₃ a b c / ((σ₂ - σ₁) * (σ₂ - σ₃))) • binetZeta σ₂ k) *
          PowerSeries.rescale (algebraMap K (SplitComplex K) (σ₂ - 1))
            (PowerSeries.exp (SplitComplex K)) +
        PowerSeries.C
            ((genTribPhi σ₁ σ₂ a b c / ((σ₃ - σ₁) * (σ₃ - σ₂))) • binetZeta σ₃ k) *
          PowerSeries.rescale (algebraMap K (SplitComplex K) (σ₃ - 1))
            (PowerSeries.exp (SplitComplex K)) := by
  rw [genTribSpinorEGF_eq r s t a b c hchar h12 h13 h23 k, mul_add, mul_add]
  have hstep : ∀ σ : K, ∀ z : SplitComplex K,
      PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K)) *
          (PowerSeries.C z *
            PowerSeries.rescale (algebraMap K (SplitComplex K) σ)
              (PowerSeries.exp (SplitComplex K))) =
        PowerSeries.C z *
          PowerSeries.rescale (algebraMap K (SplitComplex K) (σ - 1))
            (PowerSeries.exp (SplitComplex K)) := fun σ z ↦ by
    rw [mul_left_comm, PowerSeries.exp_mul_exp_eq_exp_add, map_sub, map_one, neg_add_eq_sub]
  rw [hstep, hstep, hstep]

/-- Inverse-unit exponential form of the formal Poisson generating function in
`(SplitComplex K)⟦X⟧`. -/
theorem genTribSpinorPGF_eq_mul_inv_exp (r s t a b c : K) {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (k : Fin 2) :
    (PowerSeries.isUnit_exp (SplitComplex K)).unit⁻¹.val * genTribSpinorEGF r s t a b c k =
      PowerSeries.C
          ((genTribPhi σ₂ σ₃ a b c / ((σ₁ - σ₂) * (σ₁ - σ₃))) • binetZeta σ₁ k) *
        PowerSeries.rescale (algebraMap K (SplitComplex K) (σ₁ - 1))
          (PowerSeries.exp (SplitComplex K)) +
        PowerSeries.C
            ((genTribPhi σ₁ σ₃ a b c / ((σ₂ - σ₁) * (σ₂ - σ₃))) • binetZeta σ₂ k) *
          PowerSeries.rescale (algebraMap K (SplitComplex K) (σ₂ - 1))
            (PowerSeries.exp (SplitComplex K)) +
        PowerSeries.C
            ((genTribPhi σ₁ σ₂ a b c / ((σ₃ - σ₁) * (σ₃ - σ₂))) • binetZeta σ₃ k) *
          PowerSeries.rescale (algebraMap K (SplitComplex K) (σ₃ - 1))
            (PowerSeries.exp (SplitComplex K)) := by
  have hinv : (PowerSeries.isUnit_exp (SplitComplex K)).unit⁻¹.val =
      PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K)) := by
    have h1 := PowerSeries.exp_mul_exp_neg_eq_one (A := SplitComplex K)
    change PowerSeries.exp (SplitComplex K) *
        PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K)) = 1 at h1
    have hu := (PowerSeries.isUnit_exp (SplitComplex K)).unit_spec
    calc (PowerSeries.isUnit_exp (SplitComplex K)).unit⁻¹.val
        = (PowerSeries.isUnit_exp (SplitComplex K)).unit⁻¹.val * 1 := (mul_one _).symm
      _ = (PowerSeries.isUnit_exp (SplitComplex K)).unit⁻¹.val *
            (PowerSeries.exp (SplitComplex K) *
              PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K))) := by
            rw [h1]
      _ = ((PowerSeries.isUnit_exp (SplitComplex K)).unit⁻¹.val *
            (PowerSeries.isUnit_exp (SplitComplex K)).unit.val) *
            PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K)) := by
            rw [hu, mul_assoc]
      _ = PowerSeries.rescale (-1 : SplitComplex K) (PowerSeries.exp (SplitComplex K)) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hinv]
  exact genTribSpinorPGF_eq r s t a b c hchar h12 h13 h23 k

end FormalPGF

section AnalyticPGF

/-- **Analytic Poisson Generating Function (real part, `HasSum`)**: for all `y : ℂ` and `k : Fin 2`,
multiplying the EGF series by `Complex.exp (-y)` yields the repaired `... / Complex.exp y` sum. -/
theorem hasSum_genTribSpinor_re_pgf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-y) * ((genTribSpinor r s t a b c n k).re * (y ^ n / (n.factorial : ℂ))))
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) /
            (Complex.exp y * ((σ₁ - σ₂) * (σ₁ - σ₃)))) • binetZeta σ₁ +
          (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) /
            (Complex.exp y * ((σ₂ - σ₁) * (σ₂ - σ₃)))) • binetZeta σ₂ +
          (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) /
            (Complex.exp y * ((σ₃ - σ₁) * (σ₃ - σ₂)))) • binetZeta σ₃) k).re := by
  have h := (hasSum_genTribSpinor_re_egf r s t a b c hchar h12 h13 h23 y k).mul_left
    (Complex.exp (-y))
  convert h using 1
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    smul_eq_mul, Complex.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Analytic Poisson Generating Function (hyperbolic-imaginary part, `HasSum`)**: for all
`y : ℂ` and `k : Fin 2`, multiplying the EGF series by `Complex.exp (-y)` yields the repaired
`... / Complex.exp y` sum. -/
theorem hasSum_genTribSpinor_im_pgf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-y) * ((genTribSpinor r s t a b c n k).im * (y ^ n / (n.factorial : ℂ))))
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) /
            (Complex.exp y * ((σ₁ - σ₂) * (σ₁ - σ₃)))) • binetZeta σ₁ +
          (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) /
            (Complex.exp y * ((σ₂ - σ₁) * (σ₂ - σ₃)))) • binetZeta σ₂ +
          (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) /
            (Complex.exp y * ((σ₃ - σ₁) * (σ₃ - σ₂)))) • binetZeta σ₃) k).im := by
  have h := (hasSum_genTribSpinor_im_egf r s t a b c hchar h12 h13 h23 y k).mul_left
    (Complex.exp (-y))
  convert h using 1
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
    smul_eq_mul, Complex.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Analytic `tsum` PGF identity (`e^{-y} * ∑' n, ... = ... / e^y`) for the real part of
`genTribSpinor`. -/
theorem tsum_genTribSpinor_re_pgf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    Complex.exp (-y) *
        (∑' n : ℕ, (genTribSpinor r s t a b c n k).re * (y ^ n / (n.factorial : ℂ))) =
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) /
            (Complex.exp y * ((σ₁ - σ₂) * (σ₁ - σ₃)))) • binetZeta σ₁ +
          (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) /
            (Complex.exp y * ((σ₂ - σ₁) * (σ₂ - σ₃)))) • binetZeta σ₂ +
          (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) /
            (Complex.exp y * ((σ₃ - σ₁) * (σ₃ - σ₂)))) • binetZeta σ₃) k).re := by
  rw [← tsum_mul_left]
  exact (hasSum_genTribSpinor_re_pgf r s t a b c hchar h12 h13 h23 y k).tsum_eq

/-- Analytic `tsum` PGF identity (`e^{-y} * ∑' n, ... = ... / e^y`) for the hyperbolic-imaginary
part of `genTribSpinor`. -/
theorem tsum_genTribSpinor_im_pgf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    Complex.exp (-y) *
        (∑' n : ℕ, (genTribSpinor r s t a b c n k).im * (y ^ n / (n.factorial : ℂ))) =
      (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) /
            (Complex.exp y * ((σ₁ - σ₂) * (σ₁ - σ₃)))) • binetZeta σ₁ +
          (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) /
            (Complex.exp y * ((σ₂ - σ₁) * (σ₂ - σ₃)))) • binetZeta σ₂ +
          (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) /
            (Complex.exp y * ((σ₃ - σ₁) * (σ₃ - σ₂)))) • binetZeta σ₃) k).im := by
  rw [← tsum_mul_left]
  exact (hasSum_genTribSpinor_im_pgf r s t a b c hchar h12 h13 h23 y k).tsum_eq

/-- Combined `SplitComplex ℂ` componentwise `tsum` equality for the PGF of `genTribSpinor`. -/
theorem mk_tsum_genTribSpinor_pgf (r s t a b c : ℂ) {σ₁ σ₂ σ₃ : ℂ}
    (hchar : (genTribRec r s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (y : ℂ) (k : Fin 2) :
    (⟨Complex.exp (-y) *
          (∑' n : ℕ, (genTribSpinor r s t a b c n k).re * (y ^ n / (n.factorial : ℂ))),
        Complex.exp (-y) *
          (∑' n : ℕ, (genTribSpinor r s t a b c n k).im * (y ^ n / (n.factorial : ℂ)))⟩ :
        SplitComplex ℂ) =
      ((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) /
            (Complex.exp y * ((σ₁ - σ₂) * (σ₁ - σ₃)))) • binetZeta σ₁ +
          (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₂ * y) /
            (Complex.exp y * ((σ₂ - σ₁) * (σ₂ - σ₃)))) • binetZeta σ₂ +
          (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₃ * y) /
            (Complex.exp y * ((σ₃ - σ₁) * (σ₃ - σ₂)))) • binetZeta σ₃) k := by
  ext
  · exact tsum_genTribSpinor_re_pgf r s t a b c hchar h12 h13 h23 y k
  · exact tsum_genTribSpinor_im_pgf r s t a b c hchar h12 h13 h23 y k

/-- Counterexample refuting the repeated `e^{σ₁ y}` in the Poisson generating function
(`main.tex:1132`) under all §1/§2 standing hypotheses (`r, s, t : ℝ`, `a, b, c : ℤ`, Cardano
`Υ > 0` roots): reduces to `not_genTribSpinor_egf_literal_sigma1` upon multiplying by `exp y`. -/
theorem not_genTribSpinor_pgf_literal_sigma1 :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ) (ξ γ : ℝ) (σ₁ σ₂ σ₃ y : ℂ),
      let upsilon : ℝ :=
        r ^ 3 * t / 27 - r ^ 2 * s ^ 2 / 108 + r * s * t / 6 - s ^ 3 / 27 + t ^ 2 / 4
      let eps : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
      0 < upsilon →
      ξ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 + Real.sqrt upsilon →
      γ ^ 3 = r ^ 3 / 27 + r * s / 6 + t / 2 - Real.sqrt upsilon →
      ξ * γ = r ^ 2 / 9 + s / 3 →
      σ₁ = (r : ℂ) / 3 + (ξ : ℂ) + (γ : ℂ) →
      σ₂ = (r : ℂ) / 3 + eps * (ξ : ℂ) + eps ^ 2 * (γ : ℂ) →
      σ₃ = (r : ℂ) / 3 + eps ^ 2 * (ξ : ℂ) + eps * (γ : ℂ) →
      (genTribRec (r : ℂ) s t).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃) →
      σ₁ ≠ σ₂ → σ₁ ≠ σ₃ → σ₂ ≠ σ₃ →
      ∀ k : Fin 2,
        Complex.exp (-y) *
            (∑' n : ℕ,
              (genTribSpinor (r : ℂ) s t a b c n k).re * (y ^ n / (n.factorial : ℂ))) =
          (((genTribPhi σ₂ σ₃ a b c * Complex.exp (σ₁ * y) /
                (Complex.exp y * ((σ₁ - σ₂) * (σ₁ - σ₃)))) • binetZeta σ₁ +
              (genTribPhi σ₁ σ₃ a b c * Complex.exp (σ₁ * y) /
                (Complex.exp y * ((σ₂ - σ₁) * (σ₂ - σ₃)))) • binetZeta σ₂ +
              (genTribPhi σ₁ σ₂ a b c * Complex.exp (σ₁ * y) /
                (Complex.exp y * ((σ₃ - σ₁) * (σ₃ - σ₂)))) • binetZeta σ₃) k).re) := by
  intro h
  apply not_genTribSpinor_egf_literal_sigma1
  intro r s t a b c ξ γ σ₁ σ₂ σ₃ y upsilon eps hupsilon hξ hγ hξγ hσ1 hσ2 hσ3 hchar h12 h13 h23 k
  have hp :=
    h r s t a b c ξ γ σ₁ σ₂ σ₃ y hupsilon hξ hγ hξγ hσ1 hσ2 hσ3 hchar h12 h13 h23 k
  have hmul := congrArg (Complex.exp y * ·) hp
  have hexp_mul : Complex.exp y * Complex.exp (-y) = 1 := by
    rw [Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero y)]
  rw [← mul_assoc, hexp_mul, one_mul] at hmul
  rw [hmul]
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  have he0 : Complex.exp y ≠ 0 := Complex.exp_ne_zero y
  field_simp

end AnalyticPGF

end PoissonGeneratingFunction

end Papers.arxiv_2405_13184
