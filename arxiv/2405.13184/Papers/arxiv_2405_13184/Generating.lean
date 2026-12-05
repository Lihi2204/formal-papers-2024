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
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Generating Function of Generalized Tribonacci Hyperbolic Spinors

This module formalizes the generating function theorem (`\eqref{generatingfunction1}`,
`main.tex:1000–1045`) for generalized Tribonacci numbers and generalized Tribonacci hyperbolic
spinors in both formal power-series and real-analytic senses:

1. **Formal power series (`CommRing R`)**: realizes the generating functions of `genTribSeq` and
   `genTribSpinor` in `R⟦X⟧` and `(SplitComplex R)⟦X⟧`, identifies `denomPoly` and `numeratorPoly`
   of `genTribRec`, and proves both the multiplication identity and the inverse-unit rational
   identity via `LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly` and
   `LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv`.
2. **Sharp repair & counterexample (`main.tex:1019–1022`)**: computes the exact quadratic
   numerator spinor `φ₂ - r • φ₁ - s • φ₀ = ![⟨c - r*b - s*a, t*c⟩, ⟨-(t*a), t*b⟩]` and
   refutes the paper's copy-pasted claim `φ₂ - r • φ₁ - s • φ₀ = φ₀`.
3. **Analytic generating function (`ℝ`)**: establishes an exponential growth bound on `genTribSeq`,
   a non-vacuous sufficient `Summable` criterion for `|x| * max 1 (|r| + |s| + |t|) < 1` (and
   `|x| < 1 / (|r| + |s| + |t| + 1)`), and the `HasSum`/`tsum` identities for `genTribSeq` and
   componentwise `.re`/`.im` of `genTribSpinor`.

All results are proved under standard Lean axioms without introducing topological instances on
`SplitComplex`.

## Main declarations

* `Papers.arxiv_2405_13184.genTribSeqGF`, `Papers.arxiv_2405_13184.genTribSpinorGF`:
  formal generating functions of `genTribSeq` and `genTribSpinor`.
* `Papers.arxiv_2405_13184.genTribSpinor_gf_coeff_one`,
  `Papers.arxiv_2405_13184.genTribSpinor_gf_coeff_two`: exact linear and quadratic numerator
  spinors (repairing `main.tex:1019–1022`).
* `Papers.arxiv_2405_13184.denom_mul_genTribSpinorGF`,
  `Papers.arxiv_2405_13184.genTribSpinorGF_eq_numerator_mul_inv`: formal power-series
  generating function identities (Theorem 3.8, eq. (3.4)).
* `Papers.arxiv_2405_13184.not_genTribSpinor_gf_second_coeff_eq_zero_term`: counterexample
  refuting `main.tex:1019–1022`.
* `Papers.arxiv_2405_13184.summable_genTribSeq_mul_pow_of_mul_lt_one`,
  `Papers.arxiv_2405_13184.hasSum_genTribSeq_mul_pow`,
  `Papers.arxiv_2405_13184.hasSum_genTribSpinor_re_mul_pow`,
  `Papers.arxiv_2405_13184.hasSum_genTribSpinor_im_mul_pow`: analytic generating function
  and convergence over `ℝ`.

## Source correspondence

* Section 3, Theorem 3.8 (Generating Function, eq. (3.4), `main.tex:1000–1045`).

## Formalization notes

* `main.tex:1019–1022`: the display for `φ₂ - r φ₁ - s φ₀` duplicates `φ₀`. The true value is
  `![⟨c - r*b - s*a, t*c⟩, ⟨-(t*a), t*b⟩]` (`genTribSpinor_gf_coeff_two`), and the literal claim
  is refuted by `not_genTribSpinor_gf_second_coeff_eq_zero_term`.
-/

public section

namespace Papers.arxiv_2405_13184

open Polynomial
open scoped PowerSeries

section FormalGeneratingFunction

variable {R : Type*} [CommRing R]

/-- Formal power series generating function `∑_{n ≥ 0} V_n X^n` in `R⟦X⟧` of `genTribSeq`. -/
noncomputable def genTribSeqGF (r s t a b c : R) : R⟦X⟧ :=
  PowerSeries.mk (genTribSeq r s t a b c)

/-- Definitional expansion of `genTribSeqGF`. -/
theorem genTribSeqGF_def (r s t a b c : R) :
    genTribSeqGF r s t a b c = PowerSeries.mk (genTribSeq r s t a b c) := by rfl

/-- The `n`-th coefficient of `genTribSeqGF` is `genTribSeq r s t a b c n`. -/
@[simp, grind =]
theorem coeff_genTribSeqGF (r s t a b c : R) (n : ℕ) :
    PowerSeries.coeff n (genTribSeqGF r s t a b c) = genTribSeq r s t a b c n := by
  rw [genTribSeqGF_def, PowerSeries.coeff_mk]

/-- Componentwise formal power series generating function `∑_{n ≥ 0} (φ_n k) X^n` in
`(SplitComplex R)⟦X⟧` of `genTribSpinor`. -/
noncomputable def genTribSpinorGF (r s t a b c : R) (k : Fin 2) : (SplitComplex R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ genTribSpinor r s t a b c n k

/-- Definitional expansion of `genTribSpinorGF`. -/
theorem genTribSpinorGF_def (r s t a b c : R) (k : Fin 2) :
    genTribSpinorGF r s t a b c k = PowerSeries.mk fun n ↦ genTribSpinor r s t a b c n k := by rfl

/-- The `n`-th coefficient of `genTribSpinorGF r s t a b c k` is `genTribSpinor r s t a b c n k`. -/
@[simp, grind =]
theorem coeff_genTribSpinorGF (r s t a b c : R) (k : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (genTribSpinorGF r s t a b c k) = genTribSpinor r s t a b c n k := by
  rw [genTribSpinorGF_def, PowerSeries.coeff_mk]

/-- Pushing `genTribRec r s t` forward along a ring homomorphism maps its parameters via `f`. -/
theorem map_genTribRec {S : Type*} [CommRing S] (f : R →+* S) (r s t : R) :
    (genTribRec r s t).map f = genTribRec (f r) (f s) (f t) := by
  rw [LinearRecurrence.map_def, genTribRec_def, genTribRec_def]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The denominator polynomial of `genTribRec r s t` is `1 - r X - s X^2 - t X^3`. -/
theorem denomPoly_genTribRec (r s t : R) :
    (genTribRec r s t).denomPoly = 1 - C r * X - C s * X ^ 2 - C t * X ^ 3 := by
  ext k
  rcases k with _ | _ | _ | _ | k
  · simp [LinearRecurrence.denomPoly_coeff_zero]
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ (by omega) (by simp)]
    simp [coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ (by omega) (by simp)]
    simp [coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ (by omega) (by simp)]
    simp [coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_gt _ (by simp)]
    simp [coeff_one]

/-- In `R⟦X⟧`, `(genTribRec r s t).denomPoly` expands as `1 - C r * X - C s * X^2 - C t * X^3`. -/
theorem coe_denomPoly_genTribRec (r s t : R) :
    ((genTribRec r s t).denomPoly : R⟦X⟧) =
      1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2 -
        PowerSeries.C t * PowerSeries.X ^ 3 := by
  rw [denomPoly_genTribRec]
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_pow]

/-- The formal power series `1 - r X - s X^2 - t X^3` is a unit in `R⟦X⟧`. -/
theorem isUnit_genTribDenomSeries (r s t : R) :
    IsUnit (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2 -
      PowerSeries.C t * PowerSeries.X ^ 3) := by
  rw [← coe_denomPoly_genTribRec]
  exact (genTribRec r s t).isUnit_coe_denomPoly

/-- For any sequence `u : ℕ → R`, `(genTribRec r s t).numeratorPoly u` equals
`u 0 + (u 1 - r * u 0) X + (u 2 - r * u 1 - s * u 0) X^2`. -/
theorem numeratorPoly_genTribRec (r s t : R) (u : ℕ → R) :
    (genTribRec r s t).numeratorPoly u =
      C (u 0) + C (u 1 - r * u 0) * X + C (u 2 - r * u 1 - s * u 0) * X ^ 2 := by
  ext m
  rcases lt_or_ge m 3 with hm | hm
  · rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp [hm]), coe_denomPoly_genTribRec,
      sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub]
    have hcoeff1 : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.X * PowerSeries.mk u) =
        if 1 ≤ k then u (k - 1) else 0 := fun k ↦ by
      simpa [pow_one] using PowerSeries.coeff_X_pow_mul' (PowerSeries.mk u) 1 k
    simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hcoeff1,
      PowerSeries.coeff_X_pow_mul']
    rcases m with _ | _ | _ | m
    · simp
    · simp [sub_mul, mul_assoc]
    · simp [sub_mul, mul_assoc]
    · omega
  · rw [LinearRecurrence.coeff_numeratorPoly_of_le _ _ (by simp [hm])]
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
    split_ifs <;> try omega
    simp

/-- Numerator polynomial of `genTribSeq r s t a b c`. -/
theorem numeratorPoly_genTribSeq (r s t a b c : R) :
    (genTribRec r s t).numeratorPoly (genTribSeq r s t a b c) =
      C a + C (b - r * a) * X + C (c - r * b - s * a) * X ^ 2 := by
  rw [numeratorPoly_genTribRec, genTribSeq_zero, genTribSeq_one, genTribSeq_two]

/-- Multiplication identity for the formal generating function of `genTribSeq`. -/
theorem denom_mul_genTribSeqGF (r s t a b c : R) :
    (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2 -
        PowerSeries.C t * PowerSeries.X ^ 3) * genTribSeqGF r s t a b c =
      PowerSeries.C a + PowerSeries.C (b - r * a) * PowerSeries.X +
        PowerSeries.C (c - r * b - s * a) * PowerSeries.X ^ 2 := by
  have hsol := ((genTribRec r s t).isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (genTribSeq r s t a b c)).mp (isSolution_genTribSeq r s t a b c)
  rw [coe_denomPoly_genTribRec, ← genTribSeqGF_def, numeratorPoly_genTribSeq] at hsol
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_pow] using hsol

/-- Inverse-unit rational generating function identity for `genTribSeq` in `R⟦X⟧`. -/
theorem genTribSeqGF_eq_numerator_mul_inv (r s t a b c : R) :
    genTribSeqGF r s t a b c =
      (PowerSeries.C a + PowerSeries.C (b - r * a) * PowerSeries.X +
        PowerSeries.C (c - r * b - s * a) * PowerSeries.X ^ 2) *
          (isUnit_genTribDenomSeries r s t).unit⁻¹.val := by
  have hmk := (genTribRec r s t).mk_eq_coe_numeratorPoly_mul_inv (isSolution_genTribSeq r s t a b c)
  rw [← genTribSeqGF_def, numeratorPoly_genTribSeq] at hmk
  have hunit : (genTribRec r s t).isUnit_coe_denomPoly.unit =
      (isUnit_genTribDenomSeries r s t).unit := by
    apply Units.ext
    simp [coe_denomPoly_genTribRec]
  rw [hunit] at hmk
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_pow] using hmk

/-- Explicit formula for the degree-0 coefficient spinor `φ₀` (`main.tex:1009–1012`). -/
theorem genTribSpinor_gf_coeff_zero (r s t a b c : R) :
    genTribSpinor r s t a b c 0 = ![⟨a, r * c + s * b + t * a⟩, ⟨-b, c⟩] :=
  genTribSpinor_zero r s t a b c

/-- Explicit formula for the degree-1 numerator spinor `φ₁ - r • φ₀` (`main.tex:1014–1017`). -/
theorem genTribSpinor_gf_coeff_one (r s t a b c : R) :
    genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0 =
      ![⟨b - a * r, s * c + t * b⟩, ⟨-c + r * b, s * b + t * a⟩] := by
  funext k
  fin_cases k <;> ext <;> simp [genTribSpinor_zero, genTribSpinor_one] <;> ring

/-- **Sharp repair of `main.tex:1019–1022`**: explicit formula for the degree-2 numerator spinor
`φ₂ - r • φ₁ - s • φ₀ = ![⟨c - r*b - s*a, t*c⟩, ⟨-(t*a), t*b⟩]`. -/
theorem genTribSpinor_gf_coeff_two (r s t a b c : R) :
    genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
        s • genTribSpinor r s t a b c 0 =
      ![⟨c - r * b - s * a, t * c⟩, ⟨-(t * a), t * b⟩] := by
  funext k
  fin_cases k <;> ext <;>
    simp [genTribSpinor_zero, genTribSpinor_one, genTribSpinor_two] <;> ring

/-- Numerator polynomial for component `k : Fin 2` of `genTribSpinor` under the pushforward
recurrence `(genTribRec r s t).map (algebraMap R (SplitComplex R))`. -/
theorem numeratorPoly_genTribSpinor (r s t a b c : R) (k : Fin 2) :
    ((genTribRec r s t).map (algebraMap R (SplitComplex R))).numeratorPoly
        (fun n ↦ genTribSpinor r s t a b c n k) =
      C (genTribSpinor r s t a b c 0 k) +
        C ((genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k) * X +
        C ((genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
          s • genTribSpinor r s t a b c 0) k) * X ^ 2 := by
  rw [map_genTribRec, numeratorPoly_genTribRec]
  simp only [Pi.sub_apply, Pi.smul_apply]
  simp only [Algebra.smul_def]

/-- **Theorem (`\eqref{generatingfunction1}`, multiplication form, `main.tex:1042`)**:
componentwise power-series generating function relation in `(SplitComplex R)⟦X⟧`. -/
theorem denom_mul_genTribSpinorGF (r s t a b c : R) (k : Fin 2) :
    (1 - PowerSeries.C (algebraMap R (SplitComplex R) r) * PowerSeries.X -
        PowerSeries.C (algebraMap R (SplitComplex R) s) * PowerSeries.X ^ 2 -
        PowerSeries.C (algebraMap R (SplitComplex R) t) * PowerSeries.X ^ 3) *
        genTribSpinorGF r s t a b c k =
      PowerSeries.C (genTribSpinor r s t a b c 0 k) +
        PowerSeries.C ((genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k) *
          PowerSeries.X +
        PowerSeries.C ((genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
          s • genTribSpinor r s t a b c 0) k) * PowerSeries.X ^ 2 := by
  let E := (genTribRec r s t).map (algebraMap R (SplitComplex R))
  have hsol := (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (fun n ↦ genTribSpinor r s t a b c n k)).mp
      (isSolution_genTribSpinor_comp r s t a b c k)
  dsimp only [E] at hsol
  rw [numeratorPoly_genTribSpinor, map_genTribRec, coe_denomPoly_genTribRec,
    ← genTribSpinorGF_def] at hsol
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_pow] using hsol

/-- **Theorem (`\eqref{generatingfunction1}`, inverse-unit form, `main.tex:1003`)**:
explicit rational generating function of `genTribSpinorGF` in `(SplitComplex R)⟦X⟧`. -/
theorem genTribSpinorGF_eq_numerator_mul_inv (r s t a b c : R) (k : Fin 2) :
    genTribSpinorGF r s t a b c k =
      (PowerSeries.C (genTribSpinor r s t a b c 0 k) +
        PowerSeries.C ((genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k) *
          PowerSeries.X +
        PowerSeries.C ((genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
          s • genTribSpinor r s t a b c 0) k) * PowerSeries.X ^ 2) *
        (isUnit_genTribDenomSeries (algebraMap R (SplitComplex R) r)
          (algebraMap R (SplitComplex R) s) (algebraMap R (SplitComplex R) t)).unit⁻¹.val := by
  have hmk :=
    ((genTribRec r s t).map (algebraMap R (SplitComplex R))).mk_eq_coe_numeratorPoly_mul_inv
      (isSolution_genTribSpinor_comp r s t a b c k)
  rw [numeratorPoly_genTribSpinor, ← genTribSpinorGF_def] at hmk
  have hunit : ((genTribRec r s t).map (algebraMap R (SplitComplex R))).isUnit_coe_denomPoly.unit =
      (isUnit_genTribDenomSeries (algebraMap R (SplitComplex R) r)
        (algebraMap R (SplitComplex R) s) (algebraMap R (SplitComplex R) t)).unit := by
    apply Units.ext
    simp [map_genTribRec, coe_denomPoly_genTribRec]
  rw [hunit] at hmk
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    Polynomial.coe_pow] using hmk

end FormalGeneratingFunction

section GeneratingCounterexample

/-- Counterexample refuting the copy-pasted equation `φ₂ - r • φ₁ - s • φ₀ = φ₀` in
`main.tex:1019–1022`: for `(r, s, t) = (1, 1, 1) : ℝ` and `(a, b, c) = (1, 1, 1) : ℤ`, component
`0` of `φ₂ - φ₁ - φ₀` is `⟨-1, 1⟩` whereas component `0` of `φ₀` is `⟨1, 3⟩`. -/
theorem not_genTribSpinor_gf_second_coeff_eq_zero_term :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ),
      genTribSpinor r s t (a : ℝ) b c 2 - r • genTribSpinor r s t (a : ℝ) b c 1 -
        s • genTribSpinor r s t (a : ℝ) b c 0 = genTribSpinor r s t (a : ℝ) b c 0) := by
  intro h
  have h1 := h 1 1 1 1 1 1
  rw [genTribSpinor_gf_coeff_two, genTribSpinor_zero] at h1
  have hre := congrArg (fun ψ ↦ (ψ 0).re) h1
  norm_num at hre

/-- Counterexample refuting the literal matrix display `![⟨a, r*c + s*b + t*a⟩, ⟨-b, c⟩]` for
`φ₂ - r • φ₁ - s • φ₀` in `main.tex:1019–1022` (over `r, s, t : ℝ`, `a, b, c : ℤ`). -/
theorem not_genTribSpinor_gf_second_coeff_eq_explicit_zero :
    ¬ (∀ (r s t : ℝ) (a b c : ℤ),
      genTribSpinor r s t (a : ℝ) b c 2 - r • genTribSpinor r s t (a : ℝ) b c 1 -
        s • genTribSpinor r s t (a : ℝ) b c 0 =
          ![⟨(a : ℝ), r * (c : ℝ) + s * (b : ℝ) + t * (a : ℝ)⟩, ⟨-(b : ℝ), (c : ℝ)⟩]) := by
  intro h
  apply not_genTribSpinor_gf_second_coeff_eq_zero_term
  intro r s t a b c
  have h1 := h r s t a b c
  rwa [← genTribSpinor_zero] at h1

end GeneratingCounterexample

section AnalyticGeneratingFunction

/-- Exponential upper bound `|V_n| ≤ max |a| (max |b| |c|) * (max 1 (|r| + |s| + |t|)) ^ n`
for every `n : ℕ`. -/
theorem abs_genTribSeq_le (r s t a b c : ℝ) (n : ℕ) :
    |genTribSeq r s t a b c n| ≤
      max |a| (max |b| |c|) * (max 1 (|r| + |s| + |t|)) ^ n := by
  let M : ℝ := max |a| (max |b| |c|)
  let R : ℝ := max 1 (|r| + |s| + |t|)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hstep : ∀ k : ℕ,
      |genTribSeq r s t a b c k| ≤ M * R ^ k ∧
        |genTribSeq r s t a b c (k + 1)| ≤ M * R ^ (k + 1) ∧
        |genTribSeq r s t a b c (k + 2)| ≤ M * R ^ (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [M]
      · rw [genTribSeq_one, pow_one]
        have hb : |b| ≤ M := (le_max_left |b| |c|).trans (le_max_right |a| _)
        exact hb.trans (le_mul_of_one_le_right hM0 hR1)
      · rw [genTribSeq_two]
        have hc : |c| ≤ M := (le_max_right |b| |c|).trans (le_max_right |a| _)
        have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
        exact hc.trans (le_mul_of_one_le_right hM0 hR2)
    | succ k ih =>
      rcases ih with ⟨hk0, hk1, hk2⟩
      refine ⟨hk1, hk2, ?_⟩
      rw [show k + 1 + 2 = k + 3 by omega, genTribSeq_add_three]
      have htri :
          |r * genTribSeq r s t a b c (k + 2) + s * genTribSeq r s t a b c (k + 1) +
            t * genTribSeq r s t a b c k| ≤
            |r| * |genTribSeq r s t a b c (k + 2)| +
              |s| * |genTribSeq r s t a b c (k + 1)| +
              |t| * |genTribSeq r s t a b c k| := by
        calc
          |r * genTribSeq r s t a b c (k + 2) + s * genTribSeq r s t a b c (k + 1) +
              t * genTribSeq r s t a b c k|
              ≤ |r * genTribSeq r s t a b c (k + 2) + s * genTribSeq r s t a b c (k + 1)| +
                |t * genTribSeq r s t a b c k| := abs_add_le _ _
          _ ≤ |r * genTribSeq r s t a b c (k + 2)| + |s * genTribSeq r s t a b c (k + 1)| +
                |t * genTribSeq r s t a b c k| := by gcongr; exact abs_add_le _ _
          _ = |r| * |genTribSeq r s t a b c (k + 2)| +
                |s| * |genTribSeq r s t a b c (k + 1)| +
                |t| * |genTribSeq r s t a b c k| := by simp [abs_mul]
      have hpow1 : R ^ (k + 1) ≤ R ^ (k + 2) := pow_le_pow_right₀ hR1 (by omega)
      have hpow0 : R ^ k ≤ R ^ (k + 2) := pow_le_pow_right₀ hR1 (by omega)
      calc
        |r * genTribSeq r s t a b c (k + 2) + s * genTribSeq r s t a b c (k + 1) +
            t * genTribSeq r s t a b c k|
            ≤ |r| * (M * R ^ (k + 2)) + |s| * (M * R ^ (k + 1)) + |t| * (M * R ^ k) :=
              htri.trans (by gcongr)
        _ ≤ |r| * (M * R ^ (k + 2)) + |s| * (M * R ^ (k + 2)) + |t| * (M * R ^ (k + 2)) := by
              gcongr
        _ = (|r| + |s| + |t|) * (M * R ^ (k + 2)) := by ring
        _ ≤ R * (M * R ^ (k + 2)) := by
              gcongr
              exact le_max_right _ _
        _ = M * R ^ (k + 1 + 2) := by
              rw [show k + 1 + 2 = k + 3 by omega, pow_succ]
              ring
  exact (hstep n).1

/-- Whenever `|x| * max 1 (|r| + |s| + |t|) < 1`, the denominator `1 - r*x - s*x^2 - t*x^3`
is strictly positive. -/
theorem genTribDenom_pos_of_mul_lt_one {r s t x : ℝ}
    (hx : |x| * max 1 (|r| + |s| + |t|) < 1) :
    0 < 1 - r * x - s * x ^ 2 - t * x ^ 3 := by
  set R : ℝ := max 1 (|r| + |s| + |t|)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hx1 : |x| < 1 := by
    have hmul : |x| * 1 ≤ |x| * R := mul_le_mul_of_nonneg_left hR1 (abs_nonneg x)
    linarith
  have hx2 : |x| ^ 2 ≤ |x| := by
    rw [sq]
    exact mul_le_of_le_one_right (abs_nonneg x) hx1.le
  have hx3 : |x| ^ 3 ≤ |x| := by
    calc |x| ^ 3 = |x| ^ 2 * |x| := by ring
      _ ≤ 1 * |x| := by
          gcongr
          exact pow_le_one₀ (abs_nonneg x) hx1.le
      _ = |x| := one_mul _
  have hsum : |r * x + s * x ^ 2 + t * x ^ 3| < 1 := by
    calc |r * x + s * x ^ 2 + t * x ^ 3|
        ≤ |r * x + s * x ^ 2| + |t * x ^ 3| := abs_add_le _ _
      _ ≤ |r * x| + |s * x ^ 2| + |t * x ^ 3| := by gcongr; exact abs_add_le _ _
      _ = |r| * |x| + |s| * |x| ^ 2 + |t| * |x| ^ 3 := by simp [abs_mul, abs_pow]
      _ ≤ |r| * |x| + |s| * |x| + |t| * |x| := by gcongr
      _ = |x| * (|r| + |s| + |t|) := by ring
      _ ≤ |x| * R := mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg x)
      _ < 1 := hx
  have hle := (abs_lt.mp hsum).2
  linarith

/-- Whenever `|x| * max 1 (|r| + |s| + |t|) < 1`, the denominator `1 - r*x - s*x^2 - t*x^3`
is nonzero. -/
theorem genTribDenom_ne_zero_of_mul_lt_one {r s t x : ℝ}
    (hx : |x| * max 1 (|r| + |s| + |t|) < 1) :
    1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0 :=
  (genTribDenom_pos_of_mul_lt_one hx).ne'

/-- Sufficient geometric-dominance convergence criterion: `∑_{n ≥ 0} V_n x^n` is summable
whenever `|x| * max 1 (|r| + |s| + |t|) < 1`. -/
theorem summable_genTribSeq_mul_pow_of_mul_lt_one {r s t a b c x : ℝ}
    (hx : |x| * max 1 (|r| + |s| + |t|) < 1) :
    Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n) := by
  let M : ℝ := max |a| (max |b| |c|)
  let R : ℝ := max 1 (|r| + |s| + |t|)
  have hR0 : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have hq0 : 0 ≤ |x| * R := mul_nonneg (abs_nonneg x) hR0
  have hgeom : Summable (fun n ↦ M * (|x| * R) ^ n) :=
    (summable_geometric_of_lt_one hq0 hx).mul_left M
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  calc |genTribSeq r s t a b c n| * |x| ^ n
      ≤ (M * R ^ n) * |x| ^ n := by gcongr; exact abs_genTribSeq_le r s t a b c n
    _ = M * (|x| ^ n * R ^ n) := by ring

/-- Concrete sufficient convergence criterion: `∑_{n ≥ 0} V_n x^n` is summable whenever
`|x| < 1 / (|r| + |s| + |t| + 1)`. -/
theorem summable_genTribSeq_mul_pow {r s t a b c x : ℝ}
    (hx : |x| < 1 / (|r| + |s| + |t| + 1)) :
    Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n) := by
  apply summable_genTribSeq_mul_pow_of_mul_lt_one
  have hpos : 0 < |r| + |s| + |t| + 1 := by positivity
  have hlt1 : |x| * (|r| + |s| + |t| + 1) < 1 := (lt_div_iff₀ hpos).mp hx
  have hle : max 1 (|r| + |s| + |t|) ≤ |r| + |s| + |t| + 1 := by
    refine max_le ?_ ?_ <;> linarith [abs_nonneg r, abs_nonneg s, abs_nonneg t]
  exact (mul_le_mul_of_nonneg_left hle (abs_nonneg x)).trans_lt hlt1

/-- Index-shifting preserves summability of `fun n ↦ u n * x ^ n` for every shift `m : ℕ`
(including `x = 0`). -/
theorem summable_shift_mul_pow {u : ℕ → ℝ} {x : ℝ}
    (hu : Summable (fun n ↦ u n * x ^ n)) (m : ℕ) :
    Summable (fun n ↦ u (n + m) * x ^ n) := by
  by_cases hx : x = 0
  · subst hx
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [pow_eq_zero_iff hn0]
  · have hshift : Summable (fun n ↦ u (n + m) * x ^ (n + m)) :=
      (summable_nat_add_iff m).mpr hu
    have hmul : Summable (fun n ↦ (x ^ m)⁻¹ * (u (n + m) * x ^ (n + m))) :=
      hshift.mul_left (x ^ m)⁻¹
    refine hmul.congr fun n ↦ ?_
    calc (x ^ m)⁻¹ * (u (n + m) * x ^ (n + m))
        = u (n + m) * x ^ n * ((x ^ m)⁻¹ * x ^ m) := by rw [pow_add]; ring
      _ = u (n + m) * x ^ n := by rw [inv_mul_cancel₀ (pow_ne_zero m hx), mul_one]

/-- Summability of the real-part spinor series from `Summable (fun n ↦ V_n * x^n)`. -/
theorem summable_genTribSpinor_re_mul_pow {r s t a b c x : ℝ}
    (hu : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n)) (k : Fin 2) :
    Summable (fun n ↦ (genTribSpinor r s t a b c n k).re * x ^ n) := by
  fin_cases k
  · simpa [genTribSpinor_zero_comp] using hu
  · simpa [genTribSpinor_one_comp, neg_mul] using (summable_shift_mul_pow hu 1).neg

/-- Summability of the imaginary-part spinor series from `Summable (fun n ↦ V_n * x^n)`. -/
theorem summable_genTribSpinor_im_mul_pow {r s t a b c x : ℝ}
    (hu : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n)) (k : Fin 2) :
    Summable (fun n ↦ (genTribSpinor r s t a b c n k).im * x ^ n) := by
  fin_cases k
  · simpa [genTribSpinor_zero_comp] using summable_shift_mul_pow hu 3
  · simpa [genTribSpinor_one_comp] using summable_shift_mul_pow hu 2

/-- General analytic generating function identity for any real solution `u` of `genTribRec r s t`
whose power series `∑_{n ≥ 0} u n * x^n` converges and where `1 - r*x - s*x^2 - t*x^3 ≠ 0`. -/
theorem hasSum_of_isSolution_genTribRec {r s t x : ℝ} {u : ℕ → ℝ}
    (hu : (genTribRec r s t).IsSolution u)
    (hsum : Summable (fun n ↦ u n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) :
    HasSum (fun n ↦ u n * x ^ n)
      ((u 0 + (u 1 - r * u 0) * x + (u 2 - r * u 1 - s * u 0) * x ^ 2) /
        (1 - r * x - s * x ^ 2 - t * x ^ 3)) := by
  set S : ℝ := ∑' n, u n * x ^ n
  have hS0 : HasSum (fun n ↦ u n * x ^ n) S := hsum.hasSum
  have hS1 : HasSum (fun n ↦ u (n + 1) * x ^ (n + 1)) (S - u 0) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n ↦ u n * x ^ n)).mpr hS0
    simpa [Finset.sum_range_one] using h
  have hS2 : HasSum (fun n ↦ u (n + 2) * x ^ (n + 2)) (S - u 0 - u 1 * x) := by
    have h := (hasSum_nat_add_iff' 2 (f := fun n ↦ u n * x ^ n)).mpr hS0
    simpa [Finset.sum_range_succ, Finset.sum_range_one, sub_sub] using h
  have hS3 : HasSum (fun n ↦ u (n + 3) * x ^ (n + 3)) (S - u 0 - u 1 * x - u 2 * x ^ 2) := by
    have h := (hasSum_nat_add_iff' 3 (f := fun n ↦ u n * x ^ n)).mpr hS0
    simpa [Finset.sum_range_succ, Finset.sum_range_one, sub_sub] using h
  have hrec : ∀ n : ℕ, u (n + 3) = r * u (n + 2) + s * u (n + 1) + t * u n :=
    (isSolution_genTribRec_iff r s t u).mp hu
  have hcomb : HasSum (fun n ↦ u (n + 3) * x ^ (n + 3) -
      (r * x) * (u (n + 2) * x ^ (n + 2)) -
      (s * x ^ 2) * (u (n + 1) * x ^ (n + 1)) -
      (t * x ^ 3) * (u n * x ^ n))
      ((S - u 0 - u 1 * x - u 2 * x ^ 2) - (r * x) * (S - u 0 - u 1 * x) -
        (s * x ^ 2) * (S - u 0) - (t * x ^ 3) * S) :=
    ((hS3.sub (hS2.mul_left (r * x))).sub (hS1.mul_left (s * x ^ 2))).sub (hS0.mul_left (t * x ^ 3))
  have hfun0 : (fun n : ℕ ↦ u (n + 3) * x ^ (n + 3) -
      (r * x) * (u (n + 2) * x ^ (n + 2)) -
      (s * x ^ 2) * (u (n + 1) * x ^ (n + 1)) -
      (t * x ^ 3) * (u n * x ^ n)) = 0 := by
    funext n
    have hn := hrec n
    calc u (n + 3) * x ^ (n + 3) - (r * x) * (u (n + 2) * x ^ (n + 2)) -
          (s * x ^ 2) * (u (n + 1) * x ^ (n + 1)) - (t * x ^ 3) * (u n * x ^ n)
        = (u (n + 3) - (r * u (n + 2) + s * u (n + 1) + t * u n)) * x ^ (n + 3) := by ring
      _ = 0 := by rw [hn, sub_self, zero_mul]
  rw [hfun0] at hcomb
  have heq0 : (S - u 0 - u 1 * x - u 2 * x ^ 2) - (r * x) * (S - u 0 - u 1 * x) -
      (s * x ^ 2) * (S - u 0) - (t * x ^ 3) * S = 0 :=
    hcomb.unique hasSum_zero
  have hSval : S = (u 0 + (u 1 - r * u 0) * x + (u 2 - r * u 1 - s * u 0) * x ^ 2) /
      (1 - r * x - s * x ^ 2 - t * x ^ 3) := by
    apply eq_div_of_mul_eq hden
    linear_combination heq0
  rwa [← hSval]

/-- Analytic generating function `HasSum` for `genTribSeq` over `ℝ`. -/
theorem hasSum_genTribSeq_mul_pow {r s t a b c x : ℝ}
    (hsum : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) :
    HasSum (fun n ↦ genTribSeq r s t a b c n * x ^ n)
      ((a + (b - r * a) * x + (c - r * b - s * a) * x ^ 2) /
        (1 - r * x - s * x ^ 2 - t * x ^ 3)) := by
  have h := hasSum_of_isSolution_genTribRec (isSolution_genTribSeq r s t a b c) hsum hden
  simpa only [genTribSeq_zero, genTribSeq_one, genTribSeq_two] using h

/-- Analytic generating function `tsum` for `genTribSeq` over `ℝ`. -/
theorem tsum_genTribSeq_mul_pow {r s t a b c x : ℝ}
    (hsum : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) :
    ∑' n : ℕ, genTribSeq r s t a b c n * x ^ n =
      (a + (b - r * a) * x + (c - r * b - s * a) * x ^ 2) /
        (1 - r * x - s * x ^ 2 - t * x ^ 3) :=
  (hasSum_genTribSeq_mul_pow hsum hden).tsum_eq

private theorem isSolution_genTribSpinor_re (r s t a b c : ℝ) (k : Fin 2) :
    (genTribRec r s t).IsSolution (fun n ↦ (genTribSpinor r s t a b c n k).re) := by
  rw [isSolution_genTribRec_iff]
  intro n
  have h := congrArg (fun ψ ↦ (ψ k).re) (genTribSpinor_add_three r s t a b c n)
  simpa using h

private theorem isSolution_genTribSpinor_im (r s t a b c : ℝ) (k : Fin 2) :
    (genTribRec r s t).IsSolution (fun n ↦ (genTribSpinor r s t a b c n k).im) := by
  rw [isSolution_genTribRec_iff]
  intro n
  have h := congrArg (fun ψ ↦ (ψ k).im) (genTribSpinor_add_three r s t a b c n)
  simpa using h

/-- **Analytic Theorem (`\eqref{generatingfunction1}`, real part, `HasSum`)**:
for any `r s t a b c x : ℝ` where `∑_{n ≥ 0} V_n x^n` converges and `1 - r*x - s*x^2 - t*x^3 ≠ 0`,
the real part of `∑_{n ≥ 0} φ_n(k) x^n` sums to the real part of the rational spinor
`(φ₀ + x • (φ₁ - r • φ₀) + x^2 • (φ₂ - r • φ₁ - s • φ₀)) * (1 - r*x - s*x^2 - t*x^3)⁻¹`. -/
theorem hasSum_genTribSpinor_re_mul_pow {r s t a b c x : ℝ}
    (hsum : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) (k : Fin 2) :
    HasSum (fun n ↦ (genTribSpinor r s t a b c n k).re * x ^ n)
      (((genTribSpinor r s t a b c 0 k +
          x • (genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k +
          x ^ 2 • (genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
            s • genTribSpinor r s t a b c 0) k) *
          algebraMap ℝ (SplitComplex ℝ) (1 - r * x - s * x ^ 2 - t * x ^ 3)⁻¹).re) := by
  have h := hasSum_of_isSolution_genTribRec (isSolution_genTribSpinor_re r s t a b c k)
    (summable_genTribSpinor_re_mul_pow hsum k) hden
  convert h using 1
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, mul_zero, add_zero, QuadraticAlgebra.re_add,
    QuadraticAlgebra.re_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, QuadraticAlgebra.re_sub]
  rw [← div_eq_mul_inv]
  ring

/-- **Analytic Theorem (`\eqref{generatingfunction1}`, hyperbolic-imaginary part, `HasSum`)**:
for any `r s t a b c x : ℝ` where `∑_{n ≥ 0} V_n x^n` converges and `1 - r*x - s*x^2 - t*x^3 ≠ 0`,
the `j`-part of `∑_{n ≥ 0} φ_n(k) x^n` sums to the `j`-part of
`(φ₀ + x • (φ₁ - r • φ₀) + x^2 • (φ₂ - r • φ₁ - s • φ₀)) * (1 - r*x - s*x^2 - t*x^3)⁻¹`. -/
theorem hasSum_genTribSpinor_im_mul_pow {r s t a b c x : ℝ}
    (hsum : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) (k : Fin 2) :
    HasSum (fun n ↦ (genTribSpinor r s t a b c n k).im * x ^ n)
      (((genTribSpinor r s t a b c 0 k +
          x • (genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k +
          x ^ 2 • (genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
            s • genTribSpinor r s t a b c 0) k) *
          algebraMap ℝ (SplitComplex ℝ) (1 - r * x - s * x ^ 2 - t * x ^ 3)⁻¹).im) := by
  have h := hasSum_of_isSolution_genTribRec (isSolution_genTribSpinor_im r s t a b c k)
    (summable_genTribSpinor_im_mul_pow hsum k) hden
  convert h using 1
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, mul_zero, zero_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, QuadraticAlgebra.im_sub]
  rw [← div_eq_mul_inv]
  ring

/-- `tsum` form of `hasSum_genTribSpinor_re_mul_pow`. -/
theorem tsum_genTribSpinor_re_mul_pow {r s t a b c x : ℝ}
    (hsum : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) (k : Fin 2) :
    ∑' n : ℕ, (genTribSpinor r s t a b c n k).re * x ^ n =
      ((genTribSpinor r s t a b c 0 k +
          x • (genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k +
          x ^ 2 • (genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
            s • genTribSpinor r s t a b c 0) k) *
          algebraMap ℝ (SplitComplex ℝ) (1 - r * x - s * x ^ 2 - t * x ^ 3)⁻¹).re :=
  (hasSum_genTribSpinor_re_mul_pow hsum hden k).tsum_eq

/-- `tsum` form of `hasSum_genTribSpinor_im_mul_pow`. -/
theorem tsum_genTribSpinor_im_mul_pow {r s t a b c x : ℝ}
    (hsum : Summable (fun n ↦ genTribSeq r s t a b c n * x ^ n))
    (hden : 1 - r * x - s * x ^ 2 - t * x ^ 3 ≠ 0) (k : Fin 2) :
    ∑' n : ℕ, (genTribSpinor r s t a b c n k).im * x ^ n =
      ((genTribSpinor r s t a b c 0 k +
          x • (genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k +
          x ^ 2 • (genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
            s • genTribSpinor r s t a b c 0) k) *
          algebraMap ℝ (SplitComplex ℝ) (1 - r * x - s * x ^ 2 - t * x ^ 3)⁻¹).im :=
  (hasSum_genTribSpinor_im_mul_pow hsum hden k).tsum_eq

/-- Unconditional analytic generating function for `genTribSeq` on the guaranteed convergence disc
`|x| * max 1 (|r| + |s| + |t|) < 1`. -/
theorem hasSum_genTribSeq_mul_pow_of_mul_lt_one {r s t a b c x : ℝ}
    (hx : |x| * max 1 (|r| + |s| + |t|) < 1) :
    HasSum (fun n ↦ genTribSeq r s t a b c n * x ^ n)
      ((a + (b - r * a) * x + (c - r * b - s * a) * x ^ 2) /
        (1 - r * x - s * x ^ 2 - t * x ^ 3)) :=
  hasSum_genTribSeq_mul_pow (summable_genTribSeq_mul_pow_of_mul_lt_one hx)
    (genTribDenom_ne_zero_of_mul_lt_one hx)

/-- Unconditional analytic generating function for the real part of `genTribSpinor` on
`|x| * max 1 (|r| + |s| + |t|) < 1`. -/
theorem hasSum_genTribSpinor_re_mul_pow_of_mul_lt_one {r s t a b c x : ℝ}
    (hx : |x| * max 1 (|r| + |s| + |t|) < 1) (k : Fin 2) :
    HasSum (fun n ↦ (genTribSpinor r s t a b c n k).re * x ^ n)
      (((genTribSpinor r s t a b c 0 k +
          x • (genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k +
          x ^ 2 • (genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
            s • genTribSpinor r s t a b c 0) k) *
          algebraMap ℝ (SplitComplex ℝ) (1 - r * x - s * x ^ 2 - t * x ^ 3)⁻¹).re) :=
  hasSum_genTribSpinor_re_mul_pow (summable_genTribSeq_mul_pow_of_mul_lt_one hx)
    (genTribDenom_ne_zero_of_mul_lt_one hx) k

/-- Unconditional analytic generating function for the hyperbolic-imaginary part of `genTribSpinor`
on `|x| * max 1 (|r| + |s| + |t|) < 1`. -/
theorem hasSum_genTribSpinor_im_mul_pow_of_mul_lt_one {r s t a b c x : ℝ}
    (hx : |x| * max 1 (|r| + |s| + |t|) < 1) (k : Fin 2) :
    HasSum (fun n ↦ (genTribSpinor r s t a b c n k).im * x ^ n)
      (((genTribSpinor r s t a b c 0 k +
          x • (genTribSpinor r s t a b c 1 - r • genTribSpinor r s t a b c 0) k +
          x ^ 2 • (genTribSpinor r s t a b c 2 - r • genTribSpinor r s t a b c 1 -
            s • genTribSpinor r s t a b c 0) k) *
          algebraMap ℝ (SplitComplex ℝ) (1 - r * x - s * x ^ 2 - t * x ^ 3)⁻¹).im) :=
  hasSum_genTribSpinor_im_mul_pow (summable_genTribSeq_mul_pow_of_mul_lt_one hx)
    (genTribDenom_ne_zero_of_mul_lt_one hx) k

/-- Non-vacuity witness for the analytic generating function at
`(r, s, t, a, b, c) = (1, 1, 1, 1, 1, 1)` and `x = 1 / 5`. -/
theorem hasSum_genTribSeq_witness :
    HasSum (fun n ↦ genTribSeq (1 : ℝ) 1 1 1 1 1 n * (1 / 5 : ℝ) ^ n) (60 / 47) := by
  have hx : |(1 / 5 : ℝ)| * max 1 (|(1 : ℝ)| + |1| + |1|) < 1 := by norm_num
  have h := hasSum_genTribSeq_mul_pow_of_mul_lt_one (r := 1) (s := 1) (t := 1)
    (a := 1) (b := 1) (c := 1) hx
  norm_num at h
  exact h

end AnalyticGeneratingFunction

end Papers.arxiv_2405_13184
