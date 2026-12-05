module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Sadegh Soudjani, Paolo
   Zuliani, "Verification of Quantum Circuits through Discrete-Time Barrier Certificates",
   arXiv:2408.07591, https://arxiv.org/abs/2408.07591. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2408_07591.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugate-Flattening Polynomials, Hermitian Sum of Squares, and Complex Semi-Algebraic Sets

This module formalizes the conjugate-flattening definitions of Section 4 (`main.tex:303-317`) and
the Hermitian Sum of Squares (HSOS), positive semidefinite matrix, and complex semi-algebraic set
theory of Sections 5.1–5.2 (`main.tex:345-443`) of Lewis, Soudjani, and Zuliani
(`arXiv:2408.07591`).

## Main definitions

* `Papers.arxiv_2408_07591.IsConjugateFlattening`: conjugate-flattening functions
  `P : (ι → ℂ) → ℝ` (`main.tex:303-305`).
* `Papers.arxiv_2408_07591.evalConj`,
  `Papers.arxiv_2408_07591.IsConjugateFlatteningPoly`: evaluation `p(z, z̄)` and
  conjugate-flattening polynomials (`main.tex:306-308`).
* `Papers.arxiv_2408_07591.IsHSOS`: Hermitian Sum of Squares (`def:hsos`, `main.tex:345-348`).
* `Papers.arxiv_2408_07591.monomialsLE`, `Papers.arxiv_2408_07591.monomialVec`: basis vector
  of all monomials of total degree `≤ d`.
* `Papers.arxiv_2408_07591.semialgebraicSet`,
  `Papers.arxiv_2408_07591.IsComplexSemialgebraic`: complex semi-algebraic sets
  (`main.tex:435-441`).

## Main results

* `Papers.arxiv_2408_07591.evalConj_injective`: Wirtinger injectivity showing that a
  conjugate-flattening polynomial `p(z, u)` is uniquely determined by its values `p(z, z̄)`.
* `Papers.arxiv_2408_07591.hsos_real_and_nonneg`: Proposition 1 (`prop:hsos:positive`,
  `main.tex:357-368`), every HSOS function is real and nonnegative.
* `Papers.arxiv_2408_07591.posSemidef_iff_forall_quadForm_nonneg`: equivalence between Mathlib's
  `Matrix.PosSemidef` and Definition (`main.tex:372-374`) over `ℂ`.
* `Papers.arxiv_2408_07591.hsos_semidefinite_strict_lt_counterexample`: counterexample to the
  literal degree `< d` wording in Proposition 2 (`main.tex:380`).
* `Papers.arxiv_2408_07591.hsos_iff_exists_posSemidef`: Proposition 2 (`prop:hsos:semidefinite`,
  `main.tex:378-420`) repaired to monomials of degree `≤ d` (for conjugate-flattening polynomials
  of degree `≤ 2d`).
-/

public section

namespace Papers.arxiv_2408_07591

open Matrix MvPolynomial
open scoped ComplexOrder

/-! ### Conjugate-Flattening Functions and Polynomials -/

/-- A function `P : (ι → ℂ) → ℝ` is conjugate-flattening (`main.tex:303-305`) if `P(z) = p(z, z̄)`
for some `p : (ι → ℂ) → (ι → ℂ) → ℂ` taking real values on `(z, z̄)`. -/
def IsConjugateFlattening {ι : Type*} (P : (ι → ℂ) → ℝ) : Prop :=
  ∃ p : (ι → ℂ) → (ι → ℂ) → ℂ, ∀ z : ι → ℂ, (P z : ℂ) = p z (star z)

/-- Evaluation of a polynomial `p ∈ ℂ[z, u]` at `(z, z̄)`. -/
noncomputable def evalConj {ι : Type*} (p : MvPolynomial (ι ⊕ ι) ℂ) (z : ι → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z (star z)) p

/-- A real-valued function `P : (ι → ℂ) → ℝ` is a conjugate-flattening polynomial
(`main.tex:306-308`) if `(P z : ℂ) = p(z, z̄)` for some complex multivariate polynomial
`p ∈ ℂ[z, u]`. -/
def IsConjugateFlatteningPoly {ι : Type*} (P : (ι → ℂ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (ι ⊕ ι) ℂ, ∀ z : ι → ℂ, (P z : ℂ) = evalConj p z

/-- Every conjugate-flattening polynomial is a conjugate-flattening function. -/
theorem IsConjugateFlatteningPoly.isConjugateFlattening {ι : Type*} {P : (ι → ℂ) → ℝ}
    (hP : IsConjugateFlatteningPoly P) : IsConjugateFlattening P := by
  rcases hP with ⟨p, hp⟩
  exact ⟨fun z u ↦ MvPolynomial.eval (Sum.elim z u) p, hp⟩

/-- `evalConj` preserves addition. -/
@[simp]
theorem evalConj_add {ι : Type*} (p q : MvPolynomial (ι ⊕ ι) ℂ) (z : ι → ℂ) :
    evalConj (p + q) z = evalConj p z + evalConj q z :=
  map_add _ p q

/-- `evalConj` preserves multiplication. -/
@[simp]
theorem evalConj_mul {ι : Type*} (p q : MvPolynomial (ι ⊕ ι) ℂ) (z : ι → ℂ) :
    evalConj (p * q) z = evalConj p z * evalConj q z :=
  map_mul _ p q

/-- `evalConj` preserves subtraction. -/
@[simp]
theorem evalConj_sub {ι : Type*} (p q : MvPolynomial (ι ⊕ ι) ℂ) (z : ι → ℂ) :
    evalConj (p - q) z = evalConj p z - evalConj q z :=
  map_sub _ p q

/-- `evalConj` preserves negation. -/
@[simp]
theorem evalConj_neg {ι : Type*} (p : MvPolynomial (ι ⊕ ι) ℂ) (z : ι → ℂ) :
    evalConj (-p) z = -evalConj p z :=
  map_neg _ p

/-- `evalConj` on `0`. -/
@[simp]
theorem evalConj_zero {ι : Type*} (z : ι → ℂ) :
    evalConj (0 : MvPolynomial (ι ⊕ ι) ℂ) z = 0 := by
  simp [evalConj]

/-- `evalConj` on `1`. -/
@[simp]
theorem evalConj_one {ι : Type*} (z : ι → ℂ) :
    evalConj (1 : MvPolynomial (ι ⊕ ι) ℂ) z = 1 := by
  simp [evalConj]

/-- `evalConj` on a constant polynomial. -/
@[simp]
theorem evalConj_C {ι : Type*} (c : ℂ) (z : ι → ℂ) :
    evalConj (C c : MvPolynomial (ι ⊕ ι) ℂ) z = c := by
  simp [evalConj]

/-- `evalConj` on a left variable `z_i`. -/
@[simp]
theorem evalConj_X_inl {ι : Type*} (i : ι) (z : ι → ℂ) :
    evalConj (X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℂ) z = z i := by
  simp [evalConj]

/-- `evalConj` on a right variable `z̄_i`. -/
@[simp]
theorem evalConj_X_inr {ι : Type*} (i : ι) (z : ι → ℂ) :
    evalConj (X (Sum.inr i) : MvPolynomial (ι ⊕ ι) ℂ) z = star (z i) := by
  simp [evalConj]

private noncomputable def wirtingerFwd (ι : Type*) :
    MvPolynomial (ι ⊕ ι) ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ ι) ℂ :=
  MvPolynomial.aeval <|
    Sum.elim
      (fun i ↦ X (Sum.inl i) + C Complex.I * X (Sum.inr i))
      (fun i ↦ X (Sum.inl i) - C Complex.I * X (Sum.inr i))

private noncomputable def wirtingerInv (ι : Type*) :
    MvPolynomial (ι ⊕ ι) ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ ι) ℂ :=
  MvPolynomial.aeval <|
    Sum.elim
      (fun i ↦ C ((1 / 2 : ℂ)) * (X (Sum.inl i) + X (Sum.inr i)))
      (fun i ↦ C ((-Complex.I / 2 : ℂ)) * (X (Sum.inl i) - X (Sum.inr i)))

private theorem wirtingerInv_comp_fwd (ι : Type*) :
    (wirtingerInv ι).comp (wirtingerFwd ι) = AlgHom.id ℂ (MvPolynomial (ι ⊕ ι) ℂ) := by
  apply MvPolynomial.algHom_ext
  rintro (i | i)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, wirtingerFwd, wirtingerInv, aeval_X,
      Sum.elim_inl, map_add, map_mul, aeval_C, Sum.elim_inr, algebraMap_eq]
    have h1 : (C (Complex.I : ℂ) : MvPolynomial (ι ⊕ ι) ℂ) * C (-Complex.I / 2) = C (1 / 2) := by
      rw [← map_mul]
      congr 1
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      ring_nf
      rw [Complex.I_sq]
      ring
    calc
      C (1 / 2 : ℂ) * (X (Sum.inl i) + X (Sum.inr i)) +
          C Complex.I * (C (-Complex.I / 2) * (X (Sum.inl i) - X (Sum.inr i)))
        = C (1 / 2 : ℂ) * (X (Sum.inl i) + X (Sum.inr i)) +
          (C Complex.I * C (-Complex.I / 2)) * (X (Sum.inl i) - X (Sum.inr i)) := by ring
      _ = C (1 / 2 : ℂ) * (X (Sum.inl i) + X (Sum.inr i)) +
          C (1 / 2 : ℂ) * (X (Sum.inl i) - X (Sum.inr i)) := by rw [h1]
      _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * X (Sum.inl i) := by ring
      _ = X (Sum.inl i) := by
        rw [← map_add]
        norm_num
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, wirtingerFwd, wirtingerInv, aeval_X,
      Sum.elim_inr, map_sub, map_mul, aeval_C, Sum.elim_inl, algebraMap_eq]
    have h1 : (C (Complex.I : ℂ) : MvPolynomial (ι ⊕ ι) ℂ) * C (-Complex.I / 2) = C (1 / 2) := by
      rw [← map_mul]
      congr 1
      ring_nf
      rw [Complex.I_sq]
      ring
    calc
      C (1 / 2 : ℂ) * (X (Sum.inl i) + X (Sum.inr i)) -
          C Complex.I * (C (-Complex.I / 2) * (X (Sum.inl i) - X (Sum.inr i)))
        = C (1 / 2 : ℂ) * (X (Sum.inl i) + X (Sum.inr i)) -
          (C Complex.I * C (-Complex.I / 2)) * (X (Sum.inl i) - X (Sum.inr i)) := by ring
      _ = C (1 / 2 : ℂ) * (X (Sum.inl i) + X (Sum.inr i)) -
          C (1 / 2 : ℂ) * (X (Sum.inl i) - X (Sum.inr i)) := by rw [h1]
      _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * X (Sum.inr i) := by ring
      _ = X (Sum.inr i) := by
        rw [← map_add]
        norm_num

/-- **Wirtinger uniqueness**: a complex polynomial `p(z, u) ∈ ℂ[z, u]` is uniquely determined by
its conjugate-flattening evaluation `z ↦ p(z, z̄)` on `ℂ^ι`. -/
theorem evalConj_injective {ι : Type*} : Function.Injective (evalConj (ι := ι)) := by
  intro p q hpq
  have hreal : ∀ v ∈ Set.pi Set.univ (fun _ : ι ⊕ ι ↦ Set.range ((↑) : ℝ → ℂ)),
      MvPolynomial.eval v (wirtingerFwd ι p) = MvPolynomial.eval v (wirtingerFwd ι q) := by
    intro v hv
    have hx : ∀ i : ι, ∃ r : ℝ, (r : ℂ) = v (Sum.inl i) := fun i ↦ hv (Sum.inl i) trivial
    have hy : ∀ i : ι, ∃ r : ℝ, (r : ℂ) = v (Sum.inr i) := fun i ↦ hv (Sum.inr i) trivial
    choose x hx using hx
    choose y hy using hy
    let z : ι → ℂ := fun i ↦ ⟨x i, y i⟩
    have hcomp : ∀ r : MvPolynomial (ι ⊕ ι) ℂ,
        MvPolynomial.eval v (wirtingerFwd ι r) = evalConj r z := by
      intro r
      change (MvPolynomial.aeval v) (wirtingerFwd ι r) =
        (MvPolynomial.aeval (Sum.elim z (star z))) r
      have heq : (MvPolynomial.aeval v).comp (wirtingerFwd ι) =
          MvPolynomial.aeval (Sum.elim z (star z)) := by
        apply MvPolynomial.algHom_ext
        rintro (i | i)
        · simp only [AlgHom.comp_apply, wirtingerFwd, aeval_X, Sum.elim_inl, map_add, map_mul,
            aeval_C, ← hx i, ← hy i]
          apply Complex.ext <;> simp [z]
        · simp only [AlgHom.comp_apply, wirtingerFwd, aeval_X, Sum.elim_inr, map_sub, map_mul,
            aeval_C, ← hx i, ← hy i, Pi.star_apply, Complex.star_def]
          apply Complex.ext <;> simp [z]
      exact AlgHom.congr_fun heq r
    rw [hcomp p, hcomp q, hpq]
  have hinf : ∀ _ : ι ⊕ ι, (Set.range ((↑) : ℝ → ℂ)).Infinite :=
    fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective
  have hfwd : wirtingerFwd ι p = wirtingerFwd ι q :=
    MvPolynomial.funext_set (fun _ ↦ Set.range ((↑) : ℝ → ℂ)) hinf hreal
  have := congrArg (wirtingerInv ι) hfwd
  simpa only [← AlgHom.comp_apply, wirtingerInv_comp_fwd, AlgHom.id_apply] using this

/-! ### Closure Properties of Conjugate-Flattening Polynomials -/

/-- Constant real functions are conjugate-flattening polynomials. -/
theorem isConjugateFlatteningPoly_const {ι : Type*} (c : ℝ) :
    IsConjugateFlatteningPoly (fun _ : ι → ℂ ↦ c) :=
  ⟨C (c : ℂ), fun _ ↦ by simp⟩

/-- Squared modulus `‖z j‖² = z_j z̄_j` is a conjugate-flattening polynomial (`main.tex:316`). -/
theorem isConjugateFlatteningPoly_normSq_coord {ι : Type*} (j : ι) :
    IsConjugateFlatteningPoly (fun z : ι → ℂ ↦ ‖z j‖ ^ 2) := by
  refine ⟨X (Sum.inl j) * X (Sum.inr j), fun z ↦ ?_⟩
  simp only [evalConj_mul, evalConj_X_inl, evalConj_X_inr, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Real part `Re(z_j) = (z_j + z̄_j)/2` is a conjugate-flattening polynomial (`main.tex:316`). -/
theorem isConjugateFlatteningPoly_re_coord {ι : Type*} (j : ι) :
    IsConjugateFlatteningPoly (fun z : ι → ℂ ↦ (z j).re) := by
  refine ⟨C (1 / 2 : ℂ) * (X (Sum.inl j) + X (Sum.inr j)), fun z ↦ ?_⟩
  simp only [evalConj_mul, evalConj_C, evalConj_add, evalConj_X_inl, evalConj_X_inr,
    Complex.star_def]
  apply Complex.ext
  · simp; ring
  · simp

/-- Imaginary part `Im(z_j) = (z_j - z̄_j)/(2i)` is a conjugate-flattening polynomial
(`main.tex:316`). -/
theorem isConjugateFlatteningPoly_im_coord {ι : Type*} (j : ι) :
    IsConjugateFlatteningPoly (fun z : ι → ℂ ↦ (z j).im) := by
  refine ⟨C (-Complex.I / 2 : ℂ) * (X (Sum.inl j) - X (Sum.inr j)), fun z ↦ ?_⟩
  simp only [evalConj_mul, evalConj_C, evalConj_sub, evalConj_X_inl, evalConj_X_inr,
    Complex.star_def]
  apply Complex.ext
  · simp; ring
  · simp

/-- Sums of conjugate-flattening polynomials are conjugate-flattening polynomials. -/
theorem IsConjugateFlatteningPoly.add {ι : Type*} {P Q : (ι → ℂ) → ℝ}
    (hP : IsConjugateFlatteningPoly P) (hQ : IsConjugateFlatteningPoly Q) :
    IsConjugateFlatteningPoly (fun z ↦ P z + Q z) := by
  rcases hP with ⟨p, hp⟩
  rcases hQ with ⟨q, hq⟩
  exact ⟨p + q, fun z ↦ by simp [hp z, hq z]⟩

/-- Negations of conjugate-flattening polynomials are conjugate-flattening polynomials. -/
theorem IsConjugateFlatteningPoly.neg {ι : Type*} {P : (ι → ℂ) → ℝ}
    (hP : IsConjugateFlatteningPoly P) :
    IsConjugateFlatteningPoly (fun z ↦ -P z) := by
  rcases hP with ⟨p, hp⟩
  exact ⟨-p, fun z ↦ by simp [hp z]⟩

/-- Differences of conjugate-flattening polynomials are conjugate-flattening polynomials. -/
theorem IsConjugateFlatteningPoly.sub {ι : Type*} {P Q : (ι → ℂ) → ℝ}
    (hP : IsConjugateFlatteningPoly P) (hQ : IsConjugateFlatteningPoly Q) :
    IsConjugateFlatteningPoly (fun z ↦ P z - Q z) := by
  rcases hP with ⟨p, hp⟩
  rcases hQ with ⟨q, hq⟩
  exact ⟨p - q, fun z ↦ by simp [hp z, hq z]⟩

/-- Products of conjugate-flattening polynomials are conjugate-flattening polynomials. -/
theorem IsConjugateFlatteningPoly.mul {ι : Type*} {P Q : (ι → ℂ) → ℝ}
    (hP : IsConjugateFlatteningPoly P) (hQ : IsConjugateFlatteningPoly Q) :
    IsConjugateFlatteningPoly (fun z ↦ P z * Q z) := by
  rcases hP with ⟨p, hp⟩
  rcases hQ with ⟨q, hq⟩
  exact ⟨p * q, fun z ↦ by simp [hp z, hq z]⟩

/-- Real scalar multiples of conjugate-flattening polynomials are conjugate-flattening
polynomials. -/
theorem IsConjugateFlatteningPoly.smul {ι : Type*} (c : ℝ) {P : (ι → ℂ) → ℝ}
    (hP : IsConjugateFlatteningPoly P) :
    IsConjugateFlatteningPoly (fun z ↦ c * P z) :=
  (isConjugateFlatteningPoly_const c).mul hP

/-- Finite sums of conjugate-flattening polynomials are conjugate-flattening polynomials. -/
theorem IsConjugateFlatteningPoly.sum {ι κ : Type*} (s : Finset κ)
    {P : κ → (ι → ℂ) → ℝ} (hP : ∀ k ∈ s, IsConjugateFlatteningPoly (P k)) :
    IsConjugateFlatteningPoly (fun z ↦ ∑ k ∈ s, P k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isConjugateFlatteningPoly_const 0
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ k ∈ insert a s, P k z) = fun z ↦ P a z + ∑ k ∈ s, P k z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hP a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hP k (Finset.mem_insert_of_mem hk))

/-! ### Hermitian Sum of Squares (Definition `def:hsos` & Proposition `prop:hsos:positive`) -/

/-- A function `p : (ι → ℂ) → ℂ` is a Hermitian Sum of Squares (HSOS) (`def:hsos`,
`main.tex:345-348`) if `p(z) = ∑_{k=1}^m p_k(z) \overline{p_k(z)}` for complex polynomials
`p_k ∈ ℂ[z]` and `m ≥ 1`. -/
def IsHSOS {ι : Type*} (p : (ι → ℂ) → ℂ) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (ps : Fin m → MvPolynomial ι ℂ),
    ∀ z : ι → ℂ, p z = ∑ k : Fin m, MvPolynomial.eval z (ps k) * star (MvPolynomial.eval z (ps k))

/-- Equivalent characterization of `IsHSOS` without requiring `1 ≤ m` (the empty sum equals
`0 * star 0`). -/
theorem isHSOS_iff_exists_fin {ι : Type*} {p : (ι → ℂ) → ℂ} :
    IsHSOS p ↔ ∃ (m : ℕ) (ps : Fin m → MvPolynomial ι ℂ),
      ∀ z : ι → ℂ, p z =
        ∑ k : Fin m, MvPolynomial.eval z (ps k) * star (MvPolynomial.eval z (ps k)) := by
  constructor
  · rintro ⟨m, _, ps, hps⟩
    exact ⟨m, ps, hps⟩
  · rintro ⟨m, ps, hps⟩
    rcases m with _ | m
    · refine ⟨1, le_rfl, fun _ ↦ 0, fun z ↦ ?_⟩
      simp [hps z]
    · exact ⟨m + 1, Nat.succ_pos _, ps, hps⟩

/-- The zero function is HSOS. -/
theorem IsHSOS.zero {ι : Type*} : IsHSOS (fun _ : ι → ℂ ↦ (0 : ℂ)) :=
  ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ by simp⟩

/-- A single Hermitian square `p(z) \overline{p(z)}` is HSOS. -/
theorem IsHSOS.single {ι : Type*} (q : MvPolynomial ι ℂ) :
    IsHSOS (fun z : ι → ℂ ↦ MvPolynomial.eval z q * star (MvPolynomial.eval z q)) :=
  ⟨1, le_rfl, fun _ ↦ q, fun _ ↦ by simp⟩

/-- Every nonnegative real constant is HSOS. -/
theorem IsHSOS.of_nonneg_real {ι : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsHSOS (fun _ : ι → ℂ ↦ (c : ℂ)) := by
  refine ⟨1, le_rfl, fun _ ↦ C (Real.sqrt c : ℂ), fun _ ↦ ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, eval_C,
    Complex.star_def, Complex.conj_ofReal]
  norm_cast
  exact (Real.mul_self_sqrt hc).symm

/-- Sums of HSOS functions are HSOS. -/
theorem IsHSOS.add {ι : Type*} {p q : (ι → ℂ) → ℂ} (hp : IsHSOS p) (hq : IsHSOS q) :
    IsHSOS (fun z ↦ p z + q z) := by
  rcases hp with ⟨m₁, hm₁, ps₁, h₁⟩
  rcases hq with ⟨m₂, _, ps₂, h₂⟩
  refine ⟨m₁ + m₂, le_trans hm₁ (Nat.le_add_right m₁ m₂),
    Fin.append ps₁ ps₂, fun z ↦ ?_⟩
  dsimp only
  rw [h₁ z, h₂ z, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Nonnegative real scalar multiples of HSOS functions are HSOS. -/
theorem IsHSOS.smul_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {p : (ι → ℂ) → ℂ} (hp : IsHSOS p) :
    IsHSOS (fun z ↦ (c : ℂ) * p z) := by
  rcases hp with ⟨m, hm, ps, hps⟩
  refine ⟨m, hm, fun k ↦ C (Real.sqrt c : ℂ) * ps k, fun z ↦ ?_⟩
  dsimp only
  rw [hps z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, eval_C, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hc
  calc
    (c : ℂ) * (eval z (ps k) * (starRingEnd ℂ) (eval z (ps k)))
      = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
        (eval z (ps k) * (starRingEnd ℂ) (eval z (ps k))) := by rw [hsq]
    _ = (Real.sqrt c : ℂ) * eval z (ps k) *
        ((Real.sqrt c : ℂ) * (starRingEnd ℂ) (eval z (ps k))) := by ring

/-- Products of HSOS functions are HSOS. -/
theorem IsHSOS.mul {ι : Type*} {p q : (ι → ℂ) → ℂ} (hp : IsHSOS p) (hq : IsHSOS q) :
    IsHSOS (fun z ↦ p z * q z) := by
  rcases hp with ⟨m₁, hm₁, ps₁, h₁⟩
  rcases hq with ⟨m₂, hm₂, ps₂, h₂⟩
  let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun k ↦ ps₁ (e k).1 * ps₂ (e k).2, fun z ↦ ?_⟩
  dsimp only
  rw [h₁ z, h₂ z, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, star_mul']
  ring

/-- Finite sums of HSOS functions are HSOS. -/
theorem IsHSOS.sum {ι κ : Type*} (s : Finset κ) {p : κ → (ι → ℂ) → ℂ}
    (hp : ∀ k ∈ s, IsHSOS (p k)) : IsHSOS (fun z ↦ ∑ k ∈ s, p k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHSOS.zero
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ k ∈ insert a s, p k z) = fun z ↦ p a z + ∑ k ∈ s, p k z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hp a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hp k (Finset.mem_insert_of_mem hk))

/-- **Proposition 1** (`prop:hsos:positive`, `main.tex:357-368`): Every HSOS function `p(z)` takes
real, nonnegative values for all `z ∈ ℂ^ι`. -/
theorem hsos_real_and_nonneg {ι : Type*} {p : (ι → ℂ) → ℂ} (hp : IsHSOS p) (z : ι → ℂ) :
    (p z).im = 0 ∧ 0 ≤ (p z).re := by
  rcases hp with ⟨m, _, ps, hps⟩
  rw [hps z]
  have hterm : ∀ k : Fin m,
      MvPolynomial.eval z (ps k) * star (MvPolynomial.eval z (ps k)) =
        (Complex.normSq (MvPolynomial.eval z (ps k)) : ℂ) := by
    intro k
    rw [Complex.star_def, Complex.mul_conj]
  simp_rw [hterm, ← Complex.ofReal_sum]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _

/-- Corollary of Proposition 1 (`prop:hsos:positive`): under `ComplexOrder`, `0 ≤ p z`. -/
theorem IsHSOS.nonneg {ι : Type*} {p : (ι → ℂ) → ℂ} (hp : IsHSOS p) (z : ι → ℂ) :
    0 ≤ p z := by
  obtain ⟨him, hre⟩ := hsos_real_and_nonneg hp z
  rw [Complex.le_def]
  exact ⟨hre, him.symm⟩

/-- Corollary of Proposition 1: `p z = ((p z).re : ℂ)` for any HSOS function `p`. -/
theorem IsHSOS.eq_ofReal_re {ι : Type*} {p : (ι → ℂ) → ℂ} (hp : IsHSOS p) (z : ι → ℂ) :
    p z = ((p z).re : ℂ) := by
  obtain ⟨him, _⟩ := hsos_real_and_nonneg hp z
  exact Complex.ext rfl him

private theorem eval_map_comp {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : ι → R) (p : MvPolynomial ι R) :
    MvPolynomial.eval (fun i ↦ f (x i)) (MvPolynomial.map f p) = f (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- Remark (`main.tex:350-353`): restricting an HSOS polynomial with real coefficients to real
inputs yields a standard real sum of squares `∑_k p_k(x)^2`. -/
theorem hsos_real_eq_sum_sq {ι : Type*} {m : ℕ} (ps : Fin m → MvPolynomial ι ℝ) (x : ι → ℝ) :
    (∑ k : Fin m,
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom (ps k)) *
        star (MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom (ps k))))
      = ((∑ k : Fin m, (MvPolynomial.eval x (ps k)) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heval := eval_map_comp Complex.ofRealHom x (ps k)
  change MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom (ps k)) =
    (MvPolynomial.eval x (ps k) : ℂ) at heval
  rw [heval, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, sq]

/-! ### Positive Semidefinite Matrices over `ℂ` (`main.tex:372-374`) -/

/-- Equivalence between Mathlib's `Matrix.PosSemidef` and Definition (`main.tex:372-374`):
over `ℂ`, nonnegativity of the quadratic form `zᴴ Q z ≥ 0` for all `z : ι → ℂ` (under
`ComplexOrder`) automatically forces `Q` to be Hermitian via polarization. -/
theorem posSemidef_iff_forall_quadForm_nonneg {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℂ) :
    Q.PosSemidef ↔ ∀ z : ι → ℂ, 0 ≤ star z ⬝ᵥ (Q *ᵥ z) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  classical
  have hquad : ∀ (i j : ι) (a b : ℂ),
      star (a • Pi.single i (1 : ℂ) + b • Pi.single j (1 : ℂ)) ⬝ᵥ
        (Q *ᵥ (a • Pi.single i (1 : ℂ) + b • Pi.single j (1 : ℂ))) =
        star a * a * Q i i + star b * b * Q j j + star a * b * Q i j + star b * a * Q j i := by
    intro i j a b
    have hsingle : ∀ (k l : ι),
        Pi.single k (1 : ℂ) ⬝ᵥ (Q *ᵥ Pi.single l (1 : ℂ)) = Q k l := by
      intro k l
      simp [dotProduct, mulVec, Pi.single_apply]
    have hstar_single : ∀ (k : ι),
        star (Pi.single k (1 : ℂ) : ι → ℂ) = Pi.single k (1 : ℂ) := by
      intro k
      ext m
      by_cases hm : m = k <;> simp [hm]
    simp only [star_add, star_smul, hstar_single, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsingle]
    ring
  have hdiag_im : ∀ i : ι, (Q i i).im = 0 := by
    intro i
    have hi := h (Pi.single i (1 : ℂ))
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Q *ᵥ Pi.single i (1 : ℂ)) = Q i i := by
      have h0 := hquad i i 1 0
      simp only [one_smul, zero_smul, add_zero, star_one, star_zero, mul_zero, zero_mul,
        one_mul] at h0
      exact h0
    rw [hval, Complex.le_def] at hi
    exact hi.2.symm
  ext i j
  rw [conjTranspose_apply, Complex.star_def]
  have h1 := h (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
  have h1eq := hquad i j 1 1
  simp only [one_smul, star_one, one_mul] at h1eq
  rw [h1eq, Complex.le_def] at h1
  have him_sum : (Q i j).im + (Q j i).im = 0 := by
    have h0 := h1.2.symm
    simp only [Complex.add_im, Complex.zero_im, hdiag_im] at h0
    linarith
  have h2 := h (Pi.single i (1 : ℂ) + Complex.I • Pi.single j (1 : ℂ))
  have h2eq := hquad i j 1 Complex.I
  simp only [one_smul, star_one, one_mul, Complex.star_def, Complex.conj_I] at h2eq
  rw [h2eq, Complex.le_def] at h2
  have hre_diff : (Q i j).re - (Q j i).re = 0 := by
    have h0 := h2.2.symm
    have hII : -Complex.I * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hII, one_mul, mul_one] at h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.zero_im, hdiag_im, zero_mul, one_mul, add_zero, neg_zero,
      zero_add] at h0
    linarith
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

/-! ### Proposition 2: Equivalence Between HSOS Polynomials and PSD Matrices -/

/-- The finite set of exponent multi-indices `α : ι →₀ ℕ` of total degree `≤ d`. -/
noncomputable def monomialsLE (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (ι →₀ ℕ) :=
  ((Fintype.piFinset fun _ : ι ↦ Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm).filter
    fun α ↦ α.sum (fun _ e ↦ e) ≤ d

/-- Membership characterization for `monomialsLE`. -/
theorem mem_monomialsLE {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {α : ι →₀ ℕ} :
    α ∈ monomialsLE ι d ↔ α.sum (fun _ e ↦ e) ≤ d := by
  simp only [monomialsLE, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  refine ⟨Finsupp.equivFunOnFinite α, fun i ↦ ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
  have hi : α i ≤ α.sum (fun _ e ↦ e) := by
    by_cases h0 : α i = 0
    · simp [h0]
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
  exact Nat.lt_succ_of_le (le_trans hi hle)

/-- The zero multi-index belongs to `monomialsLE ι d` for every `d`. -/
theorem zero_mem_monomialsLE {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    (0 : ι →₀ ℕ) ∈ monomialsLE ι d := by
  rw [mem_monomialsLE]
  simp

/-- The finite set of exponent multi-indices `α : ι →₀ ℕ` of total degree strictly `< d`
(used to state the counterexample to the literal `< d` wording of `main.tex:380`). -/
noncomputable def monomialsLT (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (ι →₀ ℕ) :=
  (monomialsLE ι d).filter fun α ↦ α.sum (fun _ e ↦ e) < d

/-- Membership characterization for `monomialsLT`. -/
theorem mem_monomialsLT {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {α : ι →₀ ℕ} :
    α ∈ monomialsLT ι d ↔ α.sum (fun _ e ↦ e) < d := by
  simp only [monomialsLT, Finset.mem_filter, mem_monomialsLE, and_iff_right_iff_imp]
  exact Nat.le_of_lt

/-- The vector `v(z)` of all monomials in `z` of total degree `≤ d`. -/
noncomputable def monomialVec (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ) :
    monomialsLE ι d → ℂ :=
  fun α ↦ MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))

/-- Evaluation formula for `monomialVec` at a multi-index `α`. -/
theorem monomialVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ)
    (α : monomialsLE ι d) :
    monomialVec ι d z α = MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ)) := by
  rfl

/-- At the zero multi-index, `monomialVec` evaluates to `1`. -/
@[simp]
theorem monomialVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ) :
    monomialVec ι d z ⟨0, zero_mem_monomialsLE d⟩ = 1 := by
  simp [monomialVec]

/-- The vector of all monomials in `z` of total degree strictly `< d`. -/
noncomputable def monomialVecLT (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ) :
    monomialsLT ι d → ℂ :=
  fun α ↦ MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))

/-- Counterexample to the literal degree `< d` wording in Proposition 2 (`prop:hsos:semidefinite`,
`main.tex:380`): for `n = 1` and `d = 1`, `p(z) = z_0 \overline{z_0}` is a conjugate-flattening
polynomial of total degree `2 = 2 * 1` that is HSOS, yet no matrix `Q` indexed by monomials of
degree strictly `< 1` can satisfy `p(z) = v(z)ᴴ Q v(z)` for all `z : Fin 1 → ℂ`. -/
theorem hsos_semidefinite_strict_lt_counterexample :
    let q : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ := X (Sum.inl 0) * X (Sum.inr 0)
    q.totalDegree = 2 * 1 ∧
    IsHSOS (evalConj q) ∧
    ¬ ∃ Q : Matrix (monomialsLT (Fin 1) 1) (monomialsLT (Fin 1) 1) ℂ,
        Q.PosSemidef ∧
        ∀ z : Fin 1 → ℂ,
          evalConj q z = star (monomialVecLT (Fin 1) 1 z) ⬝ᵥ (Q *ᵥ monomialVecLT (Fin 1) 1 z) := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · have hq : q = MvPolynomial.monomial
        (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) (1 : ℂ) := by
      simp [q, MvPolynomial.X]
    rw [hq, MvPolynomial.totalDegree_monomial _ one_ne_zero]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simp
  · refine ⟨1, le_rfl, fun _ ↦ X 0, fun z ↦ ?_⟩
    simp [q]
  · rintro ⟨Q, _, hQ⟩
    have hconst : ∀ z : Fin 1 → ℂ,
        monomialVecLT (Fin 1) 1 z = fun _ ↦ (1 : ℂ) := by
      intro z
      ext ⟨α, hα⟩
      rw [mem_monomialsLT] at hα
      have hα0 : α = 0 := by
        apply Finsupp.ext
        intro i
        have hi : α i ≤ α.sum (fun _ e ↦ e) := by
          by_cases h0 : α i = 0
          · simp [h0]
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      simp [monomialVecLT, hα0]
    have h0 := hQ (fun _ ↦ 0)
    have h1 := hQ (fun _ ↦ 1)
    rw [hconst] at h0 h1
    have heq : evalConj q (fun _ ↦ 0) = evalConj q (fun _ ↦ 1) := h0.trans h1.symm
    simp [q] at heq

private theorem evalConj_rename_inl_mul_conj {ι : Type*} (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    evalConj
        (MvPolynomial.rename Sum.inl p *
          MvPolynomial.rename Sum.inr (MvPolynomial.map (starRingEnd ℂ) p)) z =
      MvPolynomial.eval z p * star (MvPolynomial.eval z p) := by
  rw [evalConj_mul, evalConj, evalConj, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  have h1 : (Sum.elim z (star z) ∘ Sum.inl) = z := rfl
  have h2 : (Sum.elim z (star z) ∘ Sum.inr) = star z := rfl
  rw [h1, h2]
  congr 1
  exact eval_map_comp (starRingEnd ℂ) z p

private theorem coeff_rename_inl_mul_rename_inr {ι : Type*}
    (p r : MvPolynomial ι ℂ) (α : ι →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr r).coeff
        (α.mapDomain Sum.inl + α.mapDomain Sum.inr) =
      p.coeff α * r.coeff α := by
  classical
  rw [MvPolynomial.coeff_mul]
  let target : (ι ⊕ ι →₀ ℕ) × (ι ⊕ ι →₀ ℕ) := (α.mapDomain Sum.inl, α.mapDomain Sum.inr)
  have hmem : target ∈ Finset.antidiagonal (α.mapDomain Sum.inl + α.mapDomain Sum.inr) := by
    rw [Finset.mem_antidiagonal]
  rw [Finset.sum_eq_single target]
  · rw [MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective,
      MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective]
  · intro x hx hne
    by_contra hnz
    have h1 : (MvPolynomial.rename Sum.inl p).coeff x.1 ≠ 0 := left_ne_zero_of_mul hnz
    have h2 : (MvPolynomial.rename Sum.inr r).coeff x.2 ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨u, hu, _⟩ := MvPolynomial.coeff_rename_ne_zero Sum.inl p x.1 h1
    obtain ⟨v, hv, _⟩ := MvPolynomial.coeff_rename_ne_zero Sum.inr r x.2 h2
    have hsum : x.1 + x.2 = α.mapDomain Sum.inl + α.mapDomain Sum.inr :=
      Finset.mem_antidiagonal.mp hx
    rw [← hu, ← hv] at hsum
    have huα : u = α := by
      ext i
      have hi := DFunLike.congr_fun hsum (Sum.inl i)
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, add_zero] at hi
      exact hi
    have hvα : v = α := by
      ext i
      have hi := DFunLike.congr_fun hsum (Sum.inr i)
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add, zero_add] at hi
      exact hi
    exact hne (Prod.ext (by rw [← hu, huα]) (by rw [← hv, hvα]))
  · intro hnot
    exact (hnot hmem).elim

/-- If a conjugate-flattening polynomial `q(z, u)` of total degree `≤ 2d` has an HSOS
representation `∑_k p_k(z) \overline{p_k(z)}`, then every component polynomial `p_k` has total
degree `≤ d`. -/
theorem hsos_component_totalDegree_le {ι : Type*} {d m : ℕ}
    {q : MvPolynomial (ι ⊕ ι) ℂ} (hq : q.totalDegree ≤ 2 * d)
    {ps : Fin m → MvPolynomial ι ℂ}
    (hps : ∀ z : ι → ℂ, evalConj q z =
      ∑ k : Fin m, MvPolynomial.eval z (ps k) * star (MvPolynomial.eval z (ps k))) :
    ∀ k : Fin m, (ps k).totalDegree ≤ d := by
  let q' : MvPolynomial (ι ⊕ ι) ℂ :=
    ∑ k : Fin m,
      MvPolynomial.rename Sum.inl (ps k) *
        MvPolynomial.rename Sum.inr (MvPolynomial.map (starRingEnd ℂ) (ps k))
  have hqq' : q = q' := by
    apply evalConj_injective
    ext z
    rw [hps z]
    change _ = MvPolynomial.eval (Sum.elim z (star z)) q'
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (evalConj_rename_inl_mul_conj (ps k) z).symm
  intro k₀
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun α hα ↦ ?_
  by_contra hgt
  push Not at hgt
  let β : ι ⊕ ι →₀ ℕ := α.mapDomain Sum.inl + α.mapDomain Sum.inr
  have hβ_deg : β.sum (fun _ e ↦ e) = 2 * α.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    omega
  have hqβ : q.coeff β = 0 := by
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    have hαsum : α.sum (fun _ e ↦ e) = ∑ i ∈ α.support, α i := rfl
    have hβsum : β.sum (fun _ e ↦ e) = ∑ i ∈ β.support, β i := rfl
    omega
  rw [hqq', MvPolynomial.coeff_sum] at hqβ
  have hsum_norm : ∑ k : Fin m, Complex.normSq ((ps k).coeff α) = 0 := by
    have hre := congrArg Complex.re hqβ
    rw [Complex.zero_re, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_map, Complex.mul_conj,
      Complex.ofReal_re]
  have hk₀_zero : Complex.normSq ((ps k₀).coeff α) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg _).mp hsum_norm k₀
      (Finset.mem_univ k₀)
  exact (MvPolynomial.mem_support_iff.mp hα) (Complex.normSq_eq_zero.mp hk₀_zero)

private theorem eval_poly_eq_dotProduct_monomialVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (p : MvPolynomial ι ℂ) (hp : p.totalDegree ≤ d) (z : ι → ℂ) :
    MvPolynomial.eval z p =
      ∑ α : monomialsLE ι d, p.coeff α.1 * monomialVec ι d z α := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  have hsub : p.support ⊆ monomialsLE ι d := by
    intro α hα
    rw [mem_monomialsLE]
    exact le_trans (MvPolynomial.le_totalDegree hα) hp
  rw [Finset.sum_subset hsub]
  · rw [← Finset.sum_coe_sort (monomialsLE ι d)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [monomialVec, MvPolynomial.eval_monomial]
  · intro α _ hnot
    have hc : p.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
    simp [hc]

private theorem quadForm_conjTranspose_mul_self_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix κ ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ ((Bᴴ * B) *ᵥ v) = ∑ k : κ, (B *ᵥ v) k * star ((B *ᵥ v) k) := by
  rw [dotProduct_mulVec, ← vecMul_vecMul, ← star_mulVec, ← dotProduct_mulVec]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

open scoped MatrixOrder in
/-- **Proposition 2** (`prop:hsos:semidefinite`, `main.tex:378-420`, repaired to monomials of
degree `≤ d` and generalized to degree `≤ 2d`): a conjugate-flattening polynomial `q(z, u)` of
total degree `≤ 2d` yields an HSOS function `z ↦ q(z, z̄)` if and only if there exists a Hermitian
positive semidefinite matrix `Q` indexed by all monomials of degree `≤ d` such that
`q(z, z̄) = v(z)ᴴ Q v(z)` for all `z : ι → ℂ`. -/
theorem hsos_iff_exists_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : MvPolynomial (ι ⊕ ι) ℂ) (hq : q.totalDegree ≤ 2 * d) :
    IsHSOS (evalConj q) ↔
      ∃ Q : Matrix (monomialsLE ι d) (monomialsLE ι d) ℂ,
        Q.PosSemidef ∧
        ∀ z : ι → ℂ,
          evalConj q z = star (monomialVec ι d z) ⬝ᵥ (Q *ᵥ monomialVec ι d z) := by
  constructor
  · rintro ⟨m, _, ps, hps⟩
    have hdeg := hsos_component_totalDegree_le hq hps
    let B : Matrix (Fin m) (monomialsLE ι d) ℂ := fun k α ↦ (ps k).coeff α.1
    refine ⟨Bᴴ * B, Matrix.posSemidef_conjTranspose_mul_self B, fun z ↦ ?_⟩
    rw [hps z, quadForm_conjTranspose_mul_self_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hBv : (B *ᵥ monomialVec ι d z) k = MvPolynomial.eval z (ps k) := by
      rw [eval_poly_eq_dotProduct_monomialVec (ps k) (hdeg k) z]
      rfl
    rw [hBv]
  · rintro ⟨Q, hQ, hQeval⟩
    have hQnn : (0 : Matrix (monomialsLE ι d) (monomialsLE ι d) ℂ) ≤ Q :=
      Matrix.nonneg_iff_posSemidef.mpr hQ
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQnn
    rw [Matrix.star_eq_conjTranspose] at hB
    let e : Fin (Fintype.card (monomialsLE ι d)) ≃ monomialsLE ι d :=
      (Fintype.equivFin (monomialsLE ι d)).symm
    have hcard_pos : 1 ≤ Fintype.card (monomialsLE ι d) := by
      rw [Fintype.card_coe]
      exact Finset.one_le_card.mpr ⟨0, zero_mem_monomialsLE d⟩
    let ps : Fin (Fintype.card (monomialsLE ι d)) → MvPolynomial ι ℂ :=
      fun k ↦ ∑ α : monomialsLE ι d, MvPolynomial.monomial α.1 (B (e k) α)
    refine ⟨Fintype.card (monomialsLE ι d), hcard_pos, ps, fun z ↦ ?_⟩
    rw [hQeval z, hB, quadForm_conjTranspose_mul_self_eq_sum]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpk : MvPolynomial.eval z (ps k) = (B *ᵥ monomialVec ι d z) (e k) := by
      simp only [ps, map_sum, MvPolynomial.eval_monomial, Matrix.mulVec, dotProduct, monomialVec]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    rw [hpk]

/-- Corollary of Proposition 2 (`prop:hsos:semidefinite`): every Hermitian quadratic form
`z ↦ v(z)ᴴ Q v(z)` with `Q.PosSemidef` is HSOS (no degree hypothesis needed). -/
theorem isHSOS_of_posSemidef_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {Q : Matrix (monomialsLE ι d) (monomialsLE ι d) ℂ} (hQ : Q.PosSemidef) :
    IsHSOS (fun z : ι → ℂ ↦ star (monomialVec ι d z) ⬝ᵥ (Q *ᵥ monomialVec ι d z)) := by
  let q : MvPolynomial (ι ⊕ ι) ℂ :=
    ∑ α : monomialsLE ι d, ∑ β : monomialsLE ι d,
      C (Q α β) *
        (MvPolynomial.rename Sum.inr (MvPolynomial.monomial α.1 (1 : ℂ)) *
          MvPolynomial.rename Sum.inl (MvPolynomial.monomial β.1 (1 : ℂ)))
  have hq_eval : ∀ z : ι → ℂ,
      evalConj q z = star (monomialVec ι d z) ⬝ᵥ (Q *ᵥ monomialVec ι d z) := by
    intro z
    simp only [q, evalConj, map_sum, map_mul, eval_C, eval_rename, dotProduct, mulVec,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hα : MvPolynomial.eval (Sum.elim z (star z) ∘ Sum.inr)
        (MvPolynomial.monomial α.1 (1 : ℂ)) = star (monomialVec ι d z α) := by
      simp only [monomialVec, MvPolynomial.eval_monomial, Function.comp_apply, Sum.elim_inr,
        one_mul, Pi.star_apply, Complex.star_def, map_finsuppProd, map_pow]
    have hβ : MvPolynomial.eval (Sum.elim z (star z) ∘ Sum.inl)
        (MvPolynomial.monomial β.1 (1 : ℂ)) = monomialVec ι d z β := by
      rfl
    rw [hα, hβ]
    ring
  have hq_deg : q.totalDegree ≤ 2 * d := by
    refine MvPolynomial.totalDegree_finsetSum_le fun α _ ↦
      MvPolynomial.totalDegree_finsetSum_le fun β _ ↦ ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hα : (MvPolynomial.rename (Sum.inr : ι → ι ⊕ ι)
        (MvPolynomial.monomial α.1 (1 : ℂ))).totalDegree ≤ d :=
      le_trans (MvPolynomial.totalDegree_rename_le _ _)
        (le_trans (MvPolynomial.totalDegree_monomial_le _ _) (mem_monomialsLE.mp α.2))
    have hβ : (MvPolynomial.rename (Sum.inl : ι → ι ⊕ ι)
        (MvPolynomial.monomial β.1 (1 : ℂ))).totalDegree ≤ d :=
      le_trans (MvPolynomial.totalDegree_rename_le _ _)
        (le_trans (MvPolynomial.totalDegree_monomial_le _ _) (mem_monomialsLE.mp β.2))
    omega
  have h := (hsos_iff_exists_posSemidef q hq_deg).mpr ⟨Q, hQ, hq_eval⟩
  simpa only [funext hq_eval] using h

/-! ### Complex Semi-Algebraic Sets (`main.tex:435-443`) -/

/-- The subset `{z ∈ ℂ^ι | ∀ i, 0 ≤ g i z}` defined by a finite vector `g` of real-valued
functions (`main.tex:436-440`). -/
def semialgebraicSet {ι : Type*} {m : ℕ} (g : Fin m → (ι → ℂ) → ℝ) : Set (ι → ℂ) :=
  { z | ∀ i : Fin m, 0 ≤ g i z }

/-- Membership characterization for `semialgebraicSet`. -/
theorem mem_semialgebraicSet_iff {ι : Type*} {m : ℕ} {g : Fin m → (ι → ℂ) → ℝ} {z : ι → ℂ} :
    z ∈ semialgebraicSet g ↔ ∀ i : Fin m, 0 ≤ g i z := by
  rfl

/-- A set `Z ⊆ ℂ^ι` is complex semi-algebraic (`main.tex:435-441`) if `Z = {z | g(z) ≥ 0}` for
some finite vector `g` of conjugate-flattening polynomials. -/
def IsComplexSemialgebraic {ι : Type*} (Z : Set (ι → ℂ)) : Prop :=
  ∃ (m : ℕ) (g : Fin m → (ι → ℂ) → ℝ),
    (∀ i : Fin m, IsConjugateFlatteningPoly (g i)) ∧ Z = semialgebraicSet g

/-- The unit sphere `unitSphere ι` of pure quantum states is complex semi-algebraic. -/
theorem unitSphere_isComplexSemialgebraic (ι : Type*) [Fintype ι] :
    IsComplexSemialgebraic (unitSphere ι) := by
  let g : Fin 2 → (ι → ℂ) → ℝ :=
    ![fun z ↦ (∑ j : ι, ‖z j‖ ^ 2) - 1, fun z ↦ 1 - ∑ j : ι, ‖z j‖ ^ 2]
  refine ⟨2, g, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (IsConjugateFlatteningPoly.sum Finset.univ
        fun j _ ↦ isConjugateFlatteningPoly_normSq_coord j).sub
        (isConjugateFlatteningPoly_const 1)
    · exact (isConjugateFlatteningPoly_const 1).sub
        (IsConjugateFlatteningPoly.sum Finset.univ
          fun j _ ↦ isConjugateFlatteningPoly_normSq_coord j)
  · ext z
    simp only [mem_unitSphere_iff, mem_semialgebraicSet_iff, Fin.forall_fin_two, g,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_nonneg]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩

end Papers.arxiv_2408_07591
