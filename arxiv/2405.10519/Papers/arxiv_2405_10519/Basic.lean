module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Prime Values of Bivariate
   Polynomials without Constant Terms: A Recursive Algorithm", arXiv:2405.10519,
   https://arxiv.org/abs/2405.10519. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Evaluation, Growth, and Shift Divisibility for Bivariate Polynomials Without Constant Term

This module develops the foundational evaluation, positivity, growth, and divisibility properties
for bivariate polynomials with non-negative integer coefficients and zero constant term, modeled
directly on `MvPolynomial (Fin 2) ℕ` under the condition `MvPolynomial.constantCoeff f = 0`, in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_10519.bivarEval`: evaluation of `f : MvPolynomial (Fin 2) ℕ` at `(x, y)`.
* `Papers.arxiv_2405_10519.bivarEvalZ`: evaluation of `f : MvPolynomial (Fin 2) ℕ` over `ℤ` via
  `MvPolynomial.map (algebraMap ℕ ℤ)`.
* `Papers.arxiv_2405_10519.valueSet`: the set $S_f = \{ f(x, y) \mid x, y \ge 1 \}$.
* `Papers.arxiv_2405_10519.RepresentsPrime`: existence of $x, y \ge 1$ with $f(x, y)$ prime.
* `Papers.arxiv_2405_10519.UnivRepresentsPrime`: existence of $x \ge 1$ with $f(x)$ prime for a
  univariate polynomial `f : Polynomial ℕ`.
* `Papers.arxiv_2405_10519.bivarEval_pos_of_ne_zero`: positivity $f(x, y) > 0$ on positive inputs
  for nonzero $f$.
* `Papers.arxiv_2405_10519.infinite_valueSet`: infinitude of $S_f$ when $f(0, 0) = 0$ and
  $f \neq 0$.
* `Papers.arxiv_2405_10519.gcd_eq_one_of_gcd_eval_eq_one`: coprimality propagation
  $\gcd(a, f(a, b)) = 1 \implies \gcd(a, b) = 1$.
* `Papers.arxiv_2405_10519.not_prime_of_one_lt_gcd`: composite evaluation when $\gcd(a, b) > 1$
  and $f$ is neither $X_0$ nor $X_1$.
* `Papers.arxiv_2405_10519.infinite_nonprime_bivarEval`: infinitely many positive input pairs
  produce non-prime values when $f(0, 0) = 0$.
* `Papers.arxiv_2405_10519.dvd_bivarEval_of_dvd_shift`,
  `Papers.arxiv_2405_10519.dvd_shift_of_dvd_bivarEval`,
  `Papers.arxiv_2405_10519.dvd_bivarEvalZ_of_dvd_sub`,
  `Papers.arxiv_2405_10519.dvd_bivarEvalZ_sub_of_dvd`: shift divisibility transfers over `ℕ` and
  `ℤ`.
* `Papers.arxiv_2405_10519.not_prime_bivarEval_comp_diag`,
  `Papers.arxiv_2405_10519.not_prime_bivarEval_comp_zero`: non-primality of recursive
  self-compositions $f(f(a, b), f(a, b))$ and $f(x, f(x, 0))$.
* `Papers.arxiv_2405_10519.gcd_eq_one_of_prime_shift_of_lt`,
  `Papers.arxiv_2405_10519.prime_of_prime_self_shift_of_two_le`,
  `Papers.arxiv_2405_10519.cor_m_part4_gcd_eq_one`,
  `Papers.arxiv_2405_10519.cor_m_part4`: primality consequences for shifted evaluations.

## Source correspondence

* Section 3 (Definitions and Setup): `bivarEval`, `bivarEvalZ`, `valueSet`, `RepresentsPrime`,
  `UnivRepresentsPrime`.
* Section 4, Lemma 1: `bivarEval_pos_of_ne_zero`.
* Section 4, Lemma 2: `infinite_valueSet`.
* Section 4, unnumbered implication $\gcd(a, b) > 1 \implies f(a, b)$ not prime:
  `not_prime_of_one_lt_gcd`.
* Section 4, Equation (1): `gcd_eq_one_of_gcd_eval_eq_one`.
* Section 4, Theorem 1: `infinite_nonprime_bivarEval`.
* Section 4.1, Lemma 3: `not_prime_bivarEval_comp_diag`, `not_prime_bivarEval_comp_zero`.
* Section 4.1, Lemma 4, parts 1–2: `dvd_bivarEval_of_dvd_shift`,
  `dvd_shift_of_dvd_bivarEval`.
* Section 4.1, Corollary 1, parts 1–2: `dvd_bivarEvalZ_of_dvd_sub`, `dvd_bivarEvalZ_sub_of_dvd`.
* Section 4.1, Corollary 2, parts 2–4: `gcd_eq_one_of_prime_shift_of_lt`,
  `prime_of_prime_self_shift_of_two_le`, `cor_m_part4_gcd_eq_one`, `cor_m_part4`.

## Formalization notes

Several intermediate statements in Section 4 of `arXiv:2405.10519` omit boundary exclusions for
single-variable coordinate projections or unit evaluations:
* The unnumbered claim $\gcd(a, b) > 1 \implies f(a, b)$ is not prime and Lemma 3(1) exclude
  $f(x, y) = x$ and $f(x, y) = y$ (`not_prime_of_one_lt_gcd`, `not_prime_bivarEval_comp_diag`).
* Lemma 3(2) ($f(x, f(x, 0))$ is not prime) requires $f(x, y) \neq x$ and $x \ge 2$
  (`not_prime_bivarEval_comp_zero`).
* Corollary 2(2) requires strict growth $f(x, y) < f(x, y + f(a, b))$ when $f$ may be independent
  of its second variable (`gcd_eq_one_of_prime_shift_of_lt`), and Corollary 2(3) requires
  $f(x, b) \ge 2$ to exclude $f(x, b) = 1$ (`prime_of_prime_self_shift_of_two_le`).
-/

@[expose] public section

namespace Papers.arxiv_2405_10519

/-! ### Core evaluation and value sets -/

/-- Evaluates a bivariate polynomial `f : MvPolynomial (Fin 2) ℕ` at natural-number inputs
`(x, y)`. -/
noncomputable def bivarEval (f : MvPolynomial (Fin 2) ℕ) (x y : ℕ) : ℕ :=
  MvPolynomial.eval ![x, y] f

theorem bivarEval_def (f : MvPolynomial (Fin 2) ℕ) (x y : ℕ) :
    bivarEval f x y = MvPolynomial.eval ![x, y] f :=
  rfl

@[simp, grind =]
theorem bivarEval_zero (x y : ℕ) : bivarEval 0 x y = 0 := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_one (x y : ℕ) : bivarEval 1 x y = 1 := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_X0 (x y : ℕ) : bivarEval (MvPolynomial.X 0) x y = x := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_X1 (x y : ℕ) : bivarEval (MvPolynomial.X 1) x y = y := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_add (f g : MvPolynomial (Fin 2) ℕ) (x y : ℕ) :
    bivarEval (f + g) x y = bivarEval f x y + bivarEval g x y := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_mul (f g : MvPolynomial (Fin 2) ℕ) (x y : ℕ) :
    bivarEval (f * g) x y = bivarEval f x y * bivarEval g x y := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_pow (f : MvPolynomial (Fin 2) ℕ) (n x y : ℕ) :
    bivarEval (f ^ n) x y = bivarEval f x y ^ n := by
  simp [bivarEval]

@[grind =]
theorem bivarEval_C (c x y : ℕ) : bivarEval (MvPolynomial.C c) x y = c := by
  simp [bivarEval]

@[simp, grind =]
theorem bivarEval_natCast (c x y : ℕ) :
    bivarEval (c : MvPolynomial (Fin 2) ℕ) x y = c := by
  simp [bivarEval]

@[simp]
theorem bivarEval_ofNat (n : ℕ) [n.AtLeastTwo] (x y : ℕ) :
    bivarEval (ofNat(n) : MvPolynomial (Fin 2) ℕ) x y = ofNat(n) := by
  simp [bivarEval]

@[grind =]
theorem bivarEval_monomial (d : Fin 2 →₀ ℕ) (c x y : ℕ) :
    bivarEval (MvPolynomial.monomial d c) x y = c * x ^ d 0 * y ^ d 1 := by
  rw [bivarEval, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_assoc]

/-- Evaluating `f` at `(0, 0)` recovers its constant coefficient. -/
@[grind =]
theorem bivarEval_zero_zero (f : MvPolynomial (Fin 2) ℕ) :
    bivarEval f 0 0 = MvPolynomial.constantCoeff f := by
  have hzero : (![0, 0] : Fin 2 → ℕ) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [bivarEval, hzero, MvPolynomial.eval_zero]

/-- If `f` has zero constant term, then `f(0, 0) = 0`. -/
theorem bivarEval_zero_zero_of_constantCoeff_eq_zero {f : MvPolynomial (Fin 2) ℕ}
    (hf : MvPolynomial.constantCoeff f = 0) : bivarEval f 0 0 = 0 := by
  rw [bivarEval_zero_zero, hf]

/-- Expresses `bivarEval f x y` as the finite sum of monomial values over `f.support`. -/
theorem bivarEval_sum_coeff (f : MvPolynomial (Fin 2) ℕ) (x y : ℕ) :
    bivarEval f x y = ∑ d ∈ f.support, f.coeff d * x ^ d 0 * y ^ d 1 := by
  rw [bivarEval, ← MvPolynomial.eval₂_id, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [RingHom.id_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_assoc]

/-- Evaluates `f : MvPolynomial (Fin 2) ℕ` at integer inputs `(x, y)` after mapping coefficients
into `ℤ`. -/
noncomputable def bivarEvalZ (f : MvPolynomial (Fin 2) ℕ) (x y : ℤ) : ℤ :=
  MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap ℕ ℤ) f)

theorem bivarEvalZ_def (f : MvPolynomial (Fin 2) ℕ) (x y : ℤ) :
    bivarEvalZ f x y = MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap ℕ ℤ) f) :=
  rfl

@[simp, grind =]
theorem bivarEvalZ_zero (x y : ℤ) : bivarEvalZ 0 x y = 0 := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_one (x y : ℤ) : bivarEvalZ 1 x y = 1 := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_X0 (x y : ℤ) : bivarEvalZ (MvPolynomial.X 0) x y = x := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_X1 (x y : ℤ) : bivarEvalZ (MvPolynomial.X 1) x y = y := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_add (f g : MvPolynomial (Fin 2) ℕ) (x y : ℤ) :
    bivarEvalZ (f + g) x y = bivarEvalZ f x y + bivarEvalZ g x y := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_mul (f g : MvPolynomial (Fin 2) ℕ) (x y : ℤ) :
    bivarEvalZ (f * g) x y = bivarEvalZ f x y * bivarEvalZ g x y := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_pow (f : MvPolynomial (Fin 2) ℕ) (n : ℕ) (x y : ℤ) :
    bivarEvalZ (f ^ n) x y = bivarEvalZ f x y ^ n := by
  simp [bivarEvalZ]

@[grind =]
theorem bivarEvalZ_C (c : ℕ) (x y : ℤ) : bivarEvalZ (MvPolynomial.C c) x y = (c : ℤ) := by
  simp [bivarEvalZ]

@[simp, grind =]
theorem bivarEvalZ_natCast_poly (c : ℕ) (x y : ℤ) :
    bivarEvalZ (c : MvPolynomial (Fin 2) ℕ) x y = (c : ℤ) := by
  simp [bivarEvalZ]

@[simp]
theorem bivarEvalZ_ofNat (n : ℕ) [n.AtLeastTwo] (x y : ℤ) :
    bivarEvalZ (ofNat(n) : MvPolynomial (Fin 2) ℕ) x y = ofNat(n) := by
  simp [bivarEvalZ]

/-- Integer evaluation agrees with natural-number evaluation on cast natural inputs. -/
@[simp, grind =]
theorem bivarEvalZ_natCast (f : MvPolynomial (Fin 2) ℕ) (x y : ℕ) :
    bivarEvalZ f x y = (bivarEval f x y : ℤ) := by
  have hcast : (algebraMap ℕ ℤ) ∘ ![x, y] = ![(x : ℤ), (y : ℤ)] := by
    ext i
    fin_cases i <;> rfl
  rw [bivarEval, bivarEvalZ, ← hcast, ← MvPolynomial.map_eval]
  rfl

/-- The set of values attained by `f` on pairs of positive integers. -/
def valueSet (f : MvPolynomial (Fin 2) ℕ) : Set ℕ :=
  { n : ℕ | ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ bivarEval f x y = n }

theorem valueSet_def (f : MvPolynomial (Fin 2) ℕ) :
    valueSet f = { n : ℕ | ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ bivarEval f x y = n } :=
  rfl

@[simp, grind =]
theorem mem_valueSet_iff {f : MvPolynomial (Fin 2) ℕ} {n : ℕ} :
    n ∈ valueSet f ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ bivarEval f x y = n :=
  Iff.rfl

theorem bivarEval_mem_valueSet {f : MvPolynomial (Fin 2) ℕ} {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    bivarEval f x y ∈ valueSet f :=
  ⟨x, y, hx, hy, rfl⟩

/-- A bivariate polynomial over `ℕ` represents a prime if it attains a prime value at some pair of
positive integers `(x, y)`. -/
def RepresentsPrime (f : MvPolynomial (Fin 2) ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ Nat.Prime (bivarEval f x y)

theorem representsPrime_def (f : MvPolynomial (Fin 2) ℕ) :
    RepresentsPrime f = ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ Nat.Prime (bivarEval f x y) :=
  rfl

@[simp, grind =]
theorem representsPrime_iff {f : MvPolynomial (Fin 2) ℕ} :
    RepresentsPrime f ↔ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ Nat.Prime (bivarEval f x y) :=
  Iff.rfl

theorem representsPrime_iff_exists_mem_valueSet (f : MvPolynomial (Fin 2) ℕ) :
    RepresentsPrime f ↔ ∃ p ∈ valueSet f, Nat.Prime p := by
  constructor
  · rintro ⟨x, y, hx, hy, hp⟩
    exact ⟨bivarEval f x y, ⟨x, y, hx, hy, rfl⟩, hp⟩
  · rintro ⟨_, ⟨x, y, hx, hy, rfl⟩, hp⟩
    exact ⟨x, y, hx, hy, hp⟩

/-- A univariate polynomial over `ℕ` represents a prime if it attains a prime value at some
positive integer `x`. -/
def UnivRepresentsPrime (f : Polynomial ℕ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (f.eval x)

theorem univRepresentsPrime_def (f : Polynomial ℕ) :
    UnivRepresentsPrime f = ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (f.eval x) :=
  rfl

@[simp, grind =]
theorem univRepresentsPrime_iff {f : Polynomial ℕ} :
    UnivRepresentsPrime f ↔ ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (f.eval x) :=
  Iff.rfl

/-! ### Monotonicity, growth, positivity, and infinitude -/

/-- A nonzero multivariate polynomial has nonempty support. -/
private theorem support_nonempty_of_ne_zero {f : MvPolynomial (Fin 2) ℕ} (hf : f ≠ 0) :
    f.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hf
  ext d
  simpa using MvPolynomial.notMem_support_iff.mp (by simp [hemp] : d ∉ f.support)

/-- Every monomial in the support of a polynomial with zero constant term has positive total
degree. -/
private theorem one_le_deg_of_mem_support {f : MvPolynomial (Fin 2) ℕ}
    (hf : MvPolynomial.constantCoeff f = 0) {d : Fin 2 →₀ ℕ} (hd : d ∈ f.support) :
    1 ≤ d 0 + d 1 := by
  by_contra hlt
  have hd0 : d = 0 := by
    ext i
    fin_cases i <;> simp <;> omega
  subst hd0
  exact MvPolynomial.mem_support_iff.mp hd hf

/-- Polynomials in `MvPolynomial (Fin 2) ℕ` are monotone in both arguments. -/
theorem bivarEval_mono (f : MvPolynomial (Fin 2) ℕ) {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    bivarEval f x₁ y₁ ≤ bivarEval f x₂ y₂ := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [bivarEval_add]
    exact Nat.add_le_add hp hq
  | mul_X p i hp =>
    fin_cases i
    · simp only [Fin.zero_eta, bivarEval_mul, bivarEval_X0]
      exact Nat.mul_le_mul hp hx
    · simp only [Fin.mk_one, bivarEval_mul, bivarEval_X1]
      exact Nat.mul_le_mul hp hy

/-- A nonzero polynomial with non-negative integer coefficients is strictly positive at every pair
of positive integer inputs. -/
theorem bivarEval_pos_of_ne_zero {f : MvPolynomial (Fin 2) ℕ} (hf : f ≠ 0) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 < bivarEval f x y := by
  obtain ⟨d, hd⟩ := support_nonempty_of_ne_zero hf
  have hcoeff : 0 < f.coeff d := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd)
  have hterm : 0 < f.coeff d * x ^ d 0 * y ^ d 1 :=
    Nat.mul_pos (Nat.mul_pos hcoeff (Nat.pow_pos hx)) (Nat.pow_pos hy)
  have hle : f.coeff d * x ^ d 0 * y ^ d 1 ≤ bivarEval f x y := by
    rw [bivarEval_sum_coeff]
    exact Finset.single_le_sum (f := fun m ↦ f.coeff m * x ^ m 0 * y ^ m 1)
      (fun _ _ ↦ Nat.zero_le _) hd
  exact lt_of_lt_of_le hterm hle

/-- If `f` is nonzero and has zero constant term, then `bivarEval f` strictly increases whenever
both positive inputs strictly increase. -/
private theorem bivarEval_strictMono_both {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) (hf : f ≠ 0) {x₁ x₂ y₁ y₂ : ℕ}
    (hx1 : 1 ≤ x₁) (hy1 : 1 ≤ y₁) (hx : x₁ < x₂) (hy : y₁ < y₂) :
    bivarEval f x₁ y₁ < bivarEval f x₂ y₂ := by
  obtain ⟨d, hd⟩ := support_nonempty_of_ne_zero hf
  have hdeg : 1 ≤ d 0 + d 1 := one_le_deg_of_mem_support hf0 hd
  have hcoeff : 0 < f.coeff d := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd)
  rw [bivarEval_sum_coeff, bivarEval_sum_coeff]
  refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨d, hd, ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx.le _))
      (Nat.pow_le_pow_left hy.le _)
  · rcases (by omega : 1 ≤ d 0 ∨ 1 ≤ d 1) with hd0 | hd1
    · have hpowx : x₁ ^ d 0 < x₂ ^ d 0 := Nat.pow_lt_pow_left hx (by omega)
      have hlt1 : f.coeff d * x₁ ^ d 0 * y₁ ^ d 1 < f.coeff d * x₂ ^ d 0 * y₁ ^ d 1 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpowx hcoeff) (Nat.pow_pos hy1)
      exact lt_of_lt_of_le hlt1
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy.le _))
    · have hpowy : y₁ ^ d 1 < y₂ ^ d 1 := Nat.pow_lt_pow_left hy (by omega)
      have hpos1 : 0 < f.coeff d * x₁ ^ d 0 := Nat.mul_pos hcoeff (Nat.pow_pos hx1)
      have hlt1 : f.coeff d * x₁ ^ d 0 * y₁ ^ d 1 < f.coeff d * x₁ ^ d 0 * y₂ ^ d 1 :=
        Nat.mul_lt_mul_of_pos_left hpowy hpos1
      exact lt_of_lt_of_le hlt1
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx.le _)))

/-- For any bivariate polynomial `f` over `ℕ` with zero constant term, doubling `f(1, 1)` is
bounded above by `f(2, 2)`. -/
theorem two_mul_bivarEval_one_one_le_two_two {f : MvPolynomial (Fin 2) ℕ}
    (hf : MvPolynomial.constantCoeff f = 0) :
    2 * bivarEval f 1 1 ≤ bivarEval f 2 2 := by
  rw [bivarEval_sum_coeff, bivarEval_sum_coeff, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hdeg : 1 ≤ d 0 + d 1 := one_le_deg_of_mem_support hf hd
  have hpow : 2 ≤ 2 ^ (d 0 + d 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hdeg
  calc
    2 * (f.coeff d * 1 ^ d 0 * 1 ^ d 1) = f.coeff d * 2 := by simp [mul_comm]
    _ ≤ f.coeff d * 2 ^ (d 0 + d 1) := Nat.mul_le_mul_left _ hpow
    _ = f.coeff d * 2 ^ d 0 * 2 ^ d 1 := by rw [pow_add, mul_assoc]

/-- Any nonzero bivariate polynomial over `ℕ` without constant term attains infinitely many values
on positive integer pairs. -/
theorem infinite_valueSet {f : MvPolynomial (Fin 2) ℕ} (hf0 : MvPolynomial.constantCoeff f = 0)
    (hf : f ≠ 0) :
    (valueSet f).Infinite := by
  obtain ⟨d, hd⟩ := support_nonempty_of_ne_zero hf
  have hdeg : 1 ≤ d 0 + d 1 := one_le_deg_of_mem_support hf0 hd
  have hcoeff : 1 ≤ f.coeff d := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hd)
  have hdiag : ∀ t : ℕ, 1 ≤ t → t ≤ bivarEval f t t := fun t ht ↦ by
    have hpow : t ≤ t ^ (d 0 + d 1) := by
      simpa using Nat.pow_le_pow_right ht hdeg
    have hterm : t ≤ f.coeff d * t ^ d 0 * t ^ d 1 := by
      calc
        t = 1 * t := (one_mul t).symm
        _ ≤ f.coeff d * t ^ (d 0 + d 1) := Nat.mul_le_mul hcoeff hpow
        _ = f.coeff d * t ^ d 0 * t ^ d 1 := by rw [pow_add, mul_assoc]
    exact le_trans hterm (by
      rw [bivarEval_sum_coeff]
      exact Finset.single_le_sum (f := fun m ↦ f.coeff m * t ^ m 0 * t ^ m 1)
        (fun _ _ ↦ Nat.zero_le _) hd)
  by_contra hnotinf
  rw [Set.not_infinite] at hnotinf
  let M : ℕ := hnotinf.toFinset.sup id + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hmem : bivarEval f M M ∈ hnotinf.toFinset :=
    hnotinf.mem_toFinset.mpr (bivarEval_mem_valueSet hM1 hM1)
  have hsup : bivarEval f M M ≤ hnotinf.toFinset.sup id := Finset.le_sup (f := id) hmem
  have hge : M ≤ bivarEval f M M := hdiag M hM1
  omega

/-! ### Divisibility, coprimality, and infinitely many non-primes -/

/-- Any common divisor of `a` and `b` divides `f(a, b)` when `f` has zero constant term. -/
theorem dvd_bivarEval_of_dvd {f : MvPolynomial (Fin 2) ℕ} (hf : MvPolynomial.constantCoeff f = 0)
    {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ bivarEval f a b := by
  rw [bivarEval_sum_coeff]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : 1 ≤ m 0 + m 1 := one_le_deg_of_mem_support hf hm
  rcases (by omega : 1 ≤ m 0 ∨ 1 ≤ m 1) with hm0 | hm1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow ha (by omega)) _) _
  · exact dvd_mul_of_dvd_right (dvd_pow hb (by omega)) _

/-- For any polynomial `f` with zero constant term, `Nat.gcd a b` divides `f(a, b)`. -/
theorem gcd_dvd_bivarEval {f : MvPolynomial (Fin 2) ℕ} (hf : MvPolynomial.constantCoeff f = 0)
    (a b : ℕ) :
    Nat.gcd a b ∣ bivarEval f a b :=
  dvd_bivarEval_of_dvd hf (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- If `a` is coprime to `f(a, b)` and `f` has zero constant term, then `a` and `b` are coprime. -/
theorem gcd_eq_one_of_gcd_eval_eq_one {f : MvPolynomial (Fin 2) ℕ}
    (hf : MvPolynomial.constantCoeff f = 0) {a b : ℕ} (h : Nat.gcd a (bivarEval f a b) = 1) :
    Nat.gcd a b = 1 := by
  have hdvd : Nat.gcd a b ∣ Nat.gcd a (bivarEval f a b) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left a b) (gcd_dvd_bivarEval hf a b)
  rw [h] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

/-- If `f` is nonzero, has zero constant term, and is neither `X 0` nor `X 1`, then `f(d, d) > d`
for every `d ≥ 2`. -/
private theorem lt_bivarEval_diag_of_two_le {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) (hf : f ≠ 0)
    (hX0 : f ≠ MvPolynomial.X 0) (hX1 : f ≠ MvPolynomial.X 1) {d : ℕ} (hd : 2 ≤ d) :
    d < bivarEval f d d := by
  classical
  have hterm_ge : ∀ m ∈ f.support, d ≤ f.coeff m * d ^ m 0 * d ^ m 1 := fun m hm ↦ by
    have hdeg : 1 ≤ m 0 + m 1 := one_le_deg_of_mem_support hf0 hm
    have hcoeff : 1 ≤ f.coeff m := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hm)
    have hpow : d ≤ d ^ (m 0 + m 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < d) hdeg
    calc
      d = 1 * d := (one_mul d).symm
      _ ≤ f.coeff m * d ^ (m 0 + m 1) := Nat.mul_le_mul hcoeff hpow
      _ = f.coeff m * d ^ m 0 * d ^ m 1 := by rw [pow_add, mul_assoc]
  obtain ⟨m₀, hm₀⟩ := support_nonempty_of_ne_zero hf
  by_cases huniq : ∀ m ∈ f.support, m = m₀
  · have hfeq : f = MvPolynomial.monomial m₀ (f.coeff m₀) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton huniq
    have hdeg : 1 ≤ m₀ 0 + m₀ 1 := one_le_deg_of_mem_support hf0 hm₀
    have hcoeff : 1 ≤ f.coeff m₀ := Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hm₀)
    have hval : bivarEval f d d = f.coeff m₀ * d ^ (m₀ 0 + m₀ 1) := by
      conv_lhs => rw [hfeq]
      rw [bivarEval_monomial, mul_assoc, ← pow_add]
    rcases (by omega : 2 ≤ f.coeff m₀ ∨ f.coeff m₀ = 1) with hc2 | hc1
    · have hpow : d ≤ d ^ (m₀ 0 + m₀ 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < d) hdeg
      have hmul : 2 * d ≤ f.coeff m₀ * d ^ (m₀ 0 + m₀ 1) := Nat.mul_le_mul hc2 hpow
      omega
    · rcases (by omega : 2 ≤ m₀ 0 + m₀ 1 ∨ m₀ 0 + m₀ 1 = 1) with hdeg2 | hdeg1
      · have hpow2 : d ^ 2 ≤ d ^ (m₀ 0 + m₀ 1) :=
          Nat.pow_le_pow_right (by omega : 0 < d) hdeg2
        have hdlt : d < d ^ 2 := by
          calc
            d = d * 1 := (mul_one d).symm
            _ < d * d := Nat.mul_lt_mul_of_pos_left (by omega : 1 < d) (by omega : 0 < d)
            _ = d ^ 2 := (sq d).symm
        rw [hval, hc1, one_mul]
        exact lt_of_lt_of_le hdlt hpow2
      · exfalso
        rcases (by omega : (m₀ 0 = 1 ∧ m₀ 1 = 0) ∨ (m₀ 0 = 0 ∧ m₀ 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · apply hX0
          have hm_eq : m₀ = Finsupp.single 0 1 := by
            ext i
            fin_cases i <;> simp [h0, h1]
          rw [hfeq, hc1, hm_eq]
          rfl
        · apply hX1
          have hm_eq : m₀ = Finsupp.single 1 1 := by
            ext i
            fin_cases i <;> simp [h0, h1]
          rw [hfeq, hc1, hm_eq]
          rfl
  · push Not at huniq
    obtain ⟨m₁, hm₁, hne⟩ := huniq
    have hpair : ({m₀, m₁} : Finset (Fin 2 →₀ ℕ)) ⊆ f.support := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hm₀
      · rw [Finset.mem_singleton.mp hx1]
        exact hm₁
    have hle_sum :
        ∑ m ∈ ({m₀, m₁} : Finset (Fin 2 →₀ ℕ)), f.coeff m * d ^ m 0 * d ^ m 1 ≤
          bivarEval f d d := by
      rw [bivarEval_sum_coeff]
      exact Finset.sum_le_sum_of_subset hpair
    rw [Finset.sum_pair hne.symm] at hle_sum
    have h0 := hterm_ge m₀ hm₀
    have h1 := hterm_ge m₁ hm₁
    omega

/-- If `f` has zero constant term and is neither `X 0` nor `X 1`, then `f(a, b)` is composite (or
zero) at every positive pair `(a, b)` with `Nat.gcd a b > 1`. -/
theorem not_prime_of_one_lt_gcd {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0)
    (hX0 : f ≠ MvPolynomial.X 0) (hX1 : f ≠ MvPolynomial.X 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : 1 < Nat.gcd a b) :
    ¬ Nat.Prime (bivarEval f a b) := by
  by_cases hf : f = 0
  · subst hf
    simp [Nat.not_prime_zero]
  · intro hp
    let d := Nat.gcd a b
    have hd_dvd : d ∣ bivarEval f a b := gcd_dvd_bivarEval hf0 a b
    have hda : d ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
    have hdb : d ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    have hlt : d < bivarEval f a b :=
      lt_of_lt_of_le (lt_bivarEval_diag_of_two_le hf0 hf hX0 hX1 hg) (bivarEval_mono f hda hdb)
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with hd1 | hdeq <;> omega

/-- Every bivariate polynomial over `ℕ` with zero constant term takes non-prime values at
infinitely many pairs of positive integers. -/
theorem infinite_nonprime_bivarEval {f : MvPolynomial (Fin 2) ℕ}
    (hf : MvPolynomial.constantCoeff f = 0) :
    { p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ Nat.Prime (bivarEval f p.1 p.2) }.Infinite := by
  let g : ℕ → ℕ × ℕ := fun k ↦ (4 * (k + 1), 4 * (k + 1))
  have hginj : Function.Injective g := by
    intro k₁ k₂ h
    have hfst : 4 * (k₁ + 1) = 4 * (k₂ + 1) := congrArg Prod.fst h
    omega
  refine Set.infinite_of_injective_forall_mem hginj fun k ↦ ?_
  dsimp only [g, Set.mem_ofPred_eq]
  refine ⟨by omega, by omega, fun hp ↦ ?_⟩
  have h4 : 4 ∣ bivarEval f (4 * (k + 1)) (4 * (k + 1)) :=
    dvd_bivarEval_of_dvd hf ⟨k + 1, rfl⟩ ⟨k + 1, rfl⟩
  have h2 : 2 ∣ bivarEval f (4 * (k + 1)) (4 * (k + 1)) := dvd_trans ⟨2, rfl⟩ h4
  have heq : 2 = bivarEval f (4 * (k + 1)) (4 * (k + 1)) :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
  rw [← heq] at h4
  omega

/-! ### Shift divisibility and recursive compositions -/

/-- Polynomial evaluation over `ℕ` respects modular congruence in both arguments. -/
theorem bivarEval_modEq_of_modEq (f : MvPolynomial (Fin 2) ℕ) {a₁ a₂ b₁ b₂ m : ℕ}
    (ha : a₁ ≡ a₂ [MOD m]) (hb : b₁ ≡ b₂ [MOD m]) :
    bivarEval f a₁ b₁ ≡ bivarEval f a₂ b₂ [MOD m] := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [bivarEval_C, bivarEval_C]
  | add p q hp hq =>
    simp only [bivarEval_add]
    exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simp only [Fin.zero_eta, bivarEval_mul, bivarEval_X0]
      exact hp.mul ha
    · simp only [Fin.mk_one, bivarEval_mul, bivarEval_X1]
      exact hp.mul hb

/-- Shifting the second argument by `a` preserves `bivarEval f x y` modulo `a`. -/
theorem bivarEval_shift_modEq (f : MvPolynomial (Fin 2) ℕ) (x y a : ℕ) :
    bivarEval f x (y + a) ≡ bivarEval f x y [MOD a] :=
  bivarEval_modEq_of_modEq f (Nat.ModEq.refl x) (by simp [Nat.ModEq])

/-- Shifting both arguments by multiples of `e` preserves `bivarEval f x y` modulo `e`. -/
theorem bivarEval_shift_both_modEq (f : MvPolynomial (Fin 2) ℕ) {x y u v e : ℕ}
    (hu : e ∣ u) (hv : e ∣ v) :
    bivarEval f (x + u) (y + v) ≡ bivarEval f x y [MOD e] := by
  obtain ⟨ku, rfl⟩ := hu
  obtain ⟨kv, rfl⟩ := hv
  exact bivarEval_modEq_of_modEq f (by simp [Nat.ModEq]) (by simp [Nat.ModEq])

/-- If `e` divides `f(x, y + a)` and `a`, then `e` divides `f(x, y)`. -/
theorem dvd_bivarEval_of_dvd_shift {f : MvPolynomial (Fin 2) ℕ} {x y a e : ℕ}
    (h1 : e ∣ bivarEval f x (y + a)) (h2 : e ∣ a) :
    e ∣ bivarEval f x y := by
  have hmod : bivarEval f x (y + a) ≡ bivarEval f x y [MOD e] := by
    simpa using bivarEval_shift_both_modEq f (x := x) (dvd_zero e) h2
  rw [Nat.dvd_iff_mod_eq_zero] at h1 ⊢
  rwa [← hmod]

/-- If `e` divides `f(x, y)` and `a`, then `e` divides `f(x, y + a)`. -/
theorem dvd_shift_of_dvd_bivarEval {f : MvPolynomial (Fin 2) ℕ} {x y a e : ℕ}
    (h1 : e ∣ bivarEval f x y) (h2 : e ∣ a) :
    e ∣ bivarEval f x (y + a) := by
  have hmod : bivarEval f x (y + a) ≡ bivarEval f x y [MOD e] := by
    simpa using bivarEval_shift_both_modEq f (x := x) (dvd_zero e) h2
  rw [Nat.dvd_iff_mod_eq_zero] at h1 ⊢
  rwa [hmod]

/-- Difference divisibility for `bivarEvalZ` over `ℤ`. -/
private theorem dvd_sub_bivarEvalZ {f : MvPolynomial (Fin 2) ℕ} {x₁ x₂ y₁ y₂ d : ℤ}
    (hx : d ∣ x₁ - x₂) (hy : d ∣ y₁ - y₂) :
    d ∣ bivarEvalZ f x₁ y₁ - bivarEvalZ f x₂ y₂ := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [bivarEvalZ_add]
    have hsplit :
        bivarEvalZ p x₁ y₁ + bivarEvalZ q x₁ y₁ - (bivarEvalZ p x₂ y₂ + bivarEvalZ q x₂ y₂) =
          (bivarEvalZ p x₁ y₁ - bivarEvalZ p x₂ y₂) + (bivarEvalZ q x₁ y₁ - bivarEvalZ q x₂ y₂) :=
      by ring
    rw [hsplit]
    exact dvd_add hp hq
  | mul_X p i hp =>
    fin_cases i
    · simp only [Fin.zero_eta, bivarEvalZ_mul, bivarEvalZ_X0]
      have hsplit :
          bivarEvalZ p x₁ y₁ * x₁ - bivarEvalZ p x₂ y₂ * x₂ =
            (bivarEvalZ p x₁ y₁ - bivarEvalZ p x₂ y₂) * x₁ + bivarEvalZ p x₂ y₂ * (x₁ - x₂) :=
        by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)
    · simp only [Fin.mk_one, bivarEvalZ_mul, bivarEvalZ_X1]
      have hsplit :
          bivarEvalZ p x₁ y₁ * y₁ - bivarEvalZ p x₂ y₂ * y₂ =
            (bivarEvalZ p x₁ y₁ - bivarEvalZ p x₂ y₂) * y₁ + bivarEvalZ p x₂ y₂ * (y₁ - y₂) :=
        by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hy _)

/-- Over `ℤ`, if `(e : ℤ)` divides `f(x, y - a)` and `a`, then `(e : ℤ)` divides `f(x, y)`. -/
theorem dvd_bivarEvalZ_of_dvd_sub {f : MvPolynomial (Fin 2) ℕ} {x y a : ℤ} {e : ℕ}
    (h1 : (e : ℤ) ∣ bivarEvalZ f x (y - a)) (h2 : (e : ℤ) ∣ a) :
    (e : ℤ) ∣ bivarEvalZ f x y := by
  have hdiff : (e : ℤ) ∣ bivarEvalZ f x y - bivarEvalZ f x (y - a) :=
    dvd_sub_bivarEvalZ (by simp) (by simpa using h2)
  have hsum : bivarEvalZ f x y = (bivarEvalZ f x y - bivarEvalZ f x (y - a)) +
      bivarEvalZ f x (y - a) := by ring
  rw [hsum]
  exact dvd_add hdiff h1

/-- Over `ℤ`, if `(e : ℤ)` divides `f(x, y)` and `a`, then `(e : ℤ)` divides `f(x, y - a)`. -/
theorem dvd_bivarEvalZ_sub_of_dvd {f : MvPolynomial (Fin 2) ℕ} {x y a : ℤ} {e : ℕ}
    (h1 : (e : ℤ) ∣ bivarEvalZ f x y) (h2 : (e : ℤ) ∣ a) :
    (e : ℤ) ∣ bivarEvalZ f x (y - a) := by
  have hdiff : (e : ℤ) ∣ bivarEvalZ f x (y - a) - bivarEvalZ f x y :=
    dvd_sub_bivarEvalZ (by simp) (by simpa using dvd_neg.mpr h2)
  have hsum : bivarEvalZ f x (y - a) = (bivarEvalZ f x (y - a) - bivarEvalZ f x y) +
      bivarEvalZ f x y := by ring
  rw [hsum]
  exact dvd_add hdiff h1

/-- If `f` has zero constant term and is neither `X 0` nor `X 1`, then `f(f(a, b), f(a, b))` is
not prime for any positive integers `a, b`. -/
theorem not_prime_bivarEval_comp_diag {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0)
    (hX0 : f ≠ MvPolynomial.X 0) (hX1 : f ≠ MvPolynomial.X 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ Nat.Prime (bivarEval f (bivarEval f a b) (bivarEval f a b)) := by
  by_cases hf : f = 0
  · subst hf
    simp [Nat.not_prime_zero]
  · intro hp
    set t := bivarEval f a b
    have ht_pos : 0 < t := bivarEval_pos_of_ne_zero hf ha hb
    rcases (by omega : t = 1 ∨ 2 ≤ t) with ht1 | ht2
    · have hle1 : bivarEval f 1 1 ≤ t := bivarEval_mono f ha hb
      have hcomp_le : bivarEval f t t ≤ 1 := by
        rw [ht1]
        omega
      have htwo : 2 ≤ bivarEval f t t := hp.two_le
      omega
    · have ht_dvd : t ∣ bivarEval f t t := dvd_bivarEval_of_dvd hf0 (dvd_refl t) (dvd_refl t)
      have ht_lt : t < bivarEval f t t := lt_bivarEval_diag_of_two_le hf0 hf hX0 hX1 ht2
      rcases hp.eq_one_or_self_of_dvd t ht_dvd with h1 | heq <;> omega

/-- If `f` has zero constant term and `f ≠ X 0`, then `f(x, f(x, 0))` is not prime for any
`x ≥ 2`. -/
theorem not_prime_bivarEval_comp_zero {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) (hX0 : f ≠ MvPolynomial.X 0)
    {x : ℕ} (hx : 2 ≤ x) :
    ¬ Nat.Prime (bivarEval f x (bivarEval f x 0)) := by
  intro hp
  set u := bivarEval f x 0 with hu_def
  have hxu : x ∣ u := dvd_bivarEval_of_dvd hf0 (dvd_refl x) (dvd_zero x)
  have hxcomp : x ∣ bivarEval f x u := dvd_bivarEval_of_dvd hf0 (dvd_refl x) hxu
  have hcomp_eq : bivarEval f x u = x := by
    rcases hp.eq_one_or_self_of_dvd x hxcomp with hx1 | hxeq
    · omega
    · exact hxeq.symm
  have hu_le : u ≤ x := by
    rw [← hcomp_eq]
    exact bivarEval_mono f le_rfl (Nat.zero_le u)
  rcases Nat.eq_zero_or_pos u with hu0 | hupos
  · have hzero : bivarEval f x u = 0 := by
      rw [hu0, ← hu_def]
      exact hu0
    rw [hcomp_eq] at hzero
    omega
  · have hx_le_u : x ≤ u := Nat.le_of_dvd hupos hxu
    have hueq : u = x := le_antisymm hu_le hx_le_u
    have hdiag_eq : bivarEval f x x = x := by
      rwa [hueq] at hcomp_eq
    by_cases hf : f = 0
    · subst hf
      simp at hdiag_eq
      omega
    · by_cases hX1 : f = MvPolynomial.X 1
      · have hu_zero : u = 0 := by simp [u, hX1]
        omega
      · have hlt : x < bivarEval f x x := lt_bivarEval_diag_of_two_le hf0 hf hX0 hX1 hx
        omega

/-- If `f(x, y) > 0`, `f(x, y + f(a, b))` is prime, and `f(x, y) < f(x, y + f(a, b))`, then
`f(x, y)` and `f(a, b)` are coprime. -/
theorem gcd_eq_one_of_prime_shift_of_pos_of_lt {f : MvPolynomial (Fin 2) ℕ} {x y a b : ℕ}
    (hpos : 0 < bivarEval f x y)
    (hp : Nat.Prime (bivarEval f x (y + bivarEval f a b)))
    (hlt : bivarEval f x y < bivarEval f x (y + bivarEval f a b)) :
    Nat.gcd (bivarEval f x y) (bivarEval f a b) = 1 := by
  let g := Nat.gcd (bivarEval f x y) (bivarEval f a b)
  have hg_dvd : g ∣ bivarEval f x (y + bivarEval f a b) :=
    dvd_shift_of_dvd_bivarEval (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rcases hp.eq_one_or_self_of_dvd g hg_dvd with hg1 | hgeq
  · exact hg1
  · have hgle : g ≤ bivarEval f x y := Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
    omega

/-- For `y ≥ 1`, if `f(x, y + f(a, b))` is prime and `f(x, y) < f(x, y + f(a, b))`, then
`f(x, y)` and `f(a, b)` are coprime. -/
theorem gcd_eq_one_of_prime_shift_of_lt {f : MvPolynomial (Fin 2) ℕ} {x y a b : ℕ}
    (hy : 1 ≤ y)
    (hp : Nat.Prime (bivarEval f x (y + bivarEval f a b)))
    (hlt : bivarEval f x y < bivarEval f x (y + bivarEval f a b)) :
    Nat.gcd (bivarEval f x y) (bivarEval f a b) = 1 := by
  refine gcd_eq_one_of_prime_shift_of_pos_of_lt ?_ hp hlt
  by_contra hnotpos
  have hzero : bivarEval f x y = 0 := by omega
  have hshift_zero : bivarEval f x (y + bivarEval f a b) = 0 := by
    rw [bivarEval_sum_coeff] at hzero ⊢
    rw [Finset.sum_eq_zero_iff] at hzero ⊢
    intro d hd
    have hd0 : f.coeff d * x ^ d 0 * y ^ d 1 = 0 := hzero d hd
    have hy_ne : y ^ d 1 ≠ 0 := (Nat.pow_pos hy).ne'
    have hcx : f.coeff d * x ^ d 0 = 0 := by
      rcases mul_eq_zero.mp hd0 with hcx | hy0
      · exact hcx
      · exact absurd hy0 hy_ne
    rw [hcx, zero_mul]
  rw [hshift_zero] at hlt
  omega

/-- If `f(x, b + f(x, b))` is prime and `f(x, b) ≥ 2`, then `f(x, b)` is prime. -/
theorem prime_of_prime_self_shift_of_two_le {f : MvPolynomial (Fin 2) ℕ} {x b : ℕ}
    (hp : Nat.Prime (bivarEval f x (b + bivarEval f x b)))
    (h2 : 2 ≤ bivarEval f x b) :
    Nat.Prime (bivarEval f x b) := by
  have hdvd : bivarEval f x b ∣ bivarEval f x (b + bivarEval f x b) :=
    dvd_shift_of_dvd_bivarEval (dvd_refl _) (dvd_refl _)
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | heq
  · omega
  · rwa [heq]

/-- If `f` has zero constant term and `f(x + f(a, b), y + f(c, d))` is prime for positive integers
`a, b, c, d, x, y`, then `f(x, y)`, `f(a, b)`, and `f(c, d)` have three-way greatest common
divisor `1`. -/
theorem cor_m_part4_gcd_eq_one {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) {a b c d x y : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hp : Nat.Prime (bivarEval f (x + bivarEval f a b) (y + bivarEval f c d))) :
    Nat.gcd (bivarEval f x y) (Nat.gcd (bivarEval f a b) (bivarEval f c d)) = 1 := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_zero hp
  let g := Nat.gcd (bivarEval f x y) (Nat.gcd (bivarEval f a b) (bivarEval f c d))
  have hg_xy : g ∣ bivarEval f x y := Nat.gcd_dvd_left _ _
  have hg_ab : g ∣ bivarEval f a b :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg_cd : g ∣ bivarEval f c d :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hmod :
      bivarEval f (x + bivarEval f a b) (y + bivarEval f c d) ≡ bivarEval f x y [MOD g] :=
    bivarEval_shift_both_modEq f hg_ab hg_cd
  have hg_shift : g ∣ bivarEval f (x + bivarEval f a b) (y + bivarEval f c d) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hg_xy ⊢
    rwa [hmod]
  rcases hp.eq_one_or_self_of_dvd g hg_shift with hg1 | hgeq
  · exact hg1
  · have hpos_xy : 0 < bivarEval f x y := bivarEval_pos_of_ne_zero hf hx hy
    have hpos_ab : 0 < bivarEval f a b := bivarEval_pos_of_ne_zero hf ha hb
    have hpos_cd : 0 < bivarEval f c d := bivarEval_pos_of_ne_zero hf hc hd
    have hgle : g ≤ bivarEval f x y := Nat.le_of_dvd hpos_xy hg_xy
    have hlt : bivarEval f x y < bivarEval f (x + bivarEval f a b) (y + bivarEval f c d) :=
      bivarEval_strictMono_both hf0 hf hx hy (by omega) (by omega)
    omega

/-- Two-variable shift primality consequence: if `f(x + f(a, b), y + f(c, d))` is prime for
positive integers `a, b, c, d, x, y` and `f(0, 0) = 0`, then either the three inner evaluations
have greatest common divisor `1` or all three are equal and prime, and when `a = x` and `b = y`
the inputs `x, y, c, d` have greatest common divisor `1`. -/
theorem cor_m_part4 {f : MvPolynomial (Fin 2) ℕ}
    (hf0 : MvPolynomial.constantCoeff f = 0) {a b c d x y : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hp : Nat.Prime (bivarEval f (x + bivarEval f a b) (y + bivarEval f c d))) :
    (Nat.gcd (bivarEval f x y) (Nat.gcd (bivarEval f a b) (bivarEval f c d)) = 1 ∨
      (bivarEval f x y = bivarEval f a b ∧ bivarEval f a b = bivarEval f c d ∧
        Nat.Prime (bivarEval f x y))) ∧
      (a = x → b = y → Nat.gcd x (Nat.gcd y (Nat.gcd c d)) = 1) := by
  have hgcd1 := cor_m_part4_gcd_eq_one hf0 ha hb hc hd hx hy hp
  refine ⟨Or.inl hgcd1, fun hax hby ↦ ?_⟩
  let k := Nat.gcd x (Nat.gcd y (Nat.gcd c d))
  have hkx : k ∣ x := Nat.gcd_dvd_left _ _
  have hky : k ∣ y := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hkc : k ∣ c :=
    dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hkd : k ∣ d :=
    dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hk_xy : k ∣ bivarEval f x y := dvd_bivarEval_of_dvd hf0 hkx hky
  have hk_ab : k ∣ bivarEval f a b := hax ▸ hby ▸ hk_xy
  have hk_cd : k ∣ bivarEval f c d := dvd_bivarEval_of_dvd hf0 hkc hkd
  have hk_gcd : k ∣ Nat.gcd (bivarEval f x y) (Nat.gcd (bivarEval f a b) (bivarEval f c d)) :=
    Nat.dvd_gcd hk_xy (Nat.dvd_gcd hk_ab hk_cd)
  rw [hgcd1] at hk_gcd
  exact Nat.eq_one_of_dvd_one hk_gcd

end Papers.arxiv_2405_10519
