module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaliy Bondarenko, Anatoliy Petravchuk,
   Maryna Styopochkina, "Polynomial similarity of pairs of matrices", arXiv:2408.04244,
   https://arxiv.org/abs/2408.04244. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Polynomial Similarity of Pairs of Matrices

This module formalizes Sections 1–2 and the polynomial reduction at the start of Section 3
(lines 73–196) of Vitaliy Bondarenko, Anatoliy Petravchuk, and Maryna Styopochkina,
*Polynomial similarity of pairs of matrices* (`main.tex`).

## Main declarations

* **Bivariate polynomial evaluation on noncommutative algebras**:
  `Papers.arxiv_2408_04244.bivarEval`, `Papers.arxiv_2408_04244.bivarEvalAlgHom`,
  `Papers.arxiv_2408_04244.bivarEval_comp_of_commute`,
  `Papers.arxiv_2408_04244.isNilpotent_bivarEval_of_commute`,
  `Papers.arxiv_2408_04244.bivarEval_eq_zero_of_pow_eq_zero`,
  `Papers.arxiv_2408_04244.bivarEval_eq_zero_of_pow_eq_zero_of_or`.
* **Admissible polynomial pairs and local polynomial inversion**:
  `Papers.arxiv_2408_04244.IsAdmissiblePolyPair`,
  `Papers.arxiv_2408_04244.IsAdmissiblePolyPair.x_zero_x_one`,
  `Papers.arxiv_2408_04244.IsAdmissiblePolyPair.comp`,
  `Papers.arxiv_2408_04244.exists_admissiblePolyPair_aeval_sub_X_support_ge`,
  `Papers.arxiv_2408_04244.specialQuadF`, `Papers.arxiv_2408_04244.specialQuadG`,
  `Papers.arxiv_2408_04244.isAdmissiblePolyPair_specialQuad`.
* **Simultaneous similarity, $\mathcal{N}(R)$, polynomial equivalence, and polynomial similarity**:
  `Papers.arxiv_2408_04244.IsSimilarPair`, `Papers.arxiv_2408_04244.isEquivalence_isSimilarPair`,
  `Papers.arxiv_2408_04244.isSimilarPair_iff_exists_isUnit`,
  `Papers.arxiv_2408_04244.IsCommutingNilpotentPair`,
  `Papers.arxiv_2408_04244.IsPolynomiallyEquivalent`,
  `Papers.arxiv_2408_04244.isEquivalence_isPolynomiallyEquivalent`,
  `Papers.arxiv_2408_04244.IsPolynomiallySimilar`,
  `Papers.arxiv_2408_04244.isEquivalence_isPolynomiallySimilar`,
  `Papers.arxiv_2408_04244.IsQuadraticallyPolynomiallySimilar`.
* **The subset $\mathcal{N}_{23}(R)$ and Section 3 quadratic reduction**:
  `Papers.arxiv_2408_04244.IsN23Pair`,
  `Papers.arxiv_2408_04244.isQuadraticallyPolynomiallySimilar_iff_of_isN23Pair`,
  `Papers.arxiv_2408_04244.isPolynomiallySimilar_n23_iff`,
  `Papers.arxiv_2408_04244.IsN23Pair.bivarEval_specialQuad`,
  `Papers.arxiv_2408_04244.exists_counterexample_specialQuad_reduction`,
  `Papers.arxiv_2408_04244.isPolynomiallySimilar_iff_exists_specialQuad`.

## Source correspondence

* Abstract & Section 1, lines 74–158 (`\label{for 00}`, `\label{for not equal 0}`):
  `Papers.arxiv_2408_04244.IsSimilarPair`, `Papers.arxiv_2408_04244.IsCommutingNilpotentPair`,
  `Papers.arxiv_2408_04244.IsAdmissiblePolyPair`,
  `Papers.arxiv_2408_04244.IsPolynomiallyEquivalent`,
  `Papers.arxiv_2408_04244.isEquivalence_isPolynomiallyEquivalent`,
  `Papers.arxiv_2408_04244.IsPolynomiallySimilar`,
  `Papers.arxiv_2408_04244.isEquivalence_isPolynomiallySimilar`.
* Section 2, lines 169–171 (`(*)`): `Papers.arxiv_2408_04244.IsQuadraticallyPolynomiallySimilar`,
  `Papers.arxiv_2408_04244.IsN23Pair`.
* Section 3, lines 181–196 (`\label{polynomial}`):
  `Papers.arxiv_2408_04244.isQuadraticallyPolynomiallySimilar_iff_of_isN23Pair`,
  `Papers.arxiv_2408_04244.specialQuadF`, `Papers.arxiv_2408_04244.specialQuadG`,
  `Papers.arxiv_2408_04244.IsN23Pair.bivarEval_specialQuad`,
  `Papers.arxiv_2408_04244.exists_counterexample_specialQuad_reduction`,
  `Papers.arxiv_2408_04244.isPolynomiallySimilar_iff_exists_specialQuad`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2408_04244

section MvPolynomialEval

open MvPolynomial

/-! ### Bivariate polynomial evaluation on possibly noncommutative algebras -/

section Semiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Evaluate a bivariate polynomial `f : MvPolynomial (Fin 2) R` at an ordered pair `(a, b)` in a
possibly noncommutative `R`-algebra `A` by mapping each monomial `c X₀^{d 0} X₁^{d 1}` to
`c • (a ^ d 0 * b ^ d 1)`. -/
noncomputable def bivarEval (a b : A) (f : MvPolynomial (Fin 2) R) : A :=
  f.coeff.sum fun d c ↦ c • (a ^ d 0 * b ^ d 1)

/-- Definitional unfolding of `MvPolynomial.bivarEval`. -/
theorem bivarEval_def (a b : A) (f : MvPolynomial (Fin 2) R) :
    bivarEval a b f = f.coeff.sum fun d c ↦ c • (a ^ d 0 * b ^ d 1) := by rfl

@[simp, grind =]
theorem bivarEval_zero (a b : A) : bivarEval a b (0 : MvPolynomial (Fin 2) R) = 0 := by
  rw [bivarEval_def]; exact Finsupp.sum_zero_index

@[simp, grind =]
theorem bivarEval_monomial (a b : A) (d : (Fin 2) →₀ ℕ) (c : R) :
    bivarEval a b (monomial d c) = c • (a ^ d 0 * b ^ d 1) := by
  rw [bivarEval_def]; exact sum_monomial_eq (zero_smul R _)

@[simp, grind =]
theorem bivarEval_C (a b : A) (c : R) :
    bivarEval a b (C c : MvPolynomial (Fin 2) R) = algebraMap R A c := by
  rw [C_apply, bivarEval_monomial]; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem bivarEval_one (a b : A) : bivarEval a b (1 : MvPolynomial (Fin 2) R) = 1 := by
  rw [← C_1, bivarEval_C, map_one]

@[simp, grind =]
theorem bivarEval_X_zero (a b : A) : bivarEval a b (X 0 : MvPolynomial (Fin 2) R) = a := by
  rw [X, bivarEval_monomial]; simp

@[simp, grind =]
theorem bivarEval_X_one (a b : A) : bivarEval a b (X 1 : MvPolynomial (Fin 2) R) = b := by
  rw [X, bivarEval_monomial]; simp

@[simp, grind =]
theorem bivarEval_add (a b : A) (f g : MvPolynomial (Fin 2) R) :
    bivarEval a b (f + g) = bivarEval a b f + bivarEval a b g := by
  classical
  simp only [bivarEval_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ c₁ c₂ ↦ add_smul c₁ c₂ _)

@[simp, grind =]
theorem bivarEval_smul (a b : A) (r : R) (f : MvPolynomial (Fin 2) R) :
    bivarEval a b (r • f) = r • bivarEval a b f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [smul_monomial, bivarEval_monomial, bivarEval_monomial, smul_eq_mul, mul_smul]
  | add p q hp hq => rw [smul_add, bivarEval_add, bivarEval_add, hp, hq, smul_add]

@[simp, grind =]
theorem map_bivarEval (φ : A →ₐ[R] B) (a b : A) (f : MvPolynomial (Fin 2) R) :
    φ (bivarEval a b f) = bivarEval (φ a) (φ b) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c => simp
  | add p q hp hq => rw [bivarEval_add, map_add, hp, hq, bivarEval_add]

private lemma bivarEval_monomial_mul_monomial {a b : A} (h : Commute a b)
    (d₁ d₂ : (Fin 2) →₀ ℕ) (c₁ c₂ : R) :
    bivarEval a b (monomial d₁ c₁ * monomial d₂ c₂) =
      bivarEval a b (monomial d₁ c₁) * bivarEval a b (monomial d₂ c₂) := by
  rw [monomial_mul_monomial, bivarEval_monomial, bivarEval_monomial, bivarEval_monomial,
    Finsupp.coe_add, Pi.add_apply, Pi.add_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, pow_add, pow_add]
  congr 1
  calc
    a ^ d₁ 0 * a ^ d₂ 0 * (b ^ d₁ 1 * b ^ d₂ 1)
      = a ^ d₁ 0 * (a ^ d₂ 0 * b ^ d₁ 1) * b ^ d₂ 1 := by simp only [mul_assoc]
    _ = a ^ d₁ 0 * (b ^ d₁ 1 * a ^ d₂ 0) * b ^ d₂ 1 := by
      rw [((h.pow_left (d₂ 0)).pow_right (d₁ 1)).eq]
    _ = a ^ d₁ 0 * b ^ d₁ 1 * (a ^ d₂ 0 * b ^ d₂ 1) := by simp only [mul_assoc]

/-- When `a` and `b` commute, `MvPolynomial.bivarEval a b` is multiplicative. -/
theorem bivarEval_mul_of_commute {a b : A} (h : Commute a b) (f g : MvPolynomial (Fin 2) R) :
    bivarEval a b (f * g) = bivarEval a b f * bivarEval a b g := by
  induction f using MvPolynomial.induction_on' with
  | monomial d₁ c₁ =>
    induction g using MvPolynomial.induction_on' with
    | monomial d₂ c₂ => exact bivarEval_monomial_mul_monomial h d₁ d₂ c₁ c₂
    | add p q hp hq => rw [mul_add, bivarEval_add, hp, hq, bivarEval_add, mul_add]
  | add p q hp hq => rw [add_mul, bivarEval_add, hp, hq, bivarEval_add, add_mul]

/-- Bundled `R`-algebra homomorphism `MvPolynomial (Fin 2) R →ₐ[R] A` evaluating at a commuting
pair `(a, b)` in a possibly noncommutative `R`-algebra `A`. -/
noncomputable def bivarEvalAlgHom {a b : A} (h : Commute a b) :
    MvPolynomial (Fin 2) R →ₐ[R] A where
  toFun := bivarEval a b
  map_one' := bivarEval_one a b
  map_mul' := bivarEval_mul_of_commute h
  map_zero' := bivarEval_zero a b
  map_add' := bivarEval_add a b
  commutes' := bivarEval_C a b

@[simp, grind =]
theorem bivarEvalAlgHom_apply {a b : A} (h : Commute a b) (f : MvPolynomial (Fin 2) R) :
    bivarEvalAlgHom h f = bivarEval a b f := by rfl

/-- When `a` and `b` commute, `MvPolynomial.bivarEval a b` commutes with powers. -/
theorem bivarEval_pow_of_commute {a b : A} (h : Commute a b)
    (f : MvPolynomial (Fin 2) R) (k : ℕ) :
    bivarEval a b (f ^ k) = bivarEval a b f ^ k :=
  map_pow (bivarEvalAlgHom h) f k

/-- Any two bivariate polynomials evaluated at a commuting pair `(a, b)` commute with each other. -/
theorem commute_bivarEval_of_commute {a b : A} (h : Commute a b)
    (f g : MvPolynomial (Fin 2) R) :
    Commute (bivarEval a b f) (bivarEval a b g) := by
  rw [Commute, SemiconjBy, ← bivarEval_mul_of_commute h, ← bivarEval_mul_of_commute h, mul_comm]

/-- Evaluating `p` at `(bivarEval a b f, bivarEval a b g)` for commuting `a, b` agrees with
evaluating the composed polynomial `aeval ![f, g] p` at `(a, b)`. -/
theorem bivarEval_comp_of_commute {a b : A} (h : Commute a b)
    (f g p : MvPolynomial (Fin 2) R) :
    bivarEval (bivarEval a b f) (bivarEval a b g) p = bivarEval a b (aeval ![f, g] p) := by
  have hcomp : bivarEvalAlgHom (R := R) (commute_bivarEval_of_commute h f g) =
      (bivarEvalAlgHom h).comp (aeval ![f, g]) := by
    apply algHom_ext; intro i; fin_cases i <;> simp
  exact DFunLike.congr_fun hcomp p

/-- If `a ^ r = 0`, `b ^ s = 0`, and every monomial in `p` has degree at least `r` in `X 0` or at
least `s` in `X 1`, then `bivarEval a b p = 0`. -/
theorem bivarEval_eq_zero_of_pow_eq_zero_of_or {a b : A} {r s : ℕ}
    (ha : a ^ r = 0) (hb : b ^ s = 0) {p : MvPolynomial (Fin 2) R}
    (hp : ∀ d ∈ p.support, r ≤ d 0 ∨ s ≤ d 1) : bivarEval a b p = 0 := by
  rw [bivarEval_def, sum_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rcases hp d hd with hr | hs
  · rw [← Nat.add_sub_of_le hr, pow_add, ha, zero_mul, zero_mul, smul_zero]
  · rw [← Nat.add_sub_of_le hs, pow_add, hb, zero_mul, mul_zero, smul_zero]

/-- If `a ^ r = 0`, `b ^ s = 0`, and every monomial in `p` has total degree at least `r + s`, then
`bivarEval a b p = 0`. -/
theorem bivarEval_eq_zero_of_pow_eq_zero {a b : A} {r s : ℕ}
    (ha : a ^ r = 0) (hb : b ^ s = 0) {p : MvPolynomial (Fin 2) R}
    (hp : ∀ d ∈ p.support, r + s ≤ d 0 + d 1) : bivarEval a b p = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [pow_zero] at ha; exact @Subsingleton.elim _ (subsingleton_of_zero_eq_one ha.symm) _ _
  · rcases eq_or_ne s 0 with rfl | hs0
    · rw [pow_zero] at hb; exact @Subsingleton.elim _ (subsingleton_of_zero_eq_one hb.symm) _ _
    · exact bivarEval_eq_zero_of_pow_eq_zero_of_or ha hb fun d hd ↦ by have := hp d hd; omega

private lemma support_deg_ge_iff_coeff_zero {m : ℕ} {p : MvPolynomial (Fin 2) R} :
    (∀ d ∈ p.support, m ≤ d 0 + d 1) ↔ ∀ d : (Fin 2) →₀ ℕ, d 0 + d 1 < m → p.coeff d = 0 := by
  simp only [mem_support_iff, ne_eq]
  exact ⟨fun h d hd ↦ by_contra fun hc ↦ (not_le_of_gt hd) (h d hc),
    fun h d hc ↦ not_lt.mp fun hd ↦ hc (h d hd)⟩

private lemma coeff_zero_of_lt_mul {m₁ m₂ : ℕ} {p q : MvPolynomial (Fin 2) R}
    (hp : ∀ d, d 0 + d 1 < m₁ → p.coeff d = 0)
    (hq : ∀ d, d 0 + d 1 < m₂ → q.coeff d = 0) :
    ∀ d, d 0 + d 1 < m₁ + m₂ → (p * q).coeff d = 0 := by
  intro d hd; rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 0 + x.1 1 < m₁
  · rw [hp x.1 h1, zero_mul]
  · have h2 : x.2 0 + x.2 1 < m₂ := by
      have h0 : x.1 0 + x.2 0 = d 0 := by rw [← Finsupp.add_apply, hx]
      have h1' : x.1 1 + x.2 1 = d 1 := by rw [← Finsupp.add_apply, hx]
      omega
    rw [hq x.2 h2, mul_zero]

private lemma coeff_zero_of_lt_pow {m : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : ∀ d, d 0 + d 1 < m → p.coeff d = 0) :
    ∀ (k : ℕ) (d : (Fin 2) →₀ ℕ), d 0 + d 1 < k * m → (p ^ k).coeff d = 0
  | 0, _, hd => by omega
  | k + 1, d, hd => by
    rw [pow_succ]; rw [Nat.succ_mul] at hd
    exact coeff_zero_of_lt_mul (coeff_zero_of_lt_pow hp k) hp d hd

/-- Evaluating a bivariate polynomial with zero constant term at a commuting pair of nilpotent
elements yields a nilpotent element. -/
theorem isNilpotent_bivarEval_of_commute {a b : A} (h : Commute a b)
    (ha : IsNilpotent a) (hb : IsNilpotent b) {f : MvPolynomial (Fin 2) R}
    (hf : eval 0 f = 0) : IsNilpotent (bivarEval a b f) := by
  obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb
  refine ⟨r + s, ?_⟩
  rw [← bivarEval_pow_of_commute h]
  refine bivarEval_eq_zero_of_pow_eq_zero hr hs (support_deg_ge_iff_coeff_zero.mpr ?_)
  have hf1 : ∀ d : (Fin 2) →₀ ℕ, d 0 + d 1 < 1 → f.coeff d = 0 := fun d hd ↦ by
    have hd0 : d = 0 := by ext i; fin_cases i <;> simp <;> omega
    rw [hd0, ← constantCoeff_eq, ← eval_zero, hf]
  exact fun d hd ↦ coeff_zero_of_lt_pow hf1 (r + s) d (by simpa using hd)

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

@[simp, grind =]
theorem bivarEval_neg (a b : A) (f : MvPolynomial (Fin 2) R) :
    bivarEval a b (-f) = -bivarEval a b f :=
  eq_neg_of_add_eq_zero_left (by rw [← bivarEval_add, neg_add_cancel, bivarEval_zero])

@[simp, grind =]
theorem bivarEval_sub (a b : A) (f g : MvPolynomial (Fin 2) R) :
    bivarEval a b (f - g) = bivarEval a b f - bivarEval a b g := by
  rw [sub_eq_add_neg, bivarEval_add, bivarEval_neg, sub_eq_add_neg]

end Ring

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

@[simp, grind =]
theorem bivarEval_eq_aeval (a b : A) (f : MvPolynomial (Fin 2) R) :
    bivarEval a b f = aeval ![a, b] f := by
  rw [← bivarEvalAlgHom_apply (Commute.all a b)]
  refine DFunLike.congr_fun ?_ f
  apply algHom_ext; intro i; fin_cases i <;> simp

end CommSemiring

/-! ### Admissible polynomial pairs and local polynomial inversion -/

section Admissible

/-- A pair `(f, g)` of bivariate polynomials over a field `K` is *admissible* if `f(0, 0) = 0`,
`g(0, 0) = 0`, and the Jacobian matrix of `(f, g)` at `(0, 0)` has nonzero determinant
(equations `\label{for 00}` and `\label{for not equal 0}`). -/
def IsAdmissiblePolyPair {K : Type*} [Field K] (f g : MvPolynomial (Fin 2) K) : Prop :=
  eval 0 f = 0 ∧ eval 0 g = 0 ∧ (TauCeti.jacobiMatrixAt ![f, g] 0).det ≠ 0

/-- Definitional unfolding of `MvPolynomial.IsAdmissiblePolyPair`. -/
theorem isAdmissiblePolyPair_def {K : Type*} [Field K] (f g : MvPolynomial (Fin 2) K) :
    IsAdmissiblePolyPair f g ↔
      eval 0 f = 0 ∧ eval 0 g = 0 ∧ (TauCeti.jacobiMatrixAt ![f, g] 0).det ≠ 0 := by rfl

@[simp, grind =]
theorem isAdmissiblePolyPair_iff {K : Type*} [Field K] (f g : MvPolynomial (Fin 2) K) :
    IsAdmissiblePolyPair f g ↔
      eval 0 f = 0 ∧ eval 0 g = 0 ∧ (TauCeti.jacobiMatrixAt ![f, g] 0).det ≠ 0 := by rfl

private lemma eval_zero_aeval_of_eval_zero {R : Type*} [CommSemiring R]
    {F : Fin 2 → MvPolynomial (Fin 2) R} (hF : ∀ j, eval 0 (F j) = 0)
    (p : MvPolynomial (Fin 2) R) : eval 0 (aeval F p) = eval 0 p := by
  have heq : (aeval (0 : Fin 2 → R)).comp (aeval F) = aeval (0 : Fin 2 → R) := by
    apply algHom_ext; intro j; simpa using hF j
  simpa using DFunLike.congr_fun heq p

private lemma jacobiMatrixAt_zero_comp {R : Type*} [CommSemiring R]
    {F : Fin 2 → MvPolynomial (Fin 2) R} (hF : ∀ j, eval 0 (F j) = 0)
    (G : Fin 2 → MvPolynomial (Fin 2) R) :
    TauCeti.jacobiMatrixAt (fun i ↦ aeval F (G i)) 0 =
      TauCeti.jacobiMatrixAt G 0 * TauCeti.jacobiMatrixAt F 0 := by
  have hmulVec : ∀ w : Fin 2 → R,
      TauCeti.jacobiMatrixAt (fun i ↦ aeval F (G i)) 0 *ᵥ w =
        (TauCeti.jacobiMatrixAt G 0 * TauCeti.jacobiMatrixAt F 0) *ᵥ w := fun w ↦ by
    ext i
    rw [← Matrix.mulVec_mulVec,
      TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval (fun k ↦ aeval F (G k)) 0 w i,
      TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval G 0 (TauCeti.jacobiMatrixAt F 0 *ᵥ w) i]
    congr 1
    have hhom :
        (aeval (fun j : Fin 2 ↦
            TrivSqZeroExt.inl (0 : R) + TrivSqZeroExt.inr (w j))).comp (aeval F) =
          aeval (fun k : Fin 2 ↦
            TrivSqZeroExt.inl (0 : R) +
              TrivSqZeroExt.inr ((TauCeti.jacobiMatrixAt F 0 *ᵥ w) k)) := by
      apply algHom_ext; intro k
      simp only [AlgHom.comp_apply, aeval_X]
      have hainl := aeval_inl_add_inr (F k) (0 : Fin 2 → R) w
      simp only [Pi.zero_apply] at hainl
      rw [hainl, hF k]
      congr 2; simp [Matrix.mulVec, dotProduct, mul_comm]
    exact DFunLike.congr_fun hhom (G i)
  ext i j
  have hj := congr_fun (hmulVec (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hj

/-- The identity polynomial pair `(X 0, X 1)` is admissible over every field `K`. -/
theorem IsAdmissiblePolyPair.x_zero_x_one {K : Type*} [Field K] :
    IsAdmissiblePolyPair (X 0 : MvPolynomial (Fin 2) K) (X 1) := by
  refine ⟨by simp, by simp, ?_⟩
  have hJ : TauCeti.jacobiMatrixAt ![X 0, (X 1 : MvPolynomial (Fin 2) K)] 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.jacobiMatrixAt_apply, pderiv_X]
  rw [hJ, Matrix.det_one]; exact one_ne_zero

/-- Admissible polynomial pairs are closed under composition. -/
theorem IsAdmissiblePolyPair.comp {K : Type*} [Field K]
    {f₁ g₁ f₂ g₂ : MvPolynomial (Fin 2) K}
    (h₁ : IsAdmissiblePolyPair f₁ g₁) (h₂ : IsAdmissiblePolyPair f₂ g₂) :
    IsAdmissiblePolyPair (aeval ![f₁, g₁] f₂) (aeval ![f₁, g₁] g₂) := by
  have hF0 : ∀ j : Fin 2, eval 0 (![f₁, g₁] j) = 0 := fun j ↦ by
    fin_cases j
    · exact h₁.1
    · exact h₁.2.1
  refine ⟨(eval_zero_aeval_of_eval_zero hF0 f₂).trans h₂.1,
    (eval_zero_aeval_of_eval_zero hF0 g₂).trans h₂.2.1, ?_⟩
  have hvec : ![aeval ![f₁, g₁] f₂, aeval ![f₁, g₁] g₂] =
      fun i ↦ aeval ![f₁, g₁] (![f₂, g₂] i) := by funext i; fin_cases i <;> rfl
  rw [hvec, jacobiMatrixAt_zero_comp hF0 ![f₂, g₂], Matrix.det_mul]
  exact mul_ne_zero h₂.2.2 h₁.2.2

section LocalInversion

private def HasMinDeg {R : Type*} [CommRing R] (m : ℕ) (p : MvPolynomial (Fin 2) R) : Prop :=
  ∀ d : (Fin 2) →₀ ℕ, d 0 + d 1 < m → p.coeff d = 0

private lemma hasMinDeg_zero {R : Type*} [CommRing R] (m : ℕ) :
    HasMinDeg m (0 : MvPolynomial (Fin 2) R) := fun _ _ ↦ by simp

private lemma hasMinDeg_mono {R : Type*} [CommRing R] {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {p : MvPolynomial (Fin 2) R} (hp : HasMinDeg m₂ p) : HasMinDeg m₁ p :=
  fun d hd ↦ hp d (lt_of_lt_of_le hd hle)

private lemma hasMinDeg_add {R : Type*} [CommRing R] {m : ℕ} {p q : MvPolynomial (Fin 2) R}
    (hp : HasMinDeg m p) (hq : HasMinDeg m q) : HasMinDeg m (p + q) :=
  fun d hd ↦ by simp [hp d hd, hq d hd]

private lemma hasMinDeg_neg {R : Type*} [CommRing R] {m : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : HasMinDeg m p) : HasMinDeg m (-p) := fun d hd ↦ by simp [hp d hd]

private lemma hasMinDeg_smul {R : Type*} [CommRing R] {m : ℕ} (c : R)
    {p : MvPolynomial (Fin 2) R} (hp : HasMinDeg m p) : HasMinDeg m (c • p) :=
  fun d hd ↦ by simp [hp d hd]

private lemma hasMinDeg_X {R : Type*} [CommRing R] (i : Fin 2) :
    HasMinDeg 1 (X i : MvPolynomial (Fin 2) R) := fun d hd ↦ by
  have hd0 : d = 0 := by ext j; fin_cases j <;> simp <;> omega
  rw [hd0, coeff_zero_X]

private lemma eval_zero_pderiv_eq_coeff_single {R : Type*} [CommSemiring R]
    (i : Fin 2) (p : MvPolynomial (Fin 2) R) :
    eval 0 (pderiv i p) = p.coeff (Finsupp.single i 1) := by
  simp [eval_zero, constantCoeff_eq, coeff_pderiv]

private lemma hasMinDeg_two_iff {R : Type*} [CommRing R] {p : MvPolynomial (Fin 2) R} :
    HasMinDeg 2 p ↔ eval 0 p = 0 ∧ ∀ j : Fin 2, eval 0 (pderiv j p) = 0 := by
  refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨h0, hj⟩ d hd ↦ ?_⟩
  · rw [eval_zero, constantCoeff_eq]; exact h 0 (by simp)
  · rw [eval_zero_pderiv_eq_coeff_single]; fin_cases j <;> exact h _ (by simp)
  · rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
    · rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1
      · have heq : d = 0 := by ext i; fin_cases i <;> simp [hd0, hd1]
        rwa [heq, ← constantCoeff_eq, ← eval_zero]
      · have hd1' : d 1 = 1 := by omega
        have heq : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [hd0, hd1']
        rw [heq, ← eval_zero_pderiv_eq_coeff_single]; exact hj 1
    · have hd0' : d 0 = 1 := by omega
      have hd1' : d 1 = 0 := by omega
      have heq : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [hd0', hd1']
      rw [heq, ← eval_zero_pderiv_eq_coeff_single]; exact hj 0

private lemma hasMinDeg_aeval_of_hasMinDeg_one {R : Type*} [CommRing R] {m : ℕ}
    {U : Fin 2 → MvPolynomial (Fin 2) R} (hU : ∀ i, HasMinDeg 1 (U i))
    {h : MvPolynomial (Fin 2) R} (hh : HasMinDeg m h) : HasMinDeg m (aeval U h) := by
  have huEq : U = ![U 0, U 1] := by funext i; fin_cases i <;> rfl
  rw [huEq, ← bivarEval_eq_aeval, bivarEval_def, sum_def]
  intro d hd; rw [coeff_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hle : m ≤ e 0 + e 1 := support_deg_ge_iff_coeff_zero.mpr hh e he
  have hmul : HasMinDeg (e 0 * 1 + e 1 * 1) (U 0 ^ e 0 * U 1 ^ e 1) :=
    coeff_zero_of_lt_mul (coeff_zero_of_lt_pow (hU 0) (e 0))
      (coeff_zero_of_lt_pow (hU 1) (e 1))
  exact hasMinDeg_smul _ (hasMinDeg_mono (by omega) hmul) d (lt_of_lt_of_le hd hle)

private lemma hasMinDeg_add_pow_sub_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (i : Fin 2) {r : MvPolynomial (Fin 2) R} (hr : HasMinDeg m r) :
    ∀ a : ℕ, HasMinDeg m ((X i + r) ^ a - X i ^ a)
  | 0 => by simpa using hasMinDeg_zero m
  | a + 1 => by
    have hxir : HasMinDeg 1 (X i + r) := hasMinDeg_add (hasMinDeg_X i) (hasMinDeg_mono hm hr)
    have hid : (X i + r) ^ (a + 1) - X i ^ (a + 1) =
        ((X i + r) ^ a - X i ^ a) * (X i + r) + X i ^ a * r := by ring
    rw [hid]
    refine hasMinDeg_add (hasMinDeg_mono (by omega)
      (coeff_zero_of_lt_mul (hasMinDeg_add_pow_sub_X_pow hm i hr a) hxir)) ?_
    refine hasMinDeg_mono (m₂ := a * 1 + m) (by omega) ?_
    exact coeff_zero_of_lt_mul (coeff_zero_of_lt_pow (hasMinDeg_X i) a) hr

private lemma hasMinDeg_succ_add_pow_sub_X_pow_of_two_le {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (i : Fin 2) {r : MvPolynomial (Fin 2) R} (hr : HasMinDeg m r)
    {a : ℕ} (ha : 2 ≤ a) : HasMinDeg (m + 1) ((X i + r) ^ a - X i ^ a) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  have hxir : HasMinDeg 1 (X i + r) := hasMinDeg_add (hasMinDeg_X i) (hasMinDeg_mono hm hr)
  have hid : (X i + r) ^ (k + 2) - X i ^ (k + 2) =
      ((X i + r) ^ (k + 1) - X i ^ (k + 1)) * (X i + r) + X i ^ (k + 1) * r := by ring
  rw [hid]
  refine hasMinDeg_add (coeff_zero_of_lt_mul (hasMinDeg_add_pow_sub_X_pow hm i hr (k + 1)) hxir) ?_
  refine hasMinDeg_mono (m₂ := (k + 1) * 1 + m) (by omega) ?_
  exact coeff_zero_of_lt_mul (coeff_zero_of_lt_pow (hasMinDeg_X i) (k + 1)) hr

private lemma hasMinDeg_succ_aeval_add_sub {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    {r : Fin 2 → MvPolynomial (Fin 2) R} (hr : ∀ i, HasMinDeg m (r i))
    {h : MvPolynomial (Fin 2) R} (hh : HasMinDeg 2 h) :
    HasMinDeg (m + 1) (aeval (fun i ↦ X i + r i) h - h) := by
  have hdecomp : aeval (fun i ↦ X i + r i) h - h =
      ∑ e ∈ h.support, h.coeff e •
        (((X 0 + r 0) ^ e 0 * (X 1 + r 1) ^ e 1) - (X 0 ^ e 0 * X 1 ^ e 1)) := by
    have h1 : aeval (fun i : Fin 2 ↦ X i + r i) h = bivarEval (X 0 + r 0) (X 1 + r 1) h := by
      rw [bivarEval_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
    have h2 : h = bivarEval (X 0 : MvPolynomial (Fin 2) R) (X 1) h := by
      rw [bivarEval_eq_aeval]
      have hx : (![X 0, (X 1 : MvPolynomial (Fin 2) R)] : Fin 2 → MvPolynomial (Fin 2) R) = X := by
        funext i; fin_cases i <;> rfl
      rw [hx, aeval_X_left_apply]
    conv_lhs => rw [h1]; rhs; rw [h2]
    rw [bivarEval_def, sum_def, bivarEval_def, sum_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  rw [hdecomp]; intro d hd; rw [coeff_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have he2 : 2 ≤ e 0 + e 1 := support_deg_ge_iff_coeff_zero.mpr hh e he
  have hterm : HasMinDeg (m + 1)
      (((X 0 + r 0) ^ e 0 * (X 1 + r 1) ^ e 1) - (X 0 ^ e 0 * X 1 ^ e 1)) := by
    rcases Nat.eq_zero_or_pos (e 0) with he0 | he0
    · simpa [he0] using hasMinDeg_succ_add_pow_sub_X_pow_of_two_le hm 1 (hr 1) (by omega)
    · rcases Nat.eq_zero_or_pos (e 1) with he1 | he1
      · simpa [he1] using hasMinDeg_succ_add_pow_sub_X_pow_of_two_le hm 0 (hr 0) (by omega)
      · have hid : (X 0 + r 0) ^ e 0 * (X 1 + r 1) ^ e 1 - X 0 ^ e 0 * X 1 ^ e 1 =
            ((X 0 + r 0) ^ e 0 - X 0 ^ e 0) * (X 1 + r 1) ^ e 1 +
              X 0 ^ e 0 * ((X 1 + r 1) ^ e 1 - X 1 ^ e 1) := by ring
        rw [hid]
        have hx1s : HasMinDeg 1 (X 1 + r 1) :=
          hasMinDeg_add (hasMinDeg_X 1) (hasMinDeg_mono hm (hr 1))
        refine hasMinDeg_add ?_ ?_
        · refine hasMinDeg_mono (m₂ := m + e 1 * 1) (by omega) ?_
          exact coeff_zero_of_lt_mul (hasMinDeg_add_pow_sub_X_pow hm 0 (hr 0) (e 0))
            (coeff_zero_of_lt_pow hx1s (e 1))
        · refine hasMinDeg_mono (m₂ := e 0 * 1 + m) (by omega) ?_
          exact coeff_zero_of_lt_mul (coeff_zero_of_lt_pow (hasMinDeg_X 0) (e 0))
            (hasMinDeg_add_pow_sub_X_pow hm 1 (hr 1) (e 1))
  exact hasMinDeg_smul (h.coeff e) hterm d hd

private noncomputable def invIter {R : Type*} [CommRing R]
    (H : Fin 2 → MvPolynomial (Fin 2) R) : ℕ → Fin 2 → MvPolynomial (Fin 2) R
  | 0 => X
  | k + 1 => fun i ↦ X i + aeval (invIter H k) (H i)

private lemma invIter_spec {R : Type*} [CommRing R] {F : Fin 2 → MvPolynomial (Fin 2) R}
    (hH : ∀ i, HasMinDeg 2 (X i - F i)) :
    ∀ k : ℕ,
      (∀ i, HasMinDeg 2 (invIter (fun j ↦ X j - F j) k i - X i)) ∧
      (∀ i, HasMinDeg (k + 2) (aeval F (invIter (fun j ↦ X j - F j) k i) - X i))
  | 0 => ⟨fun i ↦ by simpa [invIter] using hasMinDeg_zero 2, fun i ↦ by
      have heq : aeval F (invIter (fun j ↦ X j - F j) 0 i) - X i = -(X i - F i) := by
        simp only [invIter, aeval_X]; ring
      rw [heq]; exact hasMinDeg_neg (hH i)⟩
  | k + 1 => by
    obtain ⟨hU2, hRk⟩ := invIter_spec hH k
    set H : Fin 2 → MvPolynomial (Fin 2) R := fun j ↦ X j - F j
    set U := invIter H k
    have hU1 : ∀ i, HasMinDeg 1 (U i) := fun i ↦ by
      have hid : U i = X i + (U i - X i) := by ring
      rw [hid]; exact hasMinDeg_add (hasMinDeg_X i) (hasMinDeg_mono (by omega) (hU2 i))
    have hcomp_eq : (aeval F).comp (aeval U) = aeval (fun j ↦ X j + (aeval F (U j) - X j)) := by
      apply algHom_ext; intro j; simp
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hid : invIter H (k + 1) i - X i = aeval U (H i) := by simp [invIter, U]
      rw [hid]; exact hasMinDeg_aeval_of_hasMinDeg_one hU1 (hH i)
    · have hid : aeval F (invIter H (k + 1) i) - X i =
          aeval (fun j ↦ X j + (aeval F (U j) - X j)) (H i) - H i := by
        change aeval F (X i + aeval U (H i)) - X i = _
        rw [map_add, aeval_X, ← AlgHom.comp_apply, hcomp_eq]; dsimp only [H]; ring
      rw [hid]
      exact hasMinDeg_mono (by omega) (hasMinDeg_succ_aeval_add_sub (by omega) hRk (hH i))

private noncomputable def linPolyMap {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) : Fin 2 → MvPolynomial (Fin 2) K :=
  fun i ↦ ∑ j : Fin 2, A i j • X j

private lemma eval_zero_linPolyMap {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : eval 0 (linPolyMap A i) = 0 := by
  simp [linPolyMap]

private lemma jacobiMatrixAt_zero_linPolyMap {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) : TauCeti.jacobiMatrixAt (linPolyMap A) 0 = A := by
  ext i k
  fin_cases k <;> simp [linPolyMap, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply, pderiv_X]

/-- **Formal local polynomial inversion modulo high-degree terms.** Given an admissible bivariate
polynomial pair `(f, g)` over a field `K` and any bound `M : ℕ`, there exists an admissible
polynomial pair `(u, v)` such that `u(f, g) - X 0` and `v(f, g) - X 1` contain only monomials of
total degree at least `M`. -/
theorem exists_admissiblePolyPair_aeval_sub_X_support_ge {K : Type*} [Field K]
    {f g : MvPolynomial (Fin 2) K} (hfg : IsAdmissiblePolyPair f g) (M : ℕ) :
    ∃ u v : MvPolynomial (Fin 2) K,
      IsAdmissiblePolyPair u v ∧
        (∀ d ∈ (aeval ![f, g] u - X 0).support, M ≤ d 0 + d 1) ∧
        (∀ d ∈ (aeval ![f, g] v - X 1).support, M ≤ d 0 + d 1) := by
  set L := TauCeti.jacobiMatrixAt ![f, g] 0
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hfg.2.2
  have hLinv_det : L⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hfg.2.2
  have hF0 : ∀ j : Fin 2, eval 0 (![f, g] j) = 0 := fun j ↦ by
    fin_cases j
    · exact hfg.1
    · exact hfg.2.1
  set Ftilde : Fin 2 → MvPolynomial (Fin 2) K := fun i ↦ aeval ![f, g] (linPolyMap L⁻¹ i)
  have hFtilde0 : ∀ i : Fin 2, eval 0 (Ftilde i) = 0 := fun i ↦
    (eval_zero_aeval_of_eval_zero hF0 (linPolyMap L⁻¹ i)).trans (eval_zero_linPolyMap L⁻¹ i)
  have hJFtilde : TauCeti.jacobiMatrixAt Ftilde 0 = 1 := by
    rw [jacobiMatrixAt_zero_comp hF0 (linPolyMap L⁻¹), jacobiMatrixAt_zero_linPolyMap,
      Matrix.nonsing_inv_mul _ hL_unit]
  have hH_min : ∀ i : Fin 2, HasMinDeg 2 (X i - Ftilde i) := fun i ↦ by
    rw [hasMinDeg_two_iff]
    refine ⟨by rw [map_sub, eval_X, Pi.zero_apply, hFtilde0 i, sub_zero], fun j ↦ ?_⟩
    have hij := congr_fun (congr_fun hJFtilde i) j
    rw [TauCeti.jacobiMatrixAt_apply] at hij; rw [map_sub, map_sub, hij]
    fin_cases i <;> fin_cases j <;> dsimp <;> simp [pderiv_X]
  obtain ⟨hU2, hRM⟩ := invIter_spec hH_min M
  set U := invIter (fun j ↦ X j - Ftilde j) M
  have hU_adm : IsAdmissiblePolyPair (U 0) (U 1) := by
    have hU0 : ∀ i : Fin 2, eval 0 (U i) = 0 := fun i ↦ by
      have h0 := (hasMinDeg_two_iff.mp (hU2 i)).1
      rwa [map_sub, eval_X, Pi.zero_apply, sub_zero] at h0
    have hJU : TauCeti.jacobiMatrixAt ![U 0, U 1] 0 = 1 := by
      ext i j
      have hij := (hasMinDeg_two_iff.mp (hU2 i)).2 j
      rw [map_sub, map_sub, sub_eq_zero] at hij
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
        rw [TauCeti.jacobiMatrixAt_apply] <;> dsimp <;> rw [hij] <;> simp [pderiv_X]
    refine ⟨hU0 0, hU0 1, ?_⟩
    rw [hJU, Matrix.det_one]; exact one_ne_zero
  have hLinv_adm : IsAdmissiblePolyPair (linPolyMap L⁻¹ 0) (linPolyMap L⁻¹ 1) := by
    refine ⟨eval_zero_linPolyMap L⁻¹ 0, eval_zero_linPolyMap L⁻¹ 1, ?_⟩
    have hvec : ![linPolyMap L⁻¹ 0, linPolyMap L⁻¹ 1] = linPolyMap L⁻¹ := by
      funext i; fin_cases i <;> rfl
    rw [hvec, jacobiMatrixAt_zero_linPolyMap]; exact hLinv_det
  have hcomp :
      (aeval ![f, g]).comp (aeval ![linPolyMap L⁻¹ 0, linPolyMap L⁻¹ 1]) = aeval Ftilde := by
    apply algHom_ext; intro i; fin_cases i <;> simp [Ftilde]
  refine ⟨aeval ![linPolyMap L⁻¹ 0, linPolyMap L⁻¹ 1] (U 0),
    aeval ![linPolyMap L⁻¹ 0, linPolyMap L⁻¹ 1] (U 1), hLinv_adm.comp hU_adm, ?_, ?_⟩
  · rw [← AlgHom.comp_apply, hcomp]
    exact support_deg_ge_iff_coeff_zero.mpr (hasMinDeg_mono (by omega) (hRM 0))
  · rw [← AlgHom.comp_apply, hcomp]
    exact support_deg_ge_iff_coeff_zero.mpr (hasMinDeg_mono (by omega) (hRM 1))

end LocalInversion

end Admissible

/-! ### Special quadratic polynomials of Section 3 (`\label{polynomial}`) -/

section SpecialQuad

/-- The first quadratic polynomial $f(x, y) = \alpha x + \alpha_1 y^2 + \alpha_2 x y$ from
equation `\label{polynomial}` (Section 3, line 189). -/
noncomputable def specialQuadF {K : Type*} [CommSemiring K] (α α₁ α₂ : K) :
    MvPolynomial (Fin 2) K :=
  α • X 0 + α₁ • X 1 ^ 2 + α₂ • (X 0 * X 1)

/-- Definitional unfolding of `MvPolynomial.specialQuadF`. -/
theorem specialQuadF_def {K : Type*} [CommSemiring K] (α α₁ α₂ : K) :
    specialQuadF α α₁ α₂ = α • X 0 + α₁ • X 1 ^ 2 + α₂ • (X 0 * X 1) := by rfl

/-- The second quadratic polynomial $g(x, y) = \gamma x + \beta y + \beta_1 y^2 + \beta_2 x y$ from
equation `\label{polynomial}` (Section 3, line 190). -/
noncomputable def specialQuadG {K : Type*} [CommSemiring K] (γ β β₁ β₂ : K) :
    MvPolynomial (Fin 2) K :=
  γ • X 0 + β • X 1 + β₁ • X 1 ^ 2 + β₂ • (X 0 * X 1)

/-- Definitional unfolding of `MvPolynomial.specialQuadG`. -/
theorem specialQuadG_def {K : Type*} [CommSemiring K] (γ β β₁ β₂ : K) :
    specialQuadG γ β β₁ β₂ = γ • X 0 + β • X 1 + β₁ • X 1 ^ 2 + β₂ • (X 0 * X 1) := by rfl

@[simp, grind =]
theorem bivarEval_specialQuadF {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (a b : A) (α α₁ α₂ : K) :
    bivarEval a b (specialQuadF α α₁ α₂) = α • a + α₁ • b ^ 2 + α₂ • (a * b) := by
  have hx12 : (X 1 : MvPolynomial (Fin 2) K) ^ 2 = monomial (Finsupp.single 1 2) 1 :=
    X_pow_eq_monomial
  have hx01 : (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [specialQuadF_def, hx12, hx01]; simp

@[simp, grind =]
theorem bivarEval_specialQuadG {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (a b : A) (γ β β₁ β₂ : K) :
    bivarEval a b (specialQuadG γ β β₁ β₂) = γ • a + β • b + β₁ • b ^ 2 + β₂ • (a * b) := by
  have hx12 : (X 1 : MvPolynomial (Fin 2) K) ^ 2 = monomial (Finsupp.single 1 2) 1 :=
    X_pow_eq_monomial
  have hx01 : (X 0 * X 1 : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [specialQuadG_def, hx12, hx01]; simp

/-- Whenever `α ≠ 0` and `β ≠ 0`, `(specialQuadF α α₁ α₂, specialQuadG γ β β₁ β₂)` is an
admissible polynomial pair with Jacobian determinant `α * β` at `(0, 0)`. -/
theorem isAdmissiblePolyPair_specialQuad {K : Type*} [Field K]
    {α β α₁ α₂ γ β₁ β₂ : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsAdmissiblePolyPair (specialQuadF α α₁ α₂) (specialQuadG γ β β₁ β₂) := by
  refine ⟨by simp [specialQuadF_def], by simp [specialQuadG_def], ?_⟩
  rw [Matrix.det_fin_two]
  simp only [TauCeti.jacobiMatrixAt_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h00 : eval 0 (pderiv 0 (specialQuadF α α₁ α₂)) = α := by
    simp [specialQuadF_def, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz]
  have h01 : eval 0 (pderiv 1 (specialQuadF α α₁ α₂)) = 0 := by
    simp [specialQuadF_def, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz]
  have h11 : eval 0 (pderiv 1 (specialQuadG γ β β₁ β₂)) = β := by
    simp [specialQuadG_def, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz]
  rw [h00, h01, h11, zero_mul, sub_zero]
  exact mul_ne_zero hα hβ

end SpecialQuad

end MvPolynomialEval

section MatrixPolySim

open Matrix

/-! ### Simultaneous matrix similarity, $\mathcal{N}(R)$, and polynomial similarity -/

section Semiring

variable {m n R S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Semiring R] [Semiring S]

private def conjRingEquiv (X : (Matrix n n R)ˣ) : Matrix n n R ≃+* Matrix n n R where
  toFun M := ↑X⁻¹ * M * ↑X
  invFun M := ↑X * M * ↑X⁻¹
  left_inv M := by simp [mul_assoc]
  right_inv M := by simp [mul_assoc]
  map_mul' M N := by simp [mul_assoc]
  map_add' M N := by simp [mul_add, add_mul]

/-- Two pairs of square matrices `P₁ = (A₁, B₁)` and `P₂ = (A₂, B₂)` over `R` are *similar* if
there exists an invertible matrix `X : (Matrix n n R)ˣ` such that `A₂ = X⁻¹ A₁ X` and
`B₂ = X⁻¹ B₁ X`. -/
def IsSimilarPair (P₁ P₂ : Matrix n n R × Matrix n n R) : Prop :=
  ∃ X : (Matrix n n R)ˣ,
    P₂.1 = (↑(X⁻¹) : Matrix n n R) * P₁.1 * (X : Matrix n n R) ∧
      P₂.2 = (↑(X⁻¹) : Matrix n n R) * P₁.2 * (X : Matrix n n R)

/-- Definitional unfolding of `Matrix.IsSimilarPair`. -/
theorem isSimilarPair_def (P₁ P₂ : Matrix n n R × Matrix n n R) :
    IsSimilarPair P₁ P₂ ↔
      ∃ X : (Matrix n n R)ˣ,
        P₂.1 = (↑(X⁻¹) : Matrix n n R) * P₁.1 * (X : Matrix n n R) ∧
          P₂.2 = (↑(X⁻¹) : Matrix n n R) * P₁.2 * (X : Matrix n n R) := by rfl

/-- Simultaneous matrix similarity is reflexive. -/
@[refl]
theorem IsSimilarPair.refl (P : Matrix n n R × Matrix n n R) : IsSimilarPair P P :=
  ⟨1, by simp, by simp⟩

/-- Simultaneous matrix similarity is symmetric. -/
@[symm]
theorem IsSimilarPair.symm {P₁ P₂ : Matrix n n R × Matrix n n R}
    (h : IsSimilarPair P₁ P₂) : IsSimilarPair P₂ P₁ := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X⁻¹, by simp [h1, mul_assoc], by simp [h2, mul_assoc]⟩

/-- Simultaneous matrix similarity is transitive. -/
theorem IsSimilarPair.trans {P₁ P₂ P₃ : Matrix n n R × Matrix n n R}
    (h₁₂ : IsSimilarPair P₁ P₂) (h₂₃ : IsSimilarPair P₂ P₃) : IsSimilarPair P₁ P₃ := by
  obtain ⟨X, hx1, hx2⟩ := h₁₂; obtain ⟨Y, hy1, hy2⟩ := h₂₃
  refine ⟨X * Y, ?_, ?_⟩
  · rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, hy1, hx1]; simp [mul_assoc]
  · rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, hy2, hx2]; simp [mul_assoc]

/-- Simultaneous matrix similarity is an equivalence relation on pairs of `n × n` matrices. -/
theorem isEquivalence_isSimilarPair : Equivalence (IsSimilarPair (n := n) (R := R)) :=
  ⟨IsSimilarPair.refl, IsSimilarPair.symm, IsSimilarPair.trans⟩

private lemma isSimilarPair_map_ringHom_aux {A B : Type*} [Semiring A] [Semiring B]
    (ψ : A →+* B) {a₁ b₁ a₂ b₂ : A} {X : Aˣ}
    (h1 : a₂ = (↑(X⁻¹) : A) * a₁ * (X : A)) (h2 : b₂ = (↑(X⁻¹) : A) * b₁ * (X : A)) :
    ∃ Y : Bˣ, ψ a₂ = (↑(Y⁻¹) : B) * ψ a₁ * (Y : B) ∧ ψ b₂ = (↑(Y⁻¹) : B) * ψ b₁ * (Y : B) :=
  ⟨Units.map ψ.toMonoidHom X, by rw [h1, map_mul, map_mul]; rfl,
    by rw [h2, map_mul, map_mul]; rfl⟩

/-- Entrywise application of a ring homomorphism preserves `Matrix.IsSimilarPair`. -/
theorem IsSimilarPair.map_ringHom (φ : R →+* S) {P₁ P₂ : Matrix n n R × Matrix n n R}
    (h : IsSimilarPair P₁ P₂) :
    IsSimilarPair (φ.mapMatrix P₁.1, φ.mapMatrix P₁.2)
      (φ.mapMatrix P₂.1, φ.mapMatrix P₂.2) :=
  let ⟨_, h1, h2⟩ := h
  isSimilarPair_map_ringHom_aux (φ.mapMatrix : Matrix n n R →+* Matrix n n S) h1 h2

/-- Entrywise application of an algebra homomorphism preserves `Matrix.IsSimilarPair`. -/
theorem IsSimilarPair.map_algHom {K : Type*} [CommSemiring K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) {P₁ P₂ : Matrix n n R × Matrix n n R} (h : IsSimilarPair P₁ P₂) :
    IsSimilarPair (φ.mapMatrix P₁.1, φ.mapMatrix P₁.2)
      (φ.mapMatrix P₂.1, φ.mapMatrix P₂.2) :=
  h.map_ringHom φ.toRingHom

/-- Flattening block matrices via `Matrix.comp` preserves `Matrix.IsSimilarPair`. -/
theorem IsSimilarPair.comp
    {P₁ P₂ : Matrix m m (Matrix n n R) × Matrix m m (Matrix n n R)} (h : IsSimilarPair P₁ P₂) :
    IsSimilarPair (Matrix.comp m m n n R P₁.1, Matrix.comp m m n n R P₁.2)
      (Matrix.comp m m n n R P₂.1, Matrix.comp m m n n R P₂.2) :=
  let ⟨_, h1, h2⟩ := h; isSimilarPair_map_ringHom_aux (Matrix.compRingEquiv m n R).toRingHom h1 h2

@[simp]
theorem isSimilarPair_reindex_iff (e : m ≃ n) {P₁ P₂ : Matrix m m R × Matrix m m R} :
    IsSimilarPair (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) P₁)
        (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) P₂) ↔
      IsSimilarPair P₁ P₂ := by
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun ⟨_, h1, h2⟩ ↦
    isSimilarPair_map_ringHom_aux (Matrix.reindexRingEquiv R e).toRingHom h1 h2⟩
  obtain ⟨Y, hy1, hy2⟩ :=
    isSimilarPair_map_ringHom_aux (Matrix.reindexRingEquiv R e.symm).toRingHom h1 h2
  exact ⟨Y, by simpa [Prod.map_apply] using hy1, by simpa [Prod.map_apply] using hy2⟩

/-- The set $\mathcal{N}(R)$ (Section 1, line 121): a pair `P = (A, B)` of `n × n` matrices over `R`
is a *commuting nilpotent pair* if `Commute A B`, `IsNilpotent A`, and `IsNilpotent B`. -/
def IsCommutingNilpotentPair (P : Matrix n n R × Matrix n n R) : Prop :=
  Commute P.1 P.2 ∧ IsNilpotent P.1 ∧ IsNilpotent P.2

/-- Definitional unfolding of `Matrix.IsCommutingNilpotentPair`. -/
theorem isCommutingNilpotentPair_def (P : Matrix n n R × Matrix n n R) :
    IsCommutingNilpotentPair P ↔ Commute P.1 P.2 ∧ IsNilpotent P.1 ∧ IsNilpotent P.2 := by rfl

@[simp, grind =]
theorem isCommutingNilpotentPair_iff (A B : Matrix n n R) :
    IsCommutingNilpotentPair (A, B) ↔ Commute A B ∧ IsNilpotent A ∧ IsNilpotent B := by rfl

private lemma isCommutingNilpotentPair_map_aux
    (ψ : Matrix m m R →+* Matrix n n S) {P : Matrix m m R × Matrix m m R}
    (h : IsCommutingNilpotentPair P) : IsCommutingNilpotentPair (ψ P.1, ψ P.2) :=
  ⟨h.1.map ψ, h.2.1.map ψ, h.2.2.map ψ⟩

/-- Simultaneous matrix similarity preserves `Matrix.IsCommutingNilpotentPair`. -/
theorem IsCommutingNilpotentPair.of_isSimilarPair {P₁ P₂ : Matrix n n R × Matrix n n R}
    (hP₁ : IsCommutingNilpotentPair P₁) (hsim : IsSimilarPair P₁ P₂) :
    IsCommutingNilpotentPair P₂ := by
  obtain ⟨X, h1, h2⟩ := hsim
  have hP₂ : P₂ = (conjRingEquiv X P₁.1, conjRingEquiv X P₁.2) := Prod.ext h1 h2
  rw [hP₂]
  exact isCommutingNilpotentPair_map_aux (conjRingEquiv X).toRingHom hP₁

/-- Entrywise application of a ring homomorphism preserves `Matrix.IsCommutingNilpotentPair`. -/
theorem IsCommutingNilpotentPair.map_ringHom (φ : R →+* S)
    {P : Matrix n n R × Matrix n n R} (h : IsCommutingNilpotentPair P) :
    IsCommutingNilpotentPair (φ.mapMatrix P.1, φ.mapMatrix P.2) :=
  isCommutingNilpotentPair_map_aux φ.mapMatrix h

/-- Entrywise application of an algebra homomorphism preserves `Matrix.IsCommutingNilpotentPair`. -/
theorem IsCommutingNilpotentPair.map_algHom {K : Type*} [CommSemiring K]
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S)
    {P : Matrix n n R × Matrix n n R} (h : IsCommutingNilpotentPair P) :
    IsCommutingNilpotentPair (φ.mapMatrix P.1, φ.mapMatrix P.2) :=
  h.map_ringHom φ.toRingHom

/-- Flattening block matrices via `Matrix.comp` preserves `Matrix.IsCommutingNilpotentPair`. -/
theorem IsCommutingNilpotentPair.comp
    {P : Matrix m m (Matrix n n R) × Matrix m m (Matrix n n R)} (h : IsCommutingNilpotentPair P) :
    IsCommutingNilpotentPair (Matrix.comp m m n n R P.1, Matrix.comp m m n n R P.2) :=
  isCommutingNilpotentPair_map_aux (Matrix.compRingEquiv m n R).toRingHom h

@[simp]
theorem isCommutingNilpotentPair_reindex_iff (e : m ≃ n) {P : Matrix m m R × Matrix m m R} :
    IsCommutingNilpotentPair (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) P) ↔
      IsCommutingNilpotentPair P := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ isCommutingNilpotentPair_map_aux (Matrix.reindexRingEquiv R e).toRingHom h⟩
  simpa [Prod.map_apply] using
    isCommutingNilpotentPair_map_aux (Matrix.reindexRingEquiv R e.symm).toRingHom h

/-- The subset $\mathcal{N}_{23}(R)$ (`(*)`, Section 2, line 171 & Section 3, line 182): a pair
`P = (A, B)` of `n × n` matrices over `R` satisfies `Commute A B`, `A ^ 2 = 0`, `B ^ 3 = 0`, and
`A * B ^ 2 = 0`. -/
def IsN23Pair (P : Matrix n n R × Matrix n n R) : Prop :=
  Commute P.1 P.2 ∧ P.1 ^ 2 = 0 ∧ P.2 ^ 3 = 0 ∧ P.1 * P.2 ^ 2 = 0

/-- Definitional unfolding of `Matrix.IsN23Pair`. -/
theorem isN23Pair_def (P : Matrix n n R × Matrix n n R) :
    IsN23Pair P ↔ Commute P.1 P.2 ∧ P.1 ^ 2 = 0 ∧ P.2 ^ 3 = 0 ∧ P.1 * P.2 ^ 2 = 0 := by rfl

@[simp, grind =]
theorem isN23Pair_iff (A B : Matrix n n R) :
    IsN23Pair (A, B) ↔ Commute A B ∧ A ^ 2 = 0 ∧ B ^ 3 = 0 ∧ A * B ^ 2 = 0 := by rfl

/-- Every pair in $\mathcal{N}_{23}(R)$ is a commuting nilpotent pair in $\mathcal{N}(R)$. -/
theorem IsN23Pair.isCommutingNilpotentPair {P : Matrix n n R × Matrix n n R}
    (h : IsN23Pair P) : IsCommutingNilpotentPair P :=
  ⟨h.1, ⟨2, h.2.1⟩, ⟨3, h.2.2.1⟩⟩

private lemma isN23Pair_map_aux
    (ψ : Matrix m m R →+* Matrix n n S) {P : Matrix m m R × Matrix m m R}
    (h : IsN23Pair P) : IsN23Pair (ψ P.1, ψ P.2) :=
  ⟨h.1.map ψ, by rw [← map_pow, h.2.1, map_zero], by rw [← map_pow, h.2.2.1, map_zero],
    by rw [← map_pow, ← map_mul, h.2.2.2, map_zero]⟩

/-- Simultaneous matrix similarity preserves `Matrix.IsN23Pair`. -/
theorem IsN23Pair.of_isSimilarPair {P₁ P₂ : Matrix n n R × Matrix n n R}
    (hP₁ : IsN23Pair P₁) (hsim : IsSimilarPair P₁ P₂) : IsN23Pair P₂ := by
  obtain ⟨X, h1, h2⟩ := hsim
  have hP₂ : P₂ = (conjRingEquiv X P₁.1, conjRingEquiv X P₁.2) := Prod.ext h1 h2
  rw [hP₂]
  exact isN23Pair_map_aux (conjRingEquiv X).toRingHom hP₁

/-- Entrywise application of a ring homomorphism preserves `Matrix.IsN23Pair`. -/
theorem IsN23Pair.map_ringHom (φ : R →+* S) {P : Matrix n n R × Matrix n n R}
    (h : IsN23Pair P) : IsN23Pair (φ.mapMatrix P.1, φ.mapMatrix P.2) :=
  isN23Pair_map_aux φ.mapMatrix h

/-- Entrywise application of an algebra homomorphism preserves `Matrix.IsN23Pair`. -/
theorem IsN23Pair.map_algHom {K : Type*} [CommSemiring K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) {P : Matrix n n R × Matrix n n R} (h : IsN23Pair P) :
    IsN23Pair (φ.mapMatrix P.1, φ.mapMatrix P.2) :=
  h.map_ringHom φ.toRingHom

/-- Flattening block matrices via `Matrix.comp` preserves `Matrix.IsN23Pair`. -/
theorem IsN23Pair.comp {P : Matrix m m (Matrix n n R) × Matrix m m (Matrix n n R)}
    (h : IsN23Pair P) :
    IsN23Pair (Matrix.comp m m n n R P.1, Matrix.comp m m n n R P.2) :=
  isN23Pair_map_aux (Matrix.compRingEquiv m n R).toRingHom h

@[simp]
theorem isN23Pair_reindex_iff (e : m ≃ n) {P : Matrix m m R × Matrix m m R} :
    IsN23Pair (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) P) ↔ IsN23Pair P := by
  refine ⟨fun h ↦ ?_, fun h ↦ isN23Pair_map_aux (Matrix.reindexRingEquiv R e).toRingHom h⟩
  simpa [Prod.map_apply] using isN23Pair_map_aux (Matrix.reindexRingEquiv R e.symm).toRingHom h

end Semiring

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Over a commutative ring `R`, `IsSimilarPair P₁ P₂` holds if and only if there exists a matrix
`X : Matrix n n R` with `IsUnit X` conjugating `P₁` to `P₂` via the nonsingular inverse `X⁻¹`. -/
theorem isSimilarPair_iff_exists_isUnit {P₁ P₂ : Matrix n n R × Matrix n n R} :
    IsSimilarPair P₁ P₂ ↔
      ∃ X : Matrix n n R, IsUnit X ∧ P₂.1 = X⁻¹ * P₁.1 * X ∧ P₂.2 = X⁻¹ * P₁.2 * X := by
  refine ⟨fun ⟨X, h1, h2⟩ ↦ ⟨X, X.isUnit, ?_, ?_⟩, fun ⟨X, hX, h1, h2⟩ ↦ ⟨hX.unit, ?_, ?_⟩⟩
  · rwa [Matrix.coe_units_inv] at h1
  · rwa [Matrix.coe_units_inv] at h2
  · rw [Matrix.coe_units_inv, IsUnit.unit_spec]; exact h1
  · rw [Matrix.coe_units_inv, IsUnit.unit_spec]; exact h2

end CommRing

section CommSemiring

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommSemiring K]

private lemma bivarEval_eq_zero_of_isN23Pair_deg_ge_three {P : Matrix n n K × Matrix n n K}
    (hP : IsN23Pair P) {p : MvPolynomial (Fin 2) K} (hp : ∀ d ∈ p.support, 3 ≤ d 0 + d 1) :
    bivarEval P.1 P.2 p = 0 := by
  rw [bivarEval_def, MvPolynomial.sum_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdeg := hp d hd
  by_cases hd0 : 2 ≤ d 0
  · rw [← Nat.add_sub_of_le hd0, pow_add, hP.2.1, zero_mul, zero_mul, smul_zero]
  · by_cases hd1 : 3 ≤ d 1
    · rw [← Nat.add_sub_of_le hd1, pow_add, hP.2.2.1, zero_mul, mul_zero, smul_zero]
    · have hd01 : d 0 = 1 ∧ d 1 = 2 := by omega
      rw [hd01.1, hd01.2, pow_one, hP.2.2.2, smul_zero]

/-- Evaluating `(specialQuadF α α₁ α₂, specialQuadG γ β β₁ β₂)` at any pair `P` in
$\mathcal{N}_{23}(K)$ produces another pair in $\mathcal{N}_{23}(K)$ (Section 3, lines 194–195). -/
theorem IsN23Pair.bivarEval_specialQuad {P : Matrix n n K × Matrix n n K}
    {α α₁ α₂ γ β β₁ β₂ : K} (hP : IsN23Pair P) :
    IsN23Pair (bivarEval P.1 P.2 (specialQuadF α α₁ α₂),
      bivarEval P.1 P.2 (specialQuadG γ β β₁ β₂)) := by
  have hF1 : ∀ d : (Fin 2) →₀ ℕ, d 0 + d 1 < 1 →
      (specialQuadF α α₁ α₂).coeff d = 0 := fun d hd ↦ by
    have hd0 : d = 0 := by ext i; fin_cases i <;> simp <;> omega
    rw [hd0, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simp [specialQuadF_def]
  have hG1 : ∀ d : (Fin 2) →₀ ℕ, d 0 + d 1 < 1 →
      (specialQuadG γ β β₁ β₂).coeff d = 0 := fun d hd ↦ by
    have hd0 : d = 0 := by ext i; fin_cases i <;> simp <;> omega
    rw [hd0, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simp [specialQuadG_def]
  refine ⟨commute_bivarEval_of_commute hP.1 _ _, ?_, ?_, ?_⟩
  · set q : MvPolynomial (Fin 2) K :=
      α₁ • MvPolynomial.X 1 ^ 2 + α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1)
    have hq2 : ∀ d : (Fin 2) →₀ ℕ, d 0 + d 1 < 2 → q.coeff d = 0 := fun d hd ↦ by
      have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2 =
          MvPolynomial.monomial (Finsupp.single 1 2) 1 := MvPolynomial.X_pow_eq_monomial
      have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ d := by intro h; rw [← h] at hd; simp at hd
      have hne2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ d := by
        intro h; rw [← h] at hd; simp at hd
      rw [show q = α₁ • MvPolynomial.X 1 ^ 2 + α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1) from rfl,
        hX1, hX01]
      simp [MvPolynomial.coeff_monomial, hne1, hne2]
    rw [← bivarEval_pow_of_commute hP.1]
    have hsq : specialQuadF α α₁ α₂ ^ 2 =
        (α * α) • MvPolynomial.X 0 ^ 2 +
          ((α • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) * q +
            q * (α • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) + q * q) := by
      rw [specialQuadF_def]; simp only [q, Algebra.smul_def, map_mul]; ring
    rw [hsq, bivarEval_add, bivarEval_smul,
      bivarEval_pow_of_commute hP.1, bivarEval_X_zero, hP.2.1, smul_zero,
      zero_add]
    refine bivarEval_eq_zero_of_isN23Pair_deg_ge_three hP
      (support_deg_ge_iff_coeff_zero.mpr fun d hd ↦ ?_)
    have hαX0 : ∀ e : (Fin 2) →₀ ℕ, e 0 + e 1 < 1 →
        (α • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)).coeff e = 0 := fun e he ↦ by
      have he0 : e = 0 := by ext i; fin_cases i <;> simp <;> omega
      simp [he0]
    have h1 := coeff_zero_of_lt_mul hαX0 hq2 d hd
    have h2 := coeff_zero_of_lt_mul hq2 hαX0 d (by omega)
    have h3 := coeff_zero_of_lt_mul hq2 hq2 d (by omega)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, h1, h2, h3, add_zero, add_zero]
  · rw [← bivarEval_pow_of_commute hP.1]
    exact bivarEval_eq_zero_of_isN23Pair_deg_ge_three hP
      (support_deg_ge_iff_coeff_zero.mpr fun d hd ↦
        coeff_zero_of_lt_pow hG1 3 d (by simpa using hd))
  · rw [← bivarEval_pow_of_commute hP.1,
      ← bivarEval_mul_of_commute hP.1]
    exact bivarEval_eq_zero_of_isN23Pair_deg_ge_three hP
      (support_deg_ge_iff_coeff_zero.mpr fun d hd ↦
        coeff_zero_of_lt_mul hF1 (coeff_zero_of_lt_pow hG1 2) d hd)

end CommSemiring

section Field

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K]

private def conjAlgEquiv (X : (Matrix n n K)ˣ) : Matrix n n K ≃ₐ[K] Matrix n n K where
  __ := conjRingEquiv X
  commutes' r := by simp [conjRingEquiv, Algebra.algebraMap_eq_smul_one]

/-- Polynomial equivalence $P \sim_{K[x,y]} Q$ on commuting nilpotent matrix pairs over a field `K`
(Section 1, lines 128–142): `P` belongs to $\mathcal{N}(K)$ and `Q = (f(P.1, P.2), g(P.1, P.2))`
for some admissible polynomial pair `(f, g)`. -/
def IsPolynomiallyEquivalent (P Q : Matrix n n K × Matrix n n K) : Prop :=
  IsCommutingNilpotentPair P ∧
    ∃ f g : MvPolynomial (Fin 2) K,
      IsAdmissiblePolyPair f g ∧
        Q = (bivarEval P.1 P.2 f, bivarEval P.1 P.2 g)

/-- Definitional unfolding of `Papers.arxiv_2408_04244.IsPolynomiallyEquivalent`. -/
theorem isPolynomiallyEquivalent_def (P Q : Matrix n n K × Matrix n n K) :
    IsPolynomiallyEquivalent P Q ↔
      IsCommutingNilpotentPair P ∧
        ∃ f g : MvPolynomial (Fin 2) K,
          IsAdmissiblePolyPair f g ∧
            Q = (bivarEval P.1 P.2 f, bivarEval P.1 P.2 g) := by rfl

/-- The left argument of `IsPolynomiallyEquivalent P Q` is a commuting nilpotent pair. -/
theorem IsPolynomiallyEquivalent.left {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallyEquivalent P Q) : IsCommutingNilpotentPair P := h.1

/-- The right argument of `IsPolynomiallyEquivalent P Q` is a commuting nilpotent pair. -/
theorem IsPolynomiallyEquivalent.right {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallyEquivalent P Q) : IsCommutingNilpotentPair Q := by
  obtain ⟨hP, f, g, hfg, rfl⟩ := h
  exact ⟨commute_bivarEval_of_commute hP.1 f g,
    isNilpotent_bivarEval_of_commute hP.1 hP.2.1 hP.2.2 hfg.1,
    isNilpotent_bivarEval_of_commute hP.1 hP.2.1 hP.2.2 hfg.2.1⟩

/-- Polynomial equivalence is reflexive on $\mathcal{N}(K)$. -/
theorem IsPolynomiallyEquivalent.refl {P : Matrix n n K × Matrix n n K}
    (hP : IsCommutingNilpotentPair P) : IsPolynomiallyEquivalent P P :=
  ⟨hP, MvPolynomial.X 0, MvPolynomial.X 1, IsAdmissiblePolyPair.x_zero_x_one,
    by simp⟩

/-- Polynomial equivalence is symmetric on $\mathcal{N}(K)$ (Section 1, lines 150–152). -/
theorem IsPolynomiallyEquivalent.symm {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallyEquivalent P Q) : IsPolynomiallyEquivalent Q P := by
  have hQ := h.right
  obtain ⟨hP, f, g, hfg, rfl⟩ := h
  obtain ⟨r, hr⟩ := hP.2.1; obtain ⟨s, hs⟩ := hP.2.2
  obtain ⟨u, v, huv, hu_deg, hv_deg⟩ :=
    exists_admissiblePolyPair_aeval_sub_X_support_ge hfg (r + s)
  refine ⟨hQ, u, v, huv, Prod.ext ?_ ?_⟩
  · rw [bivarEval_comp_of_commute hP.1 f g u,
      show MvPolynomial.aeval ![f, g] u =
        (MvPolynomial.aeval ![f, g] u - MvPolynomial.X 0) + MvPolynomial.X 0 by abel,
      bivarEval_add, bivarEval_eq_zero_of_pow_eq_zero hr hs hu_deg,
      zero_add, bivarEval_X_zero]
  · rw [bivarEval_comp_of_commute hP.1 f g v,
      show MvPolynomial.aeval ![f, g] v =
        (MvPolynomial.aeval ![f, g] v - MvPolynomial.X 1) + MvPolynomial.X 1 by abel,
      bivarEval_add, bivarEval_eq_zero_of_pow_eq_zero hr hs hv_deg,
      zero_add, bivarEval_X_one]

/-- Polynomial equivalence is transitive on $\mathcal{N}(K)$. -/
theorem IsPolynomiallyEquivalent.trans {P Q R : Matrix n n K × Matrix n n K}
    (h₁ : IsPolynomiallyEquivalent P Q) (h₂ : IsPolynomiallyEquivalent Q R) :
    IsPolynomiallyEquivalent P R := by
  obtain ⟨hP, f₁, g₁, hfg₁, rfl⟩ := h₁; obtain ⟨_, f₂, g₂, hfg₂, rfl⟩ := h₂
  exact ⟨hP, MvPolynomial.aeval ![f₁, g₁] f₂, MvPolynomial.aeval ![f₁, g₁] g₂, hfg₁.comp hfg₂,
    Prod.ext (bivarEval_comp_of_commute hP.1 f₁ g₁ f₂)
      (bivarEval_comp_of_commute hP.1 f₁ g₁ g₂)⟩

/-- Simultaneous conjugation by `X : (Matrix n n K)ˣ` commutes with `IsPolynomiallyEquivalent`. -/
theorem IsPolynomiallyEquivalent.conj {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallyEquivalent P Q) (X : (Matrix n n K)ˣ) :
    IsPolynomiallyEquivalent
      ((↑(X⁻¹) : Matrix n n K) * P.1 * (X : Matrix n n K),
        (↑(X⁻¹) : Matrix n n K) * P.2 * (X : Matrix n n K))
      ((↑(X⁻¹) : Matrix n n K) * Q.1 * (X : Matrix n n K),
        (↑(X⁻¹) : Matrix n n K) * Q.2 * (X : Matrix n n K)) := by
  obtain ⟨hP, f, g, hfg, hQ⟩ := h
  refine ⟨hP.of_isSimilarPair ⟨X, rfl, rfl⟩, f, g, hfg, ?_⟩
  rw [hQ]
  exact Prod.ext (map_bivarEval (conjAlgEquiv X).toAlgHom P.1 P.2 f)
    (map_bivarEval (conjAlgEquiv X).toAlgHom P.1 P.2 g)

@[simp]
theorem isPolynomiallyEquivalent_reindex_iff (e : m ≃ n) {P Q : Matrix m m K × Matrix m m K} :
    IsPolynomiallyEquivalent (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) P)
        (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) Q) ↔
      IsPolynomiallyEquivalent P Q := by
  let φ : Matrix m m K ≃ₐ[K] Matrix n n K := Matrix.reindexAlgEquiv K K e
  refine ⟨fun ⟨hP, f, g, hfg, hQ⟩ ↦ ?_, fun ⟨hP, f, g, hfg, hQ⟩ ↦ ?_⟩
  · refine ⟨(isCommutingNilpotentPair_reindex_iff e).mp hP, f, g, hfg, ?_⟩
    have h1 := congrArg φ.symm.toAlgHom (congrArg Prod.fst hQ)
    have h2 := congrArg φ.symm.toAlgHom (congrArg Prod.snd hQ)
    dsimp only at h1 h2
    rw [map_bivarEval] at h1 h2
    exact Prod.ext (by simpa [φ, Prod.map_apply] using h1) (by simpa [φ, Prod.map_apply] using h2)
  · refine ⟨(isCommutingNilpotentPair_reindex_iff e).mpr hP, f, g, hfg, ?_⟩
    have h1 := congrArg φ.toAlgHom (congrArg Prod.fst hQ)
    have h2 := congrArg φ.toAlgHom (congrArg Prod.snd hQ)
    dsimp only at h1 h2
    rw [map_bivarEval] at h1 h2
    exact Prod.ext (by simpa [φ, Prod.map_apply] using h1) (by simpa [φ, Prod.map_apply] using h2)

/-- Polynomial equivalence $\sim_{K[x,y]}$ is an equivalence relation on $\mathcal{N}(K)$
(Section 1, line 150). -/
theorem isEquivalence_isPolynomiallyEquivalent :
    Equivalence (fun P Q : {P : Matrix n n K × Matrix n n K // IsCommutingNilpotentPair P} ↦
      IsPolynomiallyEquivalent P.1 Q.1) :=
  ⟨fun P ↦ IsPolynomiallyEquivalent.refl P.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two pairs `P, Q` in $\mathcal{N}(K)$ are *polynomially similar* (Section 1, lines 144–149) if
there exists `R` in $\mathcal{N}(K)$ such that `P` is polynomially equivalent to `R` and `R` is
similar to `Q`. -/
def IsPolynomiallySimilar (P Q : Matrix n n K × Matrix n n K) : Prop :=
  IsCommutingNilpotentPair P ∧ IsCommutingNilpotentPair Q ∧
    ∃ R : Matrix n n K × Matrix n n K,
      IsCommutingNilpotentPair R ∧ IsPolynomiallyEquivalent P R ∧ IsSimilarPair R Q

/-- Definitional unfolding of `Matrix.IsPolynomiallySimilar`. -/
theorem isPolynomiallySimilar_def (P Q : Matrix n n K × Matrix n n K) :
    IsPolynomiallySimilar P Q ↔
      IsCommutingNilpotentPair P ∧ IsCommutingNilpotentPair Q ∧
        ∃ R : Matrix n n K × Matrix n n K,
          IsCommutingNilpotentPair R ∧ IsPolynomiallyEquivalent P R ∧ IsSimilarPair R Q := by rfl

/-- The left argument of `IsPolynomiallySimilar P Q` is a commuting nilpotent pair. -/
theorem IsPolynomiallySimilar.left {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallySimilar P Q) : IsCommutingNilpotentPair P := h.1

/-- The right argument of `IsPolynomiallySimilar P Q` is a commuting nilpotent pair. -/
theorem IsPolynomiallySimilar.right {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallySimilar P Q) : IsCommutingNilpotentPair Q := h.2.1

/-- Polynomial similarity is reflexive on $\mathcal{N}(K)$. -/
theorem IsPolynomiallySimilar.refl {P : Matrix n n K × Matrix n n K}
    (hP : IsCommutingNilpotentPair P) : IsPolynomiallySimilar P P :=
  ⟨hP, hP, P, hP, IsPolynomiallyEquivalent.refl hP, IsSimilarPair.refl P⟩

/-- Polynomial similarity is symmetric on $\mathcal{N}(K)$. -/
theorem IsPolynomiallySimilar.symm {P Q : Matrix n n K × Matrix n n K}
    (h : IsPolynomiallySimilar P Q) : IsPolynomiallySimilar Q P := by
  obtain ⟨hP, hQ, R, _, hPR, X, hX1, hX2⟩ := h
  set R' : Matrix n n K × Matrix n n K :=
    ((↑(X⁻¹) : Matrix n n K) * P.1 * (X : Matrix n n K),
      (↑(X⁻¹) : Matrix n n K) * P.2 * (X : Matrix n n K))
  have hQ_eq : Q =
      ((↑(X⁻¹) : Matrix n n K) * R.1 * (X : Matrix n n K),
        (↑(X⁻¹) : Matrix n n K) * R.2 * (X : Matrix n n K)) := Prod.ext hX1 hX2
  have hQR' : IsPolynomiallyEquivalent Q R' := by
    rw [hQ_eq]; exact hPR.symm.conj X
  exact ⟨hQ, hP, R', hQR'.right, hQR', IsSimilarPair.symm ⟨X, rfl, rfl⟩⟩

/-- Polynomial similarity is transitive on $\mathcal{N}(K)$. -/
theorem IsPolynomiallySimilar.trans {P Q S : Matrix n n K × Matrix n n K}
    (h₁ : IsPolynomiallySimilar P Q) (h₂ : IsPolynomiallySimilar Q S) :
    IsPolynomiallySimilar P S := by
  obtain ⟨hP, _, R₁, _, hPR₁, X, hX1, hX2⟩ := h₁
  obtain ⟨_, hS, R₂, _, hQR₂, hR₂S⟩ := h₂
  have hR₁_eq : R₁ =
      ((↑((X⁻¹)⁻¹) : Matrix n n K) * Q.1 * (↑(X⁻¹) : Matrix n n K),
        (↑((X⁻¹)⁻¹) : Matrix n n K) * Q.2 * (↑(X⁻¹) : Matrix n n K)) := by
    ext <;> simp [hX1, hX2, mul_assoc]
  set R₃ : Matrix n n K × Matrix n n K :=
    ((↑((X⁻¹)⁻¹) : Matrix n n K) * R₂.1 * (↑(X⁻¹) : Matrix n n K),
      (↑((X⁻¹)⁻¹) : Matrix n n K) * R₂.2 * (↑(X⁻¹) : Matrix n n K))
  have hPR₃ : IsPolynomiallyEquivalent P R₃ := hPR₁.trans (hR₁_eq ▸ hQR₂.conj X⁻¹)
  exact ⟨hP, hS, R₃, hPR₃.right, hPR₃, (IsSimilarPair.symm ⟨X⁻¹, rfl, rfl⟩).trans hR₂S⟩

/-- Polynomial similarity is an equivalence relation on $\mathcal{N}(K)$ (Section 1, line 152). -/
theorem isEquivalence_isPolynomiallySimilar :
    Equivalence (fun P Q : {P : Matrix n n K × Matrix n n K // IsCommutingNilpotentPair P} ↦
      IsPolynomiallySimilar P.1 Q.1) :=
  ⟨fun P ↦ IsPolynomiallySimilar.refl P.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem isPolynomiallySimilar_reindex_iff (e : m ≃ n) {P Q : Matrix m m K × Matrix m m K} :
    IsPolynomiallySimilar (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) P)
        (Prod.map (Matrix.reindex e e) (Matrix.reindex e e) Q) ↔
      IsPolynomiallySimilar P Q := by
  refine ⟨fun ⟨hP, hQ, R, hR, hPR, hRQ⟩ ↦ ?_, fun ⟨hP, hQ, R, hR, hPR, hRQ⟩ ↦ ?_⟩
  · set R₀ := Prod.map (Matrix.reindex e.symm e.symm) (Matrix.reindex e.symm e.symm) R
    have hR_eq : Prod.map (Matrix.reindex e e) (Matrix.reindex e e) R₀ = R := by
      ext <;> simp [R₀]
    rw [← hR_eq] at hR hPR hRQ
    exact ⟨(isCommutingNilpotentPair_reindex_iff e).mp hP,
      (isCommutingNilpotentPair_reindex_iff e).mp hQ, R₀,
      (isCommutingNilpotentPair_reindex_iff e).mp hR,
      (isPolynomiallyEquivalent_reindex_iff e).mp hPR, (isSimilarPair_reindex_iff e).mp hRQ⟩
  · exact ⟨(isCommutingNilpotentPair_reindex_iff e).mpr hP,
      (isCommutingNilpotentPair_reindex_iff e).mpr hQ,
      Prod.map (Matrix.reindex e e) (Matrix.reindex e e) R,
      (isCommutingNilpotentPair_reindex_iff e).mpr hR,
      (isPolynomiallyEquivalent_reindex_iff e).mpr hPR, (isSimilarPair_reindex_iff e).mpr hRQ⟩

/-- Quadratic polynomial similarity (Section 2, line 169): polynomial similarity restricted to
admissible polynomial pairs `(f, g)` of total degree at most `2`. -/
def IsQuadraticallyPolynomiallySimilar (P Q : Matrix n n K × Matrix n n K) : Prop :=
  IsCommutingNilpotentPair P ∧ IsCommutingNilpotentPair Q ∧
    ∃ R : Matrix n n K × Matrix n n K, IsCommutingNilpotentPair R ∧
      (∃ f g : MvPolynomial (Fin 2) K,
        IsAdmissiblePolyPair f g ∧ f.totalDegree ≤ 2 ∧ g.totalDegree ≤ 2 ∧
          R = (bivarEval P.1 P.2 f, bivarEval P.1 P.2 g)) ∧
      IsSimilarPair R Q

/-- Definitional unfolding of `Papers.arxiv_2408_04244.IsQuadraticallyPolynomiallySimilar`. -/
theorem isQuadraticallyPolynomiallySimilar_def (P Q : Matrix n n K × Matrix n n K) :
    IsQuadraticallyPolynomiallySimilar P Q ↔
      IsCommutingNilpotentPair P ∧ IsCommutingNilpotentPair Q ∧
        ∃ R : Matrix n n K × Matrix n n K, IsCommutingNilpotentPair R ∧
          (∃ f g : MvPolynomial (Fin 2) K,
            IsAdmissiblePolyPair f g ∧ f.totalDegree ≤ 2 ∧ g.totalDegree ≤ 2 ∧
              R = (bivarEval P.1 P.2 f, bivarEval P.1 P.2 g)) ∧
          IsSimilarPair R Q := by rfl

/-- Quadratic polynomial similarity implies polynomial similarity. -/
theorem IsQuadraticallyPolynomiallySimilar.isPolynomiallySimilar
    {P Q : Matrix n n K × Matrix n n K} (h : IsQuadraticallyPolynomiallySimilar P Q) :
    IsPolynomiallySimilar P Q :=
  let ⟨hP, hQ, R, hR, ⟨f, g, hfg, _, _, hR_eq⟩, hRQ⟩ := h
  ⟨hP, hQ, R, hR, ⟨hP, f, g, hfg, hR_eq⟩, hRQ⟩

/-! ### Quadratic reduction on $\mathcal{N}_{23}(K)$ and Section 3 errata / characterization -/

private noncomputable def quadTrunc (p : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  specialQuadG
    (MvPolynomial.eval 0 (MvPolynomial.pderiv 0 p))
    (MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p))
    (p.coeff (Finsupp.single 1 2))
    (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))

private lemma quadTrunc_eq_monomials (p : MvPolynomial (Fin 2) K) :
    quadTrunc p =
      MvPolynomial.monomial (Finsupp.single 0 1) (MvPolynomial.eval 0 (MvPolynomial.pderiv 0 p)) +
      MvPolynomial.monomial (Finsupp.single 1 1) (MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p)) +
      MvPolynomial.monomial (Finsupp.single 1 2) (p.coeff (Finsupp.single 1 2)) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
        (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) := by
  have hX12 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := MvPolynomial.X_pow_eq_monomial
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [quadTrunc, specialQuadG_def, hX12, hX01, MvPolynomial.X, MvPolynomial.X]
  simp [MvPolynomial.smul_monomial]

private lemma totalDegree_quadTrunc_le (p : MvPolynomial (Fin 2) K) :
    (quadTrunc p).totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  by_contra! hgt
  have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ d := by intro h; rw [← h] at hgt; simp at hgt
  have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ d := by intro h; rw [← h] at hgt; simp at hgt
  have hne3 : Finsupp.single (1 : Fin 2) 2 ≠ d := by intro h; rw [← h] at hgt; simp at hgt
  have hne4 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ d := by
    intro h; rw [← h] at hgt; simp at hgt
  have hc0 : (quadTrunc p).coeff d = 0 := by
    rw [quadTrunc_eq_monomials]; simp [MvPolynomial.coeff_monomial, hne1, hne2, hne3, hne4]
  exact (MvPolynomial.mem_support_iff.mp hd) hc0

private lemma eval_zero_quadTrunc (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval 0 (quadTrunc p) = 0 := by simp [quadTrunc, specialQuadG_def]

private lemma pderiv_eval_zero_quadTrunc (i : Fin 2) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv i (quadTrunc p)) =
      MvPolynomial.eval 0 (MvPolynomial.pderiv i p) := by
  fin_cases i <;> simp [quadTrunc, specialQuadG_def, MvPolynomial.pderiv_X,
    Derivation.leibniz_pow, Derivation.leibniz]

private lemma bivarEval_quadTrunc_eq {P : Matrix n n K × Matrix n n K}
    (hP : IsN23Pair P) {p : MvPolynomial (Fin 2) K} (hp0 : MvPolynomial.eval 0 p = 0) :
    bivarEval P.1 P.2 (quadTrunc p) = bivarEval P.1 P.2 p := by
  symm
  rw [← sub_eq_zero, ← bivarEval_sub, bivarEval_def,
    MvPolynomial.sum_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  by_cases hd0 : 2 ≤ d 0
  · rw [← Nat.add_sub_of_le hd0, pow_add, hP.2.1, zero_mul, zero_mul, smul_zero]
  · by_cases hd3 : 3 ≤ d 0 + d 1
    · by_cases hd1 : 3 ≤ d 1
      · rw [← Nat.add_sub_of_le hd1, pow_add, hP.2.2.1, zero_mul, mul_zero, smul_zero]
      · have hd12 : d 0 = 1 ∧ d 1 = 2 := by omega
        rw [hd12.1, hd12.2, pow_one, hP.2.2.2, smul_zero]
    · exfalso
      apply MvPolynomial.mem_support_iff.mp hd
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero]
      have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) ∨
          (d 0 = 0 ∧ d 1 = 2) ∨ (d 0 = 1 ∧ d 1 = 1) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hd_eq : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hd_eq, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, hp0,
          ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_zero_quadTrunc]
      · have hd_eq : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hd_eq, ← eval_zero_pderiv_eq_coeff_single,
          ← eval_zero_pderiv_eq_coeff_single, pderiv_eval_zero_quadTrunc]
      · have hd_eq : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hd_eq, ← eval_zero_pderiv_eq_coeff_single,
          ← eval_zero_pderiv_eq_coeff_single, pderiv_eval_zero_quadTrunc]
      · have hd_eq : d = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hd_eq, quadTrunc_eq_monomials]
        simp [MvPolynomial.coeff_monomial, Finsupp.ext_iff]
      · have hd_eq : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hd_eq, quadTrunc_eq_monomials]
        simp [MvPolynomial.coeff_monomial, Finsupp.ext_iff]

/-- On $\mathcal{N}_{23}(K)$, polynomial similarity is witnessed inside $\mathcal{N}_{23}(K)$. -/
theorem isPolynomiallySimilar_n23_iff {P Q : Matrix n n K × Matrix n n K}
    (hP : IsN23Pair P) (hQ : IsN23Pair Q) :
    IsPolynomiallySimilar P Q ↔
      ∃ R : Matrix n n K × Matrix n n K,
        IsN23Pair R ∧ IsPolynomiallyEquivalent P R ∧ IsSimilarPair R Q :=
  ⟨fun ⟨_, _, R, _, hPR, hRQ⟩ ↦ ⟨R, hQ.of_isSimilarPair hRQ.symm, hPR, hRQ⟩,
    fun ⟨R, hR, hPR, hRQ⟩ ↦ ⟨hP.isCommutingNilpotentPair, hQ.isCommutingNilpotentPair,
      R, hR.isCommutingNilpotentPair, hPR, hRQ⟩⟩

/-- On $\mathcal{N}_{23}(K)$, quadratic polynomial similarity coincides with full polynomial
similarity (Section 2, lines 169–171). -/
@[simp]
theorem isQuadraticallyPolynomiallySimilar_iff_of_isN23Pair
    {P Q : Matrix n n K × Matrix n n K} (hP : IsN23Pair P) (hQ : IsN23Pair Q) :
    IsQuadraticallyPolynomiallySimilar P Q ↔ IsPolynomiallySimilar P Q := by
  refine ⟨IsQuadraticallyPolynomiallySimilar.isPolynomiallySimilar, fun hPS ↦ ?_⟩
  obtain ⟨_, _, R, hR, ⟨_, f, g, hfg, hR_eq⟩, hRQ⟩ := hPS
  have hadm : IsAdmissiblePolyPair (quadTrunc f) (quadTrunc g) := by
    refine ⟨eval_zero_quadTrunc f, eval_zero_quadTrunc g, ?_⟩
    have hJ : TauCeti.jacobiMatrixAt ![quadTrunc f, quadTrunc g] 0 =
        TauCeti.jacobiMatrixAt ![f, g] 0 := by
      ext i j
      rw [TauCeti.jacobiMatrixAt_apply, TauCeti.jacobiMatrixAt_apply]
      fin_cases i <;> exact pderiv_eval_zero_quadTrunc j _
    rw [hJ]; exact hfg.2.2
  refine ⟨hP.isCommutingNilpotentPair, hQ.isCommutingNilpotentPair, R, hR,
    ⟨quadTrunc f, quadTrunc g, hadm, totalDegree_quadTrunc_le f, totalDegree_quadTrunc_le g, ?_⟩,
    hRQ⟩
  rw [bivarEval_quadTrunc_eq hP hfg.1, bivarEval_quadTrunc_eq hP hfg.2.1, hR_eq]

/-- **Counterexample to the unguarded Section 3 reduction (`\label{polynomial}`, lines 183–195).**
Over every field `K`, `P = (0, E₀₁)` and `Q = (E₀₁, E₀₁)` in $\mathcal{N}_{23}(K)$ satisfy
`P ≠ 0`, `IsPolynomiallySimilar P Q`, and `IsPolynomiallySimilar Q P`, yet no pair
`(specialQuadF α α₁ α₂, specialQuadG γ β β₁ β₂)` with `α ≠ 0`, `β ≠ 0` maps `P` to a pair
similar to `Q`. -/
theorem exists_counterexample_specialQuad_reduction :
    ∃ P Q : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K,
      IsN23Pair P ∧ IsN23Pair Q ∧ P ≠ 0 ∧
        IsPolynomiallySimilar P Q ∧ IsPolynomiallySimilar Q P ∧
        ∀ α β α₁ α₂ γ β₁ β₂ : K, α ≠ 0 → β ≠ 0 →
          ¬ IsSimilarPair
            (bivarEval P.1 P.2 (specialQuadF α α₁ α₂),
              bivarEval P.1 P.2 (specialQuadG γ β β₁ β₂)) Q := by
  let E : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 1 1
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun (congr_fun h0 0) 1; simp [E] at h01
  have hE2 : E ^ 2 = 0 := by simp [E, sq]
  have hE3 : E ^ 3 = 0 := by rw [pow_succ, hE2, zero_mul]
  let P : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K := (0, E)
  let Q : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K := (E, E)
  have hP : IsN23Pair P := ⟨Commute.zero_left E, zero_pow two_ne_zero, hE3, zero_mul _⟩
  have hQ : IsN23Pair Q := ⟨Commute.refl E, hE2, hE3, by rw [hE2, mul_zero]⟩
  have hP_ne : P ≠ 0 := fun h ↦ hE_ne (congrArg Prod.snd h)
  have hadm : IsAdmissiblePolyPair
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) (MvPolynomial.X 1) := by
    refine ⟨by simp, by simp, ?_⟩
    rw [Matrix.det_fin_two]; simp [TauCeti.jacobiMatrixAt_apply, MvPolynomial.pderiv_X]
  have hPQ : IsPolynomiallySimilar P Q :=
    ⟨hP.isCommutingNilpotentPair, hQ.isCommutingNilpotentPair, Q, hQ.isCommutingNilpotentPair,
      ⟨hP.isCommutingNilpotentPair, MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 1, hadm,
        by simp [P, Q]⟩,
      IsSimilarPair.refl Q⟩
  refine ⟨P, Q, hP, hQ, hP_ne, hPQ, hPQ.symm, fun α β α₁ α₂ γ β₁ β₂ _ _ hsim ↦ ?_⟩
  obtain ⟨X, hX1, _⟩ := hsim
  exact hE_ne (by simpa [P, Q, hE2] using hX1)

/-- **Sharp repaired Section 3 quadratic reduction (`\label{polynomial}`, lines 183–195).**
For pairs `P, Q` in $\mathcal{N}_{23}(K)$ such that `P.2 ^ 2` is not a scalar multiple of
`P.1 * P.2`, `P` and `Q` are polynomially similar if and only if `Q` is similar to
`(specialQuadF α α₁ α₂ (P.1, P.2), specialQuadG γ β β₁ β₂ (P.1, P.2))` for some scalars with
`α ≠ 0` and `β ≠ 0`. -/
theorem isPolynomiallySimilar_iff_exists_specialQuad
    {P Q : Matrix n n K × Matrix n n K} (hP : IsN23Pair P) (hQ : IsN23Pair Q)
    (hB : ∀ c : K, P.2 ^ 2 ≠ c • (P.1 * P.2)) :
    IsPolynomiallySimilar P Q ↔
      ∃ α β α₁ α₂ γ β₁ β₂ : K, α ≠ 0 ∧ β ≠ 0 ∧
        IsSimilarPair
          (bivarEval P.1 P.2 (specialQuadF α α₁ α₂),
            bivarEval P.1 P.2 (specialQuadG γ β β₁ β₂)) Q := by
  refine ⟨fun hPS ↦ ?_, fun ⟨α, β, α₁, α₂, γ, β₁, β₂, hα, hβ, hsim⟩ ↦ ?_⟩
  · obtain ⟨R, hR, ⟨_, f, g, hfg, hR_eq⟩, hRQ⟩ :=
      (isPolynomiallySimilar_n23_iff hP hQ).mp hPS
    set A := P.1; set B := P.2
    set α := MvPolynomial.eval 0 (MvPolynomial.pderiv 0 f)
    set δ := MvPolynomial.eval 0 (MvPolynomial.pderiv 1 f)
    set α₁ := f.coeff (Finsupp.single 1 2)
    set α₂ := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    set γ := MvPolynomial.eval 0 (MvPolynomial.pderiv 0 g)
    set β := MvPolynomial.eval 0 (MvPolynomial.pderiv 1 g)
    set β₁ := g.coeff (Finsupp.single 1 2)
    set β₂ := g.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    have hR1_trunc : R.1 = bivarEval A B (quadTrunc f) := by
      rw [congrArg Prod.fst hR_eq, ← bivarEval_quadTrunc_eq hP hfg.1]
    have hR2 : R.2 = bivarEval A B (specialQuadG γ β β₁ β₂) := by
      rw [congrArg Prod.snd hR_eq, ← bivarEval_quadTrunc_eq hP hfg.2.1, quadTrunc]
    have hsq0 : (2 * α * δ) • (A * B) + (δ ^ 2) • B ^ 2 = 0 := by
      set u : MvPolynomial (Fin 2) K := α • MvPolynomial.X 0 + δ • MvPolynomial.X 1
      set w : MvPolynomial (Fin 2) K :=
        α₁ • MvPolynomial.X 1 ^ 2 + α₂ • (MvPolynomial.X 0 * MvPolynomial.X 1)
      have hpoly : quadTrunc f ^ 2 =
          (α ^ 2) • MvPolynomial.X 0 ^ 2 + (2 * α * δ) • (MvPolynomial.X 0 * MvPolynomial.X 1) +
            (δ ^ 2) • MvPolynomial.X 1 ^ 2 + (u * w + w * u + w * w) := by
        change (specialQuadG α δ α₁ α₂) ^ 2 = _
        rw [specialQuadG_def]
        simp only [u, w, Algebra.smul_def, map_mul, map_pow, map_ofNat]
        ring
      have hu1 : HasMinDeg 1 u :=
        hasMinDeg_add (hasMinDeg_smul _ (hasMinDeg_X 0))
          (hasMinDeg_smul _ (hasMinDeg_X 1))
      have hw2 : HasMinDeg 2 w :=
        hasMinDeg_add
          (hasMinDeg_smul _ (coeff_zero_of_lt_pow
            (hasMinDeg_X 1) 2))
          (hasMinDeg_smul _ (coeff_zero_of_lt_mul
            (hasMinDeg_X 0) (hasMinDeg_X 1)))
      have hrem : bivarEval A B (u * w + w * u + w * w) = 0 := by
        refine bivarEval_eq_zero_of_isN23Pair_deg_ge_three hP
          (support_deg_ge_iff_coeff_zero.mpr ?_)
        exact hasMinDeg_add
          (hasMinDeg_add (coeff_zero_of_lt_mul hu1 hw2)
            (hasMinDeg_mono (by omega) (coeff_zero_of_lt_mul hw2 hu1)))
          (hasMinDeg_mono (by omega) (coeff_zero_of_lt_mul hw2 hw2))
      have hR1_sq : bivarEval A B (quadTrunc f ^ 2) = 0 := by
        rw [bivarEval_pow_of_commute hP.1, ← hR1_trunc, hR.2.1]
      rw [hpoly, bivarEval_add, hrem, add_zero, bivarEval_add,
        bivarEval_add, bivarEval_smul, bivarEval_smul,
        bivarEval_smul, bivarEval_pow_of_commute hP.1,
        bivarEval_pow_of_commute hP.1, bivarEval_mul_of_commute hP.1,
        bivarEval_X_zero, bivarEval_X_one, hP.2.1, smul_zero,
        zero_add] at hR1_sq
      exact hR1_sq
    have hδ : δ = 0 := by
      by_contra hδ0
      have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ0
      have hB_eq : B ^ 2 = (-((δ ^ 2)⁻¹ * (2 * α * δ))) • (A * B) := by
        have h1 : (δ ^ 2) • B ^ 2 = (-(2 * α * δ)) • (A * B) := by
          simpa [neg_smul] using eq_neg_of_add_eq_zero_right hsq0
        have h2 := congrArg ((δ ^ 2)⁻¹ • ·) h1
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hδ2, one_smul, mul_neg] at h2
        exact h2
      exact hB _ hB_eq
    have hdet : α * β - δ * γ ≠ 0 := by
      have hd := hfg.2.2; rw [Matrix.det_fin_two] at hd
      simpa [TauCeti.jacobiMatrixAt_apply, α, β, δ, γ] using hd
    rw [hδ, zero_mul, sub_zero] at hdet
    refine ⟨α, β, α₁, α₂, γ, β₁, β₂, left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet, ?_⟩
    have hR1' : R.1 = bivarEval A B (specialQuadF α α₁ α₂) := by
      have htr : R.1 = bivarEval A B (specialQuadG α δ α₁ α₂) :=
        hR1_trunc
      rw [htr, bivarEval_specialQuadG, hδ, zero_smul, add_zero,
        bivarEval_specialQuadF]
    have hpair :
        (bivarEval A B (specialQuadF α α₁ α₂),
          bivarEval A B (specialQuadG γ β β₁ β₂)) = R :=
      Prod.ext hR1'.symm hR2.symm
    rwa [hpair]
  · set R := (bivarEval P.1 P.2 (specialQuadF α α₁ α₂),
      bivarEval P.1 P.2 (specialQuadG γ β β₁ β₂))
    exact ⟨hP.isCommutingNilpotentPair, hQ.isCommutingNilpotentPair, R,
      hP.bivarEval_specialQuad.isCommutingNilpotentPair,
      ⟨hP.isCommutingNilpotentPair, specialQuadF α α₁ α₂,
        specialQuadG γ β β₁ β₂,
        isAdmissiblePolyPair_specialQuad hα hβ, rfl⟩,
      hsim⟩

end Field

end MatrixPolySim

end Papers.arxiv_2408_04244
