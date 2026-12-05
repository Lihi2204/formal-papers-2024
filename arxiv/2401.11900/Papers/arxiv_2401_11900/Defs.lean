module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, Tomás Recio, M. Pilar Vélez,
   "Showing Proofs, Assessing Difficulty with GeoGebra Discovery", arXiv:2401.11900,
   https://arxiv.org/abs/2401.11900, DOI: https://doi.org/10.4204/EPTCS.398.8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.WithBot
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Core Definitions for Syzygy-Based Automated Geometry Proving and Complexity

This module defines the algebraic framework from Zoltán Kovács, Tomás Recio, and M. Pilar Vélez,
*Showing Proofs, Assessing Difficulty with GeoGebra Discovery* (`arXiv:2401.11900`, Sections 1–3,
`main.tex:85-158`):

* syzygy tuples and the syzygy module of a finite polynomial tuple (`main.tex:109`),
* Rabinowitsch negation of a thesis polynomial `T · t - 1` (`main.tex:88, 102`),
* formal (symbolic) truth `T ∈ ⟨H₁, …, Hₘ⟩` and geometric truth
  `1 ∈ ⟨H₁, …, Hₘ, T · t - 1⟩` (`main.tex:87-88, 105`),
* polynomial degree with `deg 0 = ⊥` in `WithBot ℕ` (`main.tex:158`), syzygy tuple degree,
  and the direct and refutation complexity measures (`main.tex:144`).

## Main definitions

* `Papers.arxiv_2401_11900.IsSyzygy`: `S` is a syzygy on `G` (`∑ i, S i * G i = 0`).
* `Papers.arxiv_2401_11900.syzygySubmodule`: the `R`-submodule of all syzygies on `G`.
* `Papers.arxiv_2401_11900.embedSlack`, `Papers.arxiv_2401_11900.negatedThesis`,
  `Papers.arxiv_2401_11900.negatedThesisSystem`: Rabinowitsch embedding into
  `MvPolynomial (Option σ) k` and the negated-thesis polynomial `T · t - 1`.
* `Papers.arxiv_2401_11900.IsFormallyTrue`, `Papers.arxiv_2401_11900.IsGeometricallyTrue`,
  `Papers.arxiv_2401_11900.VanishesOnZeroLocus`: formal truth, geometric truth, and vanishing
  on the common zero locus of hypotheses.
* `Papers.arxiv_2401_11900.polyDegree`, `Papers.arxiv_2401_11900.syzygyDegree`: total degree
  with `polyDegree 0 = ⊥` and maximum component degree of a polynomial tuple.
* `Papers.arxiv_2401_11900.HasDirectSyzygyOfDegree`,
  `Papers.arxiv_2401_11900.HasRefutationSyzygyOfDegree`,
  `Papers.arxiv_2401_11900.directComplexity`,
  `Papers.arxiv_2401_11900.refutationComplexity`: degree-bounded syzygy existence and exact
  minimum complexity in `WithTop (WithBot ℕ)`.
-/

public section

namespace Papers.arxiv_2401_11900

section Syzygies

/-- An `s`-tuple `S` over a commutative ring `R` is a syzygy on `G` if `∑ i, S i * G i = 0`
(Section 2, `main.tex:109`, following Greuel–Pfister). -/
def IsSyzygy {R : Type*} [CommRing R] {s : ℕ} (G S : Fin s → R) : Prop :=
  ∑ i, S i * G i = 0

/-- The `R`-submodule of all syzygies on a finite tuple `G : Fin s → R` (Section 2,
`main.tex:109`). -/
def syzygySubmodule {R : Type*} [CommRing R] {s : ℕ} (G : Fin s → R) :
    Submodule R (Fin s → R) :=
  LinearMap.ker (Fintype.linearCombination R G)

/-- Membership in `syzygySubmodule G` is equivalent to `IsSyzygy G S`. -/
theorem mem_syzygySubmodule_iff {R : Type*} [CommRing R] {s : ℕ} (G S : Fin s → R) :
    S ∈ syzygySubmodule G ↔ IsSyzygy G S := by
  simp [syzygySubmodule, IsSyzygy, Fintype.linearCombination_apply, smul_eq_mul]

/-- The zero tuple is always a syzygy. -/
theorem isSyzygy_zero {R : Type*} [CommRing R] {s : ℕ} (G : Fin s → R) :
    IsSyzygy G 0 := by
  simp [IsSyzygy]

/-- A tuple `(1, -h₁, …, -hₘ)` is a syzygy on `(f, G₁, …, Gₘ)` if and only if
`f = ∑ i, h i * G i` (Section 2, `main.tex:112`). -/
theorem isSyzygy_cons_one_neg_iff {R : Type*} [CommRing R] {m : ℕ}
    (f : R) (G h : Fin m → R) :
    IsSyzygy (Fin.cons f G) (Fin.cons 1 (-h)) ↔ f = ∑ i, h i * G i := by
  unfold IsSyzygy
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact add_neg_eq_zero

end Syzygies

section TruthNotions

/-- Canonical `k`-algebra embedding `k[x] ↪ k[x, t]` adjoining a fresh Rabinowitsch slack variable
`none` while preserving original variables via `Option.some`. -/
noncomputable def embedSlack {σ k : Type*} [CommSemiring k] :
    MvPolynomial σ k →ₐ[k] MvPolynomial (Option σ) k :=
  MvPolynomial.rename Option.some

/-- `embedSlack` maps `X i` to `X (some i)`. -/
@[simp]
theorem embedSlack_X {σ k : Type*} [CommSemiring k] (i : σ) :
    embedSlack (MvPolynomial.X i : MvPolynomial σ k) = MvPolynomial.X (some i) :=
  MvPolynomial.rename_X Option.some i

/-- `embedSlack` fixes constants `C c`. -/
theorem embedSlack_C {σ k : Type*} [CommSemiring k] (c : k) :
    embedSlack (MvPolynomial.C c : MvPolynomial σ k) = MvPolynomial.C c :=
  MvPolynomial.rename_C Option.some c

/-- `embedSlack` is injective. -/
theorem embedSlack_injective {σ k : Type*} [CommSemiring k] :
    Function.Injective (embedSlack (σ := σ) (k := k)) :=
  MvPolynomial.rename_injective Option.some (Option.some_injective σ)

/-- Evaluating `embedSlack p` at `y : Option σ → k` equals evaluating `p` at `y ∘ some`. -/
theorem eval_embedSlack {σ k : Type*} [CommSemiring k] (y : Option σ → k)
    (p : MvPolynomial σ k) :
    MvPolynomial.eval y (embedSlack p) = MvPolynomial.eval (y ∘ Option.some) p := by
  simp [embedSlack, MvPolynomial.eval_rename]

/-- Renaming along `Option.map Option.some` maps `embedSlack p` to `embedSlack (embedSlack p)`. -/
theorem rename_optionMap_embedSlack {σ k : Type*} [CommSemiring k] (p : MvPolynomial σ k) :
    MvPolynomial.rename (Option.map Option.some) (embedSlack p) = embedSlack (embedSlack p) := by
  simp [embedSlack, MvPolynomial.rename_rename, Function.comp_def]

/-- `embedSlack` maps a monomial `monomial s a` to `monomial (s.mapDomain some) a`. -/
theorem embedSlack_monomial {σ k : Type*} [CommSemiring k] (s : σ →₀ ℕ) (a : k) :
    embedSlack (MvPolynomial.monomial s a) = MvPolynomial.monomial (s.mapDomain Option.some) a := by
  simp [embedSlack, MvPolynomial.rename_monomial]

/-- Under `MvPolynomial.optionEquivLeft`, `embedSlack p` becomes the constant polynomial `C p`. -/
theorem optionEquivLeft_embedSlack {σ k : Type*} [CommSemiring k] (p : MvPolynomial σ k) :
    MvPolynomial.optionEquivLeft k σ (embedSlack p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [embedSlack]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp, MvPolynomial.optionEquivLeft_X_some]

/-- The Rabinowitsch negation `T · t - 1` of a thesis polynomial `T` in `k[x, t]`, where `t` is
the slack variable `Option.none` (Section 1, `main.tex:88`). -/
noncomputable def negatedThesis {σ k : Type*} [CommRing k] (T : MvPolynomial σ k) :
    MvPolynomial (Option σ) k :=
  embedSlack T * MvPolynomial.X none - 1

/-- Formula for `negatedThesis T`: `embedSlack T * X none - 1`. -/
theorem negatedThesis_eq {σ k : Type*} [CommRing k] (T : MvPolynomial σ k) :
    negatedThesis T = embedSlack T * MvPolynomial.X none - 1 := by
  rfl

/-- Under `MvPolynomial.optionEquivLeft`, `negatedThesis T` becomes `C T * X - 1`. -/
theorem optionEquivLeft_negatedThesis {σ k : Type*} [CommRing k] (T : MvPolynomial σ k) :
    MvPolynomial.optionEquivLeft k σ (negatedThesis T) =
      Polynomial.C T * Polynomial.X - 1 := by
  rw [negatedThesis_eq, map_sub, map_mul, map_one, optionEquivLeft_embedSlack,
    MvPolynomial.optionEquivLeft_X_none]

/-- The augmented polynomial system `(H₁, …, Hₘ, T · t - 1)` in `k[x, t]` used for proofs by
reductio ad absurdum (Sections 1–2, `main.tex:88, 102, 112`). -/
noncomputable def negatedThesisSystem {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    Fin (m + 1) → MvPolynomial (Option σ) k :=
  Fin.snoc (fun i ↦ embedSlack (H i)) (negatedThesis T)

/-- Entry `i.castSucc` of `negatedThesisSystem H T` is `embedSlack (H i)`. -/
@[simp]
theorem negatedThesisSystem_castSucc {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (i : Fin m) :
    negatedThesisSystem H T i.castSucc = embedSlack (H i) :=
  Fin.snoc_castSucc _ _ i

/-- The final entry `Fin.last m` of `negatedThesisSystem H T` is `negatedThesis T`. -/
@[simp]
theorem negatedThesisSystem_last {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    negatedThesisSystem H T (Fin.last m) = negatedThesis T :=
  Fin.snoc_last _ _

/-- A geometric statement `H ⇒ T` is *formally* (or *symbolically*) *true* if the thesis `T`
belongs to the ideal generated by the hypothesis polynomials `H` (Sections 1–2,
`main.tex:87, 105, 112`). -/
def IsFormallyTrue {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) : Prop :=
  T ∈ Ideal.span (Set.range H)

/-- Ideal-membership characterization of `IsFormallyTrue`. -/
theorem isFormallyTrue_iff_mem_span {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    IsFormallyTrue H T ↔ T ∈ Ideal.span (Set.range H) := by
  rfl

/-- A geometric statement `H ⇒ T` is *geometrically true* if `1` belongs to the ideal in `k[x, t]`
generated by the hypotheses `H` together with the Rabinowitsch negation `T · t - 1` (Sections 1–2,
`main.tex:88, 105, 112`). -/
def IsGeometricallyTrue {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) : Prop :=
  (1 : MvPolynomial (Option σ) k) ∈ Ideal.span (Set.range (negatedThesisSystem H T))

/-- Ideal-membership characterization of `IsGeometricallyTrue`. -/
theorem isGeometricallyTrue_iff_mem_span {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    IsGeometricallyTrue H T ↔
      (1 : MvPolynomial (Option σ) k) ∈ Ideal.span (Set.range (negatedThesisSystem H T)) := by
  rfl

/-- A thesis polynomial `T` vanishes on the common zero locus of `H` over `k` if every point
`x : σ → k` satisfying `H i (x) = 0` for all `i` also satisfies `T (x) = 0` (Section 2,
`main.tex:105`). -/
def VanishesOnZeroLocus {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) : Prop :=
  ∀ x : σ → k, (∀ i, MvPolynomial.eval x (H i) = 0) → MvPolynomial.eval x T = 0

/-- Pointwise characterization of `VanishesOnZeroLocus`. -/
theorem vanishesOnZeroLocus_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    VanishesOnZeroLocus H T ↔
      ∀ x : σ → k, (∀ i, MvPolynomial.eval x (H i) = 0) → MvPolynomial.eval x T = 0 := by
  rfl

end TruthNotions

section ComplexityMeasure

/-- Total degree of a multivariate polynomial taking values in `WithBot ℕ`, with the standard
algebraic convention `polyDegree 0 = ⊥` (`-∞ < 0`, Section 3.1, `main.tex:158`). -/
noncomputable def polyDegree {σ k : Type*} [CommSemiring k] (p : MvPolynomial σ k) : WithBot ℕ := by
  classical exact if p = 0 then ⊥ else (p.totalDegree : WithBot ℕ)

/-- The degree of the zero polynomial is `⊥`. -/
@[simp]
theorem polyDegree_zero {σ k : Type*} [CommSemiring k] :
    polyDegree (0 : MvPolynomial σ k) = ⊥ := by
  classical simp [polyDegree]

/-- The degree of a nonzero polynomial `p` is `(p.totalDegree : WithBot ℕ)`. -/
theorem polyDegree_of_ne_zero {σ k : Type*} [CommSemiring k] {p : MvPolynomial σ k}
    (hp : p ≠ 0) : polyDegree p = (p.totalDegree : WithBot ℕ) := by
  classical simp [polyDegree, hp]

/-- A polynomial has degree `⊥` if and only if it is zero. -/
@[simp]
theorem polyDegree_eq_bot_iff {σ k : Type*} [CommSemiring k] {p : MvPolynomial σ k} :
    polyDegree p = ⊥ ↔ p = 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · simp [polyDegree, hp]

/-- For every natural number `n`, `polyDegree p ≤ n` holds if and only if `p.totalDegree ≤ n`. -/
theorem polyDegree_le_coe_iff {σ k : Type*} [CommSemiring k] {p : MvPolynomial σ k} {n : ℕ} :
    polyDegree p ≤ (n : WithBot ℕ) ↔ p.totalDegree ≤ n := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · simp [polyDegree, hp]

/-- Constant polynomials have `polyDegree ≤ 0`. -/
theorem polyDegree_C_le {σ k : Type*} [CommSemiring k] (c : k) :
    polyDegree (MvPolynomial.C c : MvPolynomial σ k) ≤ (0 : ℕ) := by
  rw [polyDegree_le_coe_iff]
  simp

/-- Every variable `X i` has `polyDegree ≤ 1`. -/
theorem polyDegree_X_le {σ k : Type*} [CommSemiring k] (i : σ) :
    polyDegree (MvPolynomial.X i : MvPolynomial σ k) ≤ (1 : ℕ) := by
  rw [polyDegree_le_coe_iff]
  rcases subsingleton_or_nontrivial k with _ | _
  · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ k) 0]
  · simp

/-- Negation preserves `polyDegree`. -/
@[simp]
theorem polyDegree_neg {σ k : Type*} [CommRing k] (p : MvPolynomial σ k) :
    polyDegree (-p) = polyDegree p := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
    simp [polyDegree, hp, hnp, MvPolynomial.totalDegree_neg]

/-- Subadditivity of `polyDegree` under addition. -/
theorem polyDegree_add_le {σ k : Type*} [CommSemiring k] (p q : MvPolynomial σ k) :
    polyDegree (p + q) ≤ max (polyDegree p) (polyDegree q) := by
  classical
  by_cases hpq : p + q = 0
  · simp [hpq]
  · by_cases hp : p = 0
    · simp [hp]
    · by_cases hq : q = 0
      · simp [hq]
      · simp only [polyDegree, hpq, hp, hq, ↓reduceIte]
        exact le_max_iff.mpr ((le_max_iff.mp (MvPolynomial.totalDegree_add p q)).imp
          WithBot.coe_le_coe.mpr WithBot.coe_le_coe.mpr)

/-- Subadditivity of `polyDegree` under subtraction. -/
theorem polyDegree_sub_le {σ k : Type*} [CommRing k] (p q : MvPolynomial σ k) :
    polyDegree (p - q) ≤ max (polyDegree p) (polyDegree q) := by
  rw [sub_eq_add_neg]
  simpa using polyDegree_add_le p (-q)

/-- Subadditivity of `polyDegree` under multiplication. -/
theorem polyDegree_mul_le {σ k : Type*} [CommSemiring k] (p q : MvPolynomial σ k) :
    polyDegree (p * q) ≤ polyDegree p + polyDegree q := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · by_cases hpq : p * q = 0
      · simp [hpq]
      · simp only [polyDegree, hp, hq, hpq, ↓reduceIte]
        exact_mod_cast MvPolynomial.totalDegree_mul p q

/-- `embedSlack` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_embedSlack {σ k : Type*} [CommSemiring k] (p : MvPolynomial σ k) :
    (embedSlack p).totalDegree = p.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_rename_le Option.some p) ?_
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i₀⟩⟩
  · have hp0 : p.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s _ ↦ (Finset.sum_eq_zero fun i _ ↦ isEmptyElim i).le
    omega
  · have hleft : MvPolynomial.rename (Option.elim' i₀ id) (embedSlack p) = p := by
      rw [embedSlack, MvPolynomial.rename_rename]
      change MvPolynomial.rename id p = p
      rw [MvPolynomial.rename_id]
      rfl
    calc
      p.totalDegree = (MvPolynomial.rename (Option.elim' i₀ id) (embedSlack p)).totalDegree := by
        rw [hleft]
      _ ≤ (embedSlack p).totalDegree := MvPolynomial.totalDegree_rename_le _ _

/-- `embedSlack` preserves `polyDegree`. -/
@[simp]
theorem polyDegree_embedSlack {σ k : Type*} [CommSemiring k] (p : MvPolynomial σ k) :
    polyDegree (embedSlack p) = polyDegree p := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · have he : embedSlack p ≠ 0 := by
      intro h
      exact hp (embedSlack_injective (by simpa using h))
    simp [polyDegree, hp, he]

/-- A polynomial with `polyDegree p ≤ 0` is constant (`p = C (p.coeff 0)`). -/
theorem eq_C_coeff_zero_of_polyDegree_le_zero {σ k : Type*} [CommSemiring k]
    {p : MvPolynomial σ k} (hp : polyDegree p ≤ (0 : ℕ)) :
    p = MvPolynomial.C (p.coeff 0) := by
  rw [polyDegree_le_coe_iff, Nat.le_zero] at hp
  exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp

/-- The maximum degree among the components of a polynomial tuple `S : Fin s → MvPolynomial σ k`,
taking value `⊥` when `S = 0` (Section 3, `main.tex:144, 158`). -/
noncomputable def syzygyDegree {σ k : Type*} [CommSemiring k] {s : ℕ}
    (S : Fin s → MvPolynomial σ k) : WithBot ℕ :=
  Finset.univ.sup fun i ↦ polyDegree (S i)

/-- The zero tuple has `syzygyDegree 0 = ⊥`. -/
@[simp]
theorem syzygyDegree_zero {σ k : Type*} [CommSemiring k] {s : ℕ} :
    syzygyDegree (0 : Fin s → MvPolynomial σ k) = ⊥ := by
  simp [syzygyDegree]

/-- `syzygyDegree S ≤ d` iff every component `S i` has `polyDegree (S i) ≤ d`. -/
theorem syzygyDegree_le_iff {σ k : Type*} [CommSemiring k] {s : ℕ}
    {S : Fin s → MvPolynomial σ k} {d : WithBot ℕ} :
    syzygyDegree S ≤ d ↔ ∀ i, polyDegree (S i) ≤ d := by
  simp [syzygyDegree]

/-- For a natural number `n`, `syzygyDegree S ≤ n` iff every component has `totalDegree ≤ n`. -/
theorem syzygyDegree_le_coe_iff {σ k : Type*} [CommSemiring k] {s : ℕ}
    {S : Fin s → MvPolynomial σ k} {n : ℕ} :
    syzygyDegree S ≤ (n : WithBot ℕ) ↔ ∀ i, (S i).totalDegree ≤ n := by
  simp [syzygyDegree_le_iff, polyDegree_le_coe_iff]

/-- Every component degree is bounded above by `syzygyDegree S`. -/
theorem polyDegree_apply_le_syzygyDegree {σ k : Type*} [CommSemiring k] {s : ℕ}
    (S : Fin s → MvPolynomial σ k) (i : Fin s) :
    polyDegree (S i) ≤ syzygyDegree S :=
  syzygyDegree_le_iff.mp le_rfl i

/-- `syzygyDegree S = ⊥` iff `S = 0`. -/
@[simp]
theorem syzygyDegree_eq_bot_iff {σ k : Type*} [CommSemiring k] {s : ℕ}
    {S : Fin s → MvPolynomial σ k} :
    syzygyDegree S = ⊥ ↔ S = 0 := by
  rw [← le_bot_iff, syzygyDegree_le_iff]
  simp [funext_iff]

/-- Negation preserves `syzygyDegree`. -/
@[simp]
theorem syzygyDegree_neg {σ k : Type*} [CommRing k] {s : ℕ}
    (S : Fin s → MvPolynomial σ k) :
    syzygyDegree (-S) = syzygyDegree S := by
  simp [syzygyDegree]

/-- `H ⇒ T` admits a direct polynomial combination of degree at most `d` if `T = ∑ i, h i * H i`
for some tuple `h` of multipliers with `syzygyDegree h ≤ d` (Section 3, `main.tex:144`). -/
def HasDirectSyzygyOfDegree {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (d : WithBot ℕ) : Prop :=
  ∃ h : Fin m → MvPolynomial σ k, T = ∑ i, h i * H i ∧ syzygyDegree h ≤ d

/-- Characterization of `HasDirectSyzygyOfDegree`. -/
theorem hasDirectSyzygyOfDegree_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (d : WithBot ℕ) :
    HasDirectSyzygyOfDegree H T d ↔
      ∃ h : Fin m → MvPolynomial σ k, T = ∑ i, h i * H i ∧ syzygyDegree h ≤ d := by
  rfl

/-- `H ⇒ T` admits a refutation (Rabinowitsch) combination of degree at most `d` if `1` is a
polynomial combination of `negatedThesisSystem H T` with multiplier tuple of degree at most `d`
(Section 3, `main.tex:144`). -/
def HasRefutationSyzygyOfDegree {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (d : WithBot ℕ) : Prop :=
  ∃ h : Fin (m + 1) → MvPolynomial (Option σ) k,
    1 = ∑ i, h i * negatedThesisSystem H T i ∧ syzygyDegree h ≤ d

/-- Characterization of `HasRefutationSyzygyOfDegree`. -/
theorem hasRefutationSyzygyOfDegree_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (d : WithBot ℕ) :
    HasRefutationSyzygyOfDegree H T d ↔
      ∃ h : Fin (m + 1) → MvPolynomial (Option σ) k,
        1 = ∑ i, h i * negatedThesisSystem H T i ∧ syzygyDegree h ≤ d := by
  rfl

/-- Monotonicity of `HasDirectSyzygyOfDegree` in the degree bound. -/
theorem HasDirectSyzygyOfDegree.mono {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k} {d₁ d₂ : WithBot ℕ}
    (h : HasDirectSyzygyOfDegree H T d₁) (hle : d₁ ≤ d₂) :
    HasDirectSyzygyOfDegree H T d₂ := by
  rcases h with ⟨s, hs, hdeg⟩
  exact ⟨s, hs, hdeg.trans hle⟩

/-- Monotonicity of `HasRefutationSyzygyOfDegree` in the degree bound. -/
theorem HasRefutationSyzygyOfDegree.mono {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k} {d₁ d₂ : WithBot ℕ}
    (h : HasRefutationSyzygyOfDegree H T d₁) (hle : d₁ ≤ d₂) :
    HasRefutationSyzygyOfDegree H T d₂ := by
  rcases h with ⟨s, hs, hdeg⟩
  exact ⟨s, hs, hdeg.trans hle⟩

/-- Exact minimum degree of a direct syzygy expressing `T` as a combination of `H`, in
`WithTop (WithBot ℕ)`: `⊥` when `T = 0`, `↑(↑d)` for minimum degree `d : ℕ`, and `⊤` when `T` is
not formally true (Section 3, `main.tex:144, 158`). -/
noncomputable def directComplexity {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) : WithTop (WithBot ℕ) := by
  classical
  exact if HasDirectSyzygyOfDegree H T ⊥ then
    ((⊥ : WithBot ℕ) : WithTop (WithBot ℕ))
  else if h : ∃ n : ℕ, HasDirectSyzygyOfDegree H T n then
    ((Nat.find h : WithBot ℕ) : WithTop (WithBot ℕ))
  else
    ⊤

/-- Exact minimum degree of a refutation syzygy expressing `1` as a combination of `H` and
`T · t - 1`, in `WithTop (WithBot ℕ)`: `⊥` only in the trivial ring, `↑(↑d)` for minimum degree
`d : ℕ`, and `⊤` when `H ⇒ T` is not geometrically true (Section 3, `main.tex:144`). -/
noncomputable def refutationComplexity {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) : WithTop (WithBot ℕ) := by
  classical
  exact if HasRefutationSyzygyOfDegree H T ⊥ then
    ((⊥ : WithBot ℕ) : WithTop (WithBot ℕ))
  else if h : ∃ n : ℕ, HasRefutationSyzygyOfDegree H T n then
    ((Nat.find h : WithBot ℕ) : WithTop (WithBot ℕ))
  else
    ⊤

private lemma mem_ideal_span_range_iff_aux {R : Type*} [CommRing R] {m : ℕ}
    (G : Fin m → R) (f : R) :
    f ∈ Ideal.span (Set.range G) ↔ ∃ h : Fin m → R, f = ∑ i, h i * G i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, by simpa [smul_eq_mul] using hh.symm⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, by simpa [smul_eq_mul] using hh.symm⟩

/-- `HasDirectSyzygyOfDegree H T ⊥` holds if and only if `T = 0` (Section 3.1, `main.tex:158`). -/
theorem hasDirectSyzygyOfDegree_bot_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    HasDirectSyzygyOfDegree H T ⊥ ↔ T = 0 := by
  constructor
  · rintro ⟨h, hT, hdeg⟩
    have h0 : h = 0 := syzygyDegree_eq_bot_iff.mp (le_bot_iff.mp hdeg)
    simp [hT, h0]
  · intro hT
    exact ⟨0, by simp [hT], by simp⟩

/-- `HasDirectSyzygyOfDegree H T n` for some `n : ℕ` is equivalent to `IsFormallyTrue H T`. -/
theorem exists_hasDirectSyzygyOfDegree_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    (∃ n : ℕ, HasDirectSyzygyOfDegree H T n) ↔ IsFormallyTrue H T := by
  rw [isFormallyTrue_iff_mem_span, mem_ideal_span_range_iff_aux]
  constructor
  · rintro ⟨_, h, hT, _⟩
    exact ⟨h, hT⟩
  · rintro ⟨h, hT⟩
    refine ⟨Finset.univ.sup fun i ↦ (h i).totalDegree, h, hT, ?_⟩
    rw [syzygyDegree_le_coe_iff]
    intro i
    exact Finset.le_sup (f := fun j ↦ (h j).totalDegree) (Finset.mem_univ i)

/-- `HasRefutationSyzygyOfDegree H T n` for some `n : ℕ` is equivalent to
`IsGeometricallyTrue H T`. -/
theorem exists_hasRefutationSyzygyOfDegree_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    (∃ n : ℕ, HasRefutationSyzygyOfDegree H T n) ↔ IsGeometricallyTrue H T := by
  rw [isGeometricallyTrue_iff_mem_span, mem_ideal_span_range_iff_aux]
  constructor
  · rintro ⟨_, h, h1, _⟩
    exact ⟨h, h1⟩
  · rintro ⟨h, h1⟩
    refine ⟨Finset.univ.sup fun i ↦ (h i).totalDegree, h, h1, ?_⟩
    rw [syzygyDegree_le_coe_iff]
    intro i
    exact Finset.le_sup (f := fun j ↦ (h j).totalDegree) (Finset.mem_univ i)

/-- `directComplexity H T = ⊥` (the degree of the zero polynomial) if and only if `T = 0`
(Section 3.1, `main.tex:158`). -/
theorem directComplexity_eq_bot_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    directComplexity H T = ((⊥ : WithBot ℕ) : WithTop (WithBot ℕ)) ↔ T = 0 := by
  classical
  unfold directComplexity
  by_cases hbot : HasDirectSyzygyOfDegree H T ⊥
  · simp only [hbot, ↓reduceIte]
    exact iff_of_true trivial ((hasDirectSyzygyOfDegree_bot_iff H T).mp hbot)
  · simp only [hbot, ↓reduceIte]
    have hT : T ≠ 0 := fun h0 ↦ hbot ((hasDirectSyzygyOfDegree_bot_iff H T).mpr h0)
    by_cases hex : ∃ n : ℕ, HasDirectSyzygyOfDegree H T n
    · simp only [hex, ↓reduceDIte]
      refine iff_of_false ?_ hT
      intro h
      exact WithBot.coe_ne_bot (WithTop.coe_injective h)
    · simp only [hex, ↓reduceDIte]
      exact iff_of_false WithTop.top_ne_coe hT

/-- `directComplexity H T < ⊤` if and only if `H ⇒ T` is formally true. -/
theorem directComplexity_lt_top_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    directComplexity H T < ⊤ ↔ IsFormallyTrue H T := by
  classical
  unfold directComplexity
  by_cases hbot : HasDirectSyzygyOfDegree H T ⊥
  · simp only [hbot, ↓reduceIte]
    have hT0 : T = 0 := (hasDirectSyzygyOfDegree_bot_iff H T).mp hbot
    refine iff_of_true (WithTop.coe_lt_top _) ?_
    rw [isFormallyTrue_iff_mem_span, hT0]
    exact Submodule.zero_mem _
  · simp only [hbot, ↓reduceIte]
    by_cases hex : ∃ n : ℕ, HasDirectSyzygyOfDegree H T n
    · simp only [hex, ↓reduceDIte]
      exact iff_of_true (WithTop.coe_lt_top _) ((exists_hasDirectSyzygyOfDegree_iff H T).mp hex)
    · simp only [hex, ↓reduceDIte]
      exact iff_of_false (lt_irrefl _) (mt (exists_hasDirectSyzygyOfDegree_iff H T).mpr hex)

/-- `refutationComplexity H T < ⊤` if and only if `H ⇒ T` is geometrically true. -/
theorem refutationComplexity_lt_top_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    refutationComplexity H T < ⊤ ↔ IsGeometricallyTrue H T := by
  classical
  unfold refutationComplexity
  by_cases hbot : HasRefutationSyzygyOfDegree H T ⊥
  · simp only [hbot, ↓reduceIte]
    have h10 : (1 : MvPolynomial (Option σ) k) = 0 := by
      rcases hbot with ⟨h, h1, hdeg⟩
      have h0 : h = 0 := syzygyDegree_eq_bot_iff.mp (le_bot_iff.mp hdeg)
      simpa [h0] using h1
    refine iff_of_true (WithTop.coe_lt_top _) ?_
    rw [isGeometricallyTrue_iff_mem_span, h10]
    exact Submodule.zero_mem _
  · simp only [hbot, ↓reduceIte]
    by_cases hex : ∃ n : ℕ, HasRefutationSyzygyOfDegree H T n
    · simp only [hex, ↓reduceDIte]
      exact iff_of_true (WithTop.coe_lt_top _) ((exists_hasRefutationSyzygyOfDegree_iff H T).mp hex)
    · simp only [hex, ↓reduceDIte]
      exact iff_of_false (lt_irrefl _) (mt (exists_hasRefutationSyzygyOfDegree_iff H T).mpr hex)

/-- Exact characterization of `directComplexity H T = n` for a natural number `n`: `T ≠ 0`, `T`
admits a direct syzygy of degree `≤ n`, and no direct syzygy of degree `< n` exists. -/
theorem directComplexity_eq_coe_iff {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (n : ℕ) :
    directComplexity H T = ((n : WithBot ℕ) : WithTop (WithBot ℕ)) ↔
      T ≠ 0 ∧ HasDirectSyzygyOfDegree H T n ∧ ∀ d < n, ¬ HasDirectSyzygyOfDegree H T d := by
  classical
  unfold directComplexity
  by_cases hbot : HasDirectSyzygyOfDegree H T ⊥
  · simp only [hbot, ↓reduceIte]
    have hT0 : T = 0 := (hasDirectSyzygyOfDegree_bot_iff H T).mp hbot
    refine iff_of_false ?_ (by simp [hT0])
    intro h
    exact WithBot.bot_ne_coe (WithTop.coe_injective h)
  · simp only [hbot, ↓reduceIte]
    have hT : T ≠ 0 := fun h0 ↦ hbot ((hasDirectSyzygyOfDegree_bot_iff H T).mpr h0)
    by_cases hex : ∃ d : ℕ, HasDirectSyzygyOfDegree H T d
    · simp only [hex, ↓reduceDIte, WithTop.coe_eq_coe, Nat.cast_inj, Nat.find_eq_iff, hT,
        ne_eq, not_false_eq_true, true_and]
    · simp only [hex, ↓reduceDIte]
      refine iff_of_false WithTop.top_ne_coe ?_
      rintro ⟨_, hn, _⟩
      exact hex ⟨n, hn⟩

/-- Exact characterization of `refutationComplexity H T = n` for a natural number `n` over a
nontrivial ring `k`: `1` admits a refutation syzygy of degree `≤ n` and none of degree `< n`. -/
theorem refutationComplexity_eq_coe_iff {σ k : Type*} [CommRing k] [Nontrivial k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (n : ℕ) :
    refutationComplexity H T = ((n : WithBot ℕ) : WithTop (WithBot ℕ)) ↔
      HasRefutationSyzygyOfDegree H T n ∧ ∀ d < n, ¬ HasRefutationSyzygyOfDegree H T d := by
  classical
  unfold refutationComplexity
  have hbot : ¬ HasRefutationSyzygyOfDegree H T ⊥ := by
    rintro ⟨h, h1, hdeg⟩
    have h0 : h = 0 := syzygyDegree_eq_bot_iff.mp (le_bot_iff.mp hdeg)
    simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
    exact one_ne_zero h1
  simp only [hbot, ↓reduceIte]
  by_cases hex : ∃ d : ℕ, HasRefutationSyzygyOfDegree H T d
  · simp only [hex, ↓reduceDIte, WithTop.coe_eq_coe, Nat.cast_inj, Nat.find_eq_iff]
  · simp only [hex, ↓reduceDIte]
    refine iff_of_false WithTop.top_ne_coe ?_
    rintro ⟨hn, _⟩
    exact hex ⟨n, hn⟩

/-- Monotonicity of `directComplexity` under any implication between degree-bounded direct syzygy
predicates. -/
theorem directComplexity_le_of_imp {σ₁ σ₂ k : Type*} [CommRing k] {m₁ m₂ : ℕ}
    {H₁ : Fin m₁ → MvPolynomial σ₁ k} {T₁ : MvPolynomial σ₁ k}
    {H₂ : Fin m₂ → MvPolynomial σ₂ k} {T₂ : MvPolynomial σ₂ k}
    (himp : ∀ d : WithBot ℕ, HasDirectSyzygyOfDegree H₁ T₁ d → HasDirectSyzygyOfDegree H₂ T₂ d) :
    directComplexity H₂ T₂ ≤ directComplexity H₁ T₁ := by
  classical
  unfold directComplexity
  by_cases hbot₁ : HasDirectSyzygyOfDegree H₁ T₁ ⊥
  · simp only [hbot₁, himp ⊥ hbot₁, ↓reduceIte, le_rfl]
  · simp only [hbot₁, ↓reduceIte]
    by_cases hex₁ : ∃ n : ℕ, HasDirectSyzygyOfDegree H₁ T₁ n
    · simp only [hex₁, ↓reduceDIte]
      have hex₂ : ∃ n : ℕ, HasDirectSyzygyOfDegree H₂ T₂ n :=
        let ⟨n, hn⟩ := hex₁
        ⟨n, himp n hn⟩
      by_cases hbot₂ : HasDirectSyzygyOfDegree H₂ T₂ ⊥
      · simp only [hbot₂, ↓reduceIte]
        exact WithTop.coe_le_coe.mpr bot_le
      · simp only [hbot₂, ↓reduceIte, hex₂, ↓reduceDIte, WithTop.coe_le_coe, Nat.cast_le]
        exact Nat.find_min' hex₂ (himp _ (Nat.find_spec hex₁))
    · simp only [hex₁, ↓reduceDIte, le_top]

/-- Monotonicity of `refutationComplexity` under any implication between degree-bounded refutation
syzygy predicates. -/
theorem refutationComplexity_le_of_imp {σ₁ σ₂ k : Type*} [CommRing k] {m₁ m₂ : ℕ}
    {H₁ : Fin m₁ → MvPolynomial σ₁ k} {T₁ : MvPolynomial σ₁ k}
    {H₂ : Fin m₂ → MvPolynomial σ₂ k} {T₂ : MvPolynomial σ₂ k}
    (himp : ∀ d : WithBot ℕ,
      HasRefutationSyzygyOfDegree H₁ T₁ d → HasRefutationSyzygyOfDegree H₂ T₂ d) :
    refutationComplexity H₂ T₂ ≤ refutationComplexity H₁ T₁ := by
  classical
  unfold refutationComplexity
  by_cases hbot₁ : HasRefutationSyzygyOfDegree H₁ T₁ ⊥
  · simp only [hbot₁, himp ⊥ hbot₁, ↓reduceIte, le_rfl]
  · simp only [hbot₁, ↓reduceIte]
    by_cases hex₁ : ∃ n : ℕ, HasRefutationSyzygyOfDegree H₁ T₁ n
    · simp only [hex₁, ↓reduceDIte]
      have hex₂ : ∃ n : ℕ, HasRefutationSyzygyOfDegree H₂ T₂ n :=
        let ⟨n, hn⟩ := hex₁
        ⟨n, himp n hn⟩
      by_cases hbot₂ : HasRefutationSyzygyOfDegree H₂ T₂ ⊥
      · simp only [hbot₂, ↓reduceIte]
        exact WithTop.coe_le_coe.mpr bot_le
      · simp only [hbot₂, ↓reduceIte, hex₂, ↓reduceDIte, WithTop.coe_le_coe, Nat.cast_le]
        exact Nat.find_min' hex₂ (himp _ (Nat.find_spec hex₁))
    · simp only [hex₁, ↓reduceDIte, le_top]

end ComplexityMeasure

end Papers.arxiv_2401_11900
