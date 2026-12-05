module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Ordered power-sum polynomials, product sparsification, and commutative transformation

This module proves three core algebraic results from `arXiv:2411.06569` unconditionally under
standard Lean axioms:

1. **Claim `ord-pow-sum-c-nc`** (`main.tex:426-429`, Appendix F `main.tex:1705-1709`, and
   Remark `k-ord-coeff-comm-polys`, `main.tex:430-433`): over any commutative semiring `R`,
   abelianizing an `s`-ordered power-sum polynomial `g ∈ FreeAlgebra R (Fin s)` to
   `MvPolynomial (Fin s) R` preserves non-zeroness (`isOrderedPowerSum_abelianize_ne_zero_iff`).
2. **Lemma `poly-proj`** (*Product Sparsification Lemma*, `main.tex:766-770`, Appendix B
   `main.tex:1191-1265`, generalized to arbitrary `k`-ordered power-sum polynomials per
   Remark `prod-spars-gen`, `main.tex:772-775`): for any nonzero sum of `s` products of `D₂`
   homogeneous `k`-ordered power-sum polynomials `∑ i, β i • ∏ j, Q i j ≠ 0`, there exists a
   subset `J ⊆ Fin D₂` of cardinality `#J ≤ s - 1` such that keeping factors at `j ∈ J`
   non-commutative and treating factors at `j ∉ J` as commutative preserves non-zeroness
   (`product_sparsification`). This also implies product sparsification for homogeneous linear
   forms (`linearForm_product_sparsification`, [AJMR19] Lemma 6.2).
3. **Lemma `com-conversion`** (*Step 3: Commutative Transformation*, `main.tex:826-832`,
   Appendix C `main.tex:1306-1415`, generalized per Remark `com-trans-gen`, `main.tex:834-837`):
   a sum of products of `b` `k`-ordered power-sum polynomials is mapped injectively into a
   commutative polynomial in `b * k` variables by a deterministic `(b * k)`-state substitution
   automaton (`stepThreeAutomaton`), preserving non-zeroness (`com_conversion`).
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

private theorem list_ofFn_eq_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

private theorem list_prod_map_finRange {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  rw [← list_ofFn_eq_map_finRange, List.prod_ofFn]

/-! ### Part 1: Abelianization of `s`-ordered power-sum polynomials (Claim `ord-pow-sum-c-nc`) -/

/-- The abelianization `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] MvPolynomial X R`,
sending each non-commuting variable `ι R x` to the commuting variable `MvPolynomial.X x`. -/
noncomputable def abelianize {R X : Type*} [CommSemiring R] :
    FreeAlgebra R X →ₐ[R] MvPolynomial X R :=
  FreeAlgebra.lift R MvPolynomial.X

/-- Abelianizing `ι R x` yields `MvPolynomial.X x`. -/
@[simp] theorem abelianize_ι {R X : Type*} [CommSemiring R] (x : X) :
    abelianize (FreeAlgebra.ι R x) = MvPolynomial.X x :=
  FreeAlgebra.lift_ι_apply MvPolynomial.X x

/-- The letter-multiplicity Finsupp of a word `w : FreeMonoid X`. -/
noncomputable def wordDegree {X : Type*} (w : FreeMonoid X) : X →₀ ℕ :=
  (w.toList.map fun x => Finsupp.single x 1).sum

/-- `wordDegree` is additive on word concatenation. -/
theorem wordDegree_mul {X : Type*} (u v : FreeMonoid X) :
    wordDegree (u * v) = wordDegree u + wordDegree v := by
  simp [wordDegree, FreeMonoid.toList_mul]

/-- `wordDegree` of a single letter `of x` is `Finsupp.single x 1`. -/
@[simp] theorem wordDegree_of {X : Type*} (x : X) :
    wordDegree (FreeMonoid.of x) = Finsupp.single x 1 := by
  simp [wordDegree]

/-- `wordDegree` of the empty word is `0`. -/
@[simp] theorem wordDegree_one {X : Type*} : wordDegree (1 : FreeMonoid X) = 0 := by
  simp [wordDegree]

/-- `wordDegree` of a letter power `(of x) ^ m` is `Finsupp.single x m`. -/
@[simp] theorem wordDegree_of_pow {X : Type*} (x : X) (m : ℕ) :
    wordDegree ((FreeMonoid.of x) ^ m) = Finsupp.single x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, wordDegree_mul, ih, wordDegree_of, ← Finsupp.single_add]

/-- The `wordDegree` of `orderedWord e` evaluates to `e i` at every index `i : Fin s`. -/
theorem wordDegree_orderedWord {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    wordDegree (orderedWord e) i = e i := by
  have hprod : ∀ l : List (FreeMonoid (Fin s)),
      wordDegree l.prod = (l.map wordDegree).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => rw [List.prod_cons, wordDegree_mul, ih, List.map_cons, List.sum_cons]
  rw [orderedWord_eq_prod, hprod, List.map_ofFn]
  simp_rw [Function.comp_def, wordDegree_of_pow]
  rw [List.sum_ofFn]
  change Finsupp.applyAddHom i (∑ j : Fin s, Finsupp.single j (e j)) = e i
  rw [map_sum]
  simp [Finsupp.applyAddHom_apply, Finsupp.single_apply]

/-- Distinct exponent tuples yield distinct ordered words. -/
theorem orderedWord_injective {s : ℕ} : Function.Injective (@orderedWord s) := by
  intro e₁ e₂ h
  funext i
  have hi := congrArg (fun w => wordDegree w i) h
  simpa [wordDegree_orderedWord] using hi

/-- Abelianizing a non-commutative monomial produces `MvPolynomial.monomial (wordDegree w) 1`. -/
theorem abelianize_monomial {R X : Type*} [CommSemiring R] (w : FreeMonoid X) :
    abelianize (FreeMonoid.lift (FreeAlgebra.ι R) w : FreeAlgebra R X) =
      MvPolynomial.monomial (wordDegree w) (1 : R) := by
  have h : ∀ l : List X,
      abelianize (FreeMonoid.lift (FreeAlgebra.ι R) (FreeMonoid.ofList l) : FreeAlgebra R X) =
        MvPolynomial.monomial (wordDegree (FreeMonoid.ofList l)) (1 : R) := by
    intro l
    induction l with
    | nil => simp [MvPolynomial.monomial_zero']
    | cons x xs ih =>
      rw [FreeMonoid.ofList_cons, map_mul, map_mul, FreeMonoid.lift_eval_of, abelianize_ι, ih,
        wordDegree_mul, wordDegree_of, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [← FreeMonoid.ofList_toList w]
  exact h w.toList

/-- Support finset of a non-commutative polynomial `g : FreeAlgebra R X`. -/
noncomputable def wordSupport {R X : Type*} [CommSemiring R] (g : FreeAlgebra R X) :
    Finset (FreeMonoid X) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff.support

/-- Membership in `wordSupport g` is equivalent to having nonzero coefficient. -/
theorem mem_wordSupport {R X : Type*} [CommSemiring R] {g : FreeAlgebra R X}
    {w : FreeMonoid X} : w ∈ wordSupport g ↔ FreeAlgebra.coeff w g ≠ 0 := by
  simp [wordSupport, FreeAlgebra.coeff_def, Finsupp.mem_support_iff]

/-- Expansion of any element of `FreeAlgebra R X` as a finite sum of its monomials. -/
theorem freeAlgebra_eq_sum_monomials {R X : Type*} [CommSemiring R] (g : FreeAlgebra R X) :
    g = ∑ w ∈ wordSupport g,
      FreeAlgebra.coeff w g • (FreeMonoid.lift (FreeAlgebra.ι R) w : FreeAlgebra R X) := by
  classical
  apply FreeAlgebra.ext_coeff
  intro w
  rw [map_sum]
  simp_rw [map_smul, FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hw
  · rfl
  · rw [mem_wordSupport, not_not] at hw
    exact hw

/-- For an `s`-ordered power-sum polynomial `g`, the coefficient of `orderedWord e` in `g` equals
the coefficient of the corresponding commutative monomial in `abelianize g`. -/
theorem coeff_abelianize_of_isOrderedPowerSum {R : Type*} [CommSemiring R] {s : ℕ}
    {g : FreeAlgebra R (Fin s)} (hg : IsOrderedPowerSum g) (e : Fin s → ℕ) :
    (abelianize g).coeff (wordDegree (orderedWord e)) =
      FreeAlgebra.coeff (orderedWord e) g := by
  classical
  conv_lhs => rw [freeAlgebra_eq_sum_monomials g]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [map_smul, abelianize_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have huniq : ∀ w ∈ wordSupport g,
      wordDegree w = wordDegree (orderedWord e) ↔ w = orderedWord e := by
    intro w hw
    constructor
    · intro hdeg
      obtain ⟨e', rfl⟩ := (isOrderedWord_iff w).mp
        ((isOrderedPowerSum_iff g).mp hg w (mem_wordSupport.mp hw))
      congr 1
      funext i
      have hi := congrArg (fun f : Fin s →₀ ℕ => f i) hdeg
      simpa [wordDegree_orderedWord] using hi
    · rintro rfl; rfl
  rw [Finset.sum_congr rfl fun w hw => by rw [if_congr (huniq w hw) rfl rfl]]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [mem_wordSupport, not_not] at hmem
    exact hmem.symm

/-- **Claim `ord-pow-sum-c-nc`** (`main.tex:426-429`, Appendix F `main.tex:1705-1709`, and
Remark `k-ord-coeff-comm-polys`, `main.tex:430-433`): an `s`-ordered power-sum polynomial `g` over
any commutative semiring `R` is nonzero if and only if its commutative image `abelianize g` is
nonzero. -/
theorem isOrderedPowerSum_abelianize_ne_zero_iff {R : Type*} [CommSemiring R] {s : ℕ}
    {g : FreeAlgebra R (Fin s)} (hg : IsOrderedPowerSum g) :
    g ≠ 0 ↔ abelianize g ≠ 0 := by
  constructor
  · intro hne hab
    obtain ⟨w, hw⟩ := FreeAlgebra.exists_coeff_ne_zero hne
    obtain ⟨e, rfl⟩ := (isOrderedWord_iff w).mp ((isOrderedPowerSum_iff g).mp hg w hw)
    have hc := coeff_abelianize_of_isOrderedPowerSum hg e
    rw [hab] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact hw hc.symm
  · intro hne h0
    rw [h0, map_zero] at hne
    exact hne rfl

/-- Zero is an `s`-ordered power-sum polynomial. -/
theorem isOrderedPowerSum_zero {R : Type*} [CommSemiring R] {s : ℕ} :
    IsOrderedPowerSum (0 : FreeAlgebra R (Fin s)) := by
  rw [isOrderedPowerSum_iff]
  intro w hw
  simp at hw

/-- Sums of `s`-ordered power-sum polynomials are `s`-ordered power-sum polynomials. -/
theorem IsOrderedPowerSum.add {R : Type*} [CommSemiring R] {s : ℕ}
    {f g : FreeAlgebra R (Fin s)} (hf : IsOrderedPowerSum f) (hg : IsOrderedPowerSum g) :
    IsOrderedPowerSum (f + g) := by
  rw [isOrderedPowerSum_iff] at hf hg ⊢
  intro w hw
  rw [map_add] at hw
  by_cases h1 : FreeAlgebra.coeff w f ≠ 0
  · exact hf w h1
  · push Not at h1
    rw [h1, zero_add] at hw
    exact hg w hw

/-- Scalar multiples of `s`-ordered power-sum polynomials are `s`-ordered power-sum polynomials. -/
theorem IsOrderedPowerSum.smul {R : Type*} [CommSemiring R] {s : ℕ}
    (c : R) {g : FreeAlgebra R (Fin s)} (hg : IsOrderedPowerSum g) :
    IsOrderedPowerSum (c • g) := by
  rw [isOrderedPowerSum_iff] at hg ⊢
  intro w hw
  rw [map_smul, smul_eq_mul] at hw
  exact hg w (right_ne_zero_of_mul hw)

/-- Any variable `ι R x` is an `s`-ordered power-sum polynomial. -/
theorem isOrderedPowerSum_ι {R : Type*} [CommSemiring R] {s : ℕ} (x : Fin s) :
    IsOrderedPowerSum (FreeAlgebra.ι R x) := by
  classical
  rw [isOrderedPowerSum_iff]
  intro w hw
  rw [FreeAlgebra.coeff_ι, Finsupp.single_apply] at hw
  have hwx : FreeMonoid.of x = w := by
    by_contra hne
    simp [hne] at hw
  subst hwx
  rw [isOrderedWord_iff]
  refine ⟨fun i => if i = x then 1 else 0, ?_⟩
  rw [orderedWord_eq_prod]
  have hprod : ∀ l : List (Fin s), x ∈ l → l.Nodup →
      (l.map fun i => (FreeMonoid.of i) ^ (if i = x then 1 else 0)).prod = FreeMonoid.of x := by
    intro l hx hnd
    induction l with
    | nil => simp at hx
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons]
      by_cases hax : a = x
      · subst hax
        have htail : (t.map fun i => (FreeMonoid.of i) ^ (if i = a then 1 else 0)).prod = 1 := by
          refine List.prod_eq_one fun y hy => ?_
          rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
          have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
          simp [hba]
        simp only [↓reduceIte, pow_one, htail, mul_one]
      · have hxt : x ∈ t := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact (hax rfl).elim
          · exact hmem
        simp only [hax, ↓reduceIte, pow_zero, one_mul]
        exact ih hxt hnd.2
  rw [list_ofFn_eq_map_finRange]
  exact (hprod (List.finRange s) (List.mem_finRange x) (List.nodup_finRange s)).symm

/-- Every homogeneous linear form `∑ i, c i • ι R i` is an `s`-ordered power-sum polynomial. -/
theorem isOrderedPowerSum_linearForm {R : Type*} [CommSemiring R] {s : ℕ} (c : Fin s → R) :
    IsOrderedPowerSum (∑ i : Fin s, c i • FreeAlgebra.ι R i) := by
  have hsum : ∀ t : Finset (Fin s), IsOrderedPowerSum (∑ i ∈ t, c i • FreeAlgebra.ι R i) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simpa using isOrderedPowerSum_zero (R := R) (s := s)
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact ((isOrderedPowerSum_ι a).smul (c a)).add ih
  exact hsum Finset.univ

/-! ### Part 2: Product Sparsification Lemma (Lemma `poly-proj`, `main.tex:766-770`, Appendix B) -/

/-- Lift a non-commutative polynomial over `K` into `FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)`
by embedding scalar coefficients via `MvPolynomial.C`. -/
noncomputable def liftToCommScalars {K : Type*} [CommSemiring K] {k : ℕ} :
    FreeAlgebra K (Fin k) →ₐ[K] FreeAlgebra (MvPolynomial (Fin k) K) (Fin k) :=
  FreeAlgebra.lift K (FreeAlgebra.ι (MvPolynomial (Fin k) K))

/-- Lifting a word monomial preserves the word. -/
theorem liftToCommScalars_monomial {K : Type*} [CommSemiring K] {k : ℕ} (w : FreeMonoid (Fin k)) :
    liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) w : FreeAlgebra K (Fin k)) =
      (FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) w :
        FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)) := by
  have h : ∀ l : List (Fin k),
      liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofList l) :
          FreeAlgebra K (Fin k)) =
        FreeMonoid.lift (FreeAlgebra.ι (MvPolynomial (Fin k) K)) (FreeMonoid.ofList l) := by
    intro l
    induction l with
    | nil => simp [liftToCommScalars]
    | cons x xs ih =>
      rw [FreeMonoid.ofList_cons, map_mul, map_mul, map_mul]
      rw [FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih]
      simp [liftToCommScalars]
  rw [← FreeMonoid.ofList_toList w]
  exact h w.toList

/-- Coefficients of `liftToCommScalars f` are `MvPolynomial.C` of the coefficients of `f`. -/
theorem coeff_liftToCommScalars {K : Type*} [CommSemiring K] {k : ℕ}
    (w : FreeMonoid (Fin k)) (f : FreeAlgebra K (Fin k)) :
    FreeAlgebra.coeff w (liftToCommScalars f) = MvPolynomial.C (FreeAlgebra.coeff w f) := by
  classical
  conv_lhs => rw [freeAlgebra_eq_sum_monomials f]
  rw [map_sum, map_sum]
  have hterm : ∀ x ∈ wordSupport f,
      FreeAlgebra.coeff w (liftToCommScalars
        (FreeAlgebra.coeff x f • (FreeMonoid.lift (FreeAlgebra.ι K) x : FreeAlgebra K (Fin k)))) =
      if x = w then MvPolynomial.C (FreeAlgebra.coeff x f) else 0 := by
    intro x _
    rw [map_smul, liftToCommScalars_monomial,
      ← algebraMap_smul (MvPolynomial (Fin k) K), map_smul, FreeAlgebra.coeff_lift_ι,
      smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hw
  · rfl
  · rw [mem_wordSupport, not_not] at hw
    rw [hw, map_zero]

/-- `liftToCommScalars` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_liftToCommScalars {K : Type*} [CommSemiring K] {k d : ℕ}
    {f : FreeAlgebra K (Fin k)} (hf : f.IsHomogeneous d) :
    (liftToCommScalars f).IsHomogeneous d := by
  intro w hw
  rw [coeff_liftToCommScalars] at hw
  exact hf w (fun h0 => hw (by rw [h0, map_zero]))

/-- Given a product of `D₂` polynomials `Q : Fin D₂ → FreeAlgebra K (Fin k)` and a chosen subset
`J : Finset (Fin D₂)` of non-commutative positions, `sparsifyProd Q J` treats factors at `j ∈ J`
as non-commutative and factors at `j ∉ J` as commutative in `MvPolynomial (Fin k) K`
(`main.tex:792, 1206`). -/
noncomputable def sparsifyProd {K : Type*} [CommSemiring K] {k D₂ : ℕ}
    (Q : Fin D₂ → FreeAlgebra K (Fin k)) (J : Finset (Fin D₂)) :
    FreeAlgebra (MvPolynomial (Fin k) K) (Fin k) :=
  (List.ofFn fun j : Fin D₂ =>
    if j ∈ J then liftToCommScalars (Q j)
    else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (Q j))).prod

/-- Explicit `List.ofFn` product formula for `sparsifyProd`. -/
theorem sparsifyProd_eq_prod {K : Type*} [CommSemiring K] {k D₂ : ℕ}
    (Q : Fin D₂ → FreeAlgebra K (Fin k)) (J : Finset (Fin D₂)) :
    sparsifyProd Q J =
      (List.ofFn fun j : Fin D₂ =>
        if j ∈ J then liftToCommScalars (Q j)
        else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (Q j))).prod := by
  rw [sparsifyProd]

/-- Factoring out the commutative part of `sparsifyProd`: all `j ∉ J` factors pull out as a scalar
product in `MvPolynomial (Fin k) K` (`main.tex:792, 1206`). -/
theorem sparsifyProd_eq_smul {K : Type*} [CommSemiring K] {k D₂ : ℕ}
    (Q : Fin D₂ → FreeAlgebra K (Fin k)) (J : Finset (Fin D₂)) :
    sparsifyProd Q J =
      (∏ j ∈ Finset.univ with j ∉ J, abelianize (Q j)) •
        (List.ofFn fun j : Fin D₂ => if j ∈ J then liftToCommScalars (Q j) else 1).prod := by
  have hgen : ∀ l : List (Fin D₂),
      (l.map fun j => if j ∈ J then liftToCommScalars (Q j)
        else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (Q j))).prod =
      (((l.filter fun j => decide (j ∉ J)).map fun j => abelianize (Q j)).prod) •
        (l.map fun j => if j ∈ J then liftToCommScalars (Q j) else 1).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.filter_cons]
      by_cases ha : a ∈ J
      · simp [ha, Algebra.mul_smul_comm]
      · simp only [ha, ↓reduceIte, not_false_eq_true, decide_true, List.map_cons, List.prod_cons,
          one_mul]
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
  have hlist : ∀ l : List (Fin D₂), l.Nodup →
      (((l.filter fun j => decide (j ∉ J)).map fun j => abelianize (Q j)).prod) =
        ∏ j ∈ l.toFinset, if j ∉ J then abelianize (Q j) else 1 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.prod_insert (by simp [hnd.1]), List.filter_cons]
      by_cases ha : a ∈ J
      · simp only [ha, not_true_eq_false, decide_false, ↓reduceIte, one_mul]
        exact ih hnd.2
      · simp only [ha, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
        rw [ih hnd.2]
  rw [sparsifyProd, list_ofFn_eq_map_finRange, hgen, ← list_ofFn_eq_map_finRange]
  have hfin : (List.finRange D₂).toFinset = Finset.univ := by ext x; simp
  have hcomm : (((List.finRange D₂).filter fun j => decide (j ∉ J)).map
      fun j => abelianize (Q j)).prod = ∏ j ∈ Finset.univ with j ∉ J, abelianize (Q j) := by
    rw [hlist _ (List.nodup_finRange D₂), hfin, Finset.prod_filter]
  rw [hcomm]

/-- Splitting a list product of length `D₂` at position `j₀ : Fin D₂`. -/
private theorem list_ofFn_prod_split {A : Type*} [Monoid A] {D₂ : ℕ}
    (f : Fin D₂ → A) (j₀ : Fin D₂) :
    (List.ofFn f).prod =
      (List.ofFn fun t : Fin j₀.1 => f ⟨t.1, Nat.lt_trans t.2 j₀.2⟩).prod *
      f j₀ *
      (List.ofFn fun t : Fin (D₂ - j₀.1 - 1) => f ⟨j₀.1 + 1 + t.1, by omega⟩).prod := by
  have hsplit : List.ofFn f =
      (List.ofFn fun t : Fin j₀.1 => f ⟨t.1, Nat.lt_trans t.2 j₀.2⟩) ++
      ([f j₀] ++ List.ofFn fun t : Fin (D₂ - j₀.1 - 1) => f ⟨j₀.1 + 1 + t.1, by omega⟩) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases hlt : i < j₀.1
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.cons_append, List.nil_append]
      by_cases heq : i = j₀.1
      · subst heq
        simp
      · obtain ⟨d, hd⟩ : ∃ d, i - j₀.1 = d + 1 := ⟨i - j₀.1 - 1, by omega⟩
        simp only [hd, List.getElem_cons_succ, List.getElem_ofFn]
        congr 1
        ext
        dsimp only
        omega
  rw [hsplit, List.prod_append, List.prod_append, List.prod_singleton, mul_assoc]

/-- Scaling every factor in `sparsifyProd` scales the whole sparsified product. -/
private theorem sparsifyProd_smul_factor {K : Type*} [CommSemiring K] {k D₂ : ℕ}
    (Q : Fin D₂ → FreeAlgebra K (Fin k)) (c : Fin D₂ → K) (J : Finset (Fin D₂)) :
    sparsifyProd (fun j => c j • Q j) J =
      (∏ j : Fin D₂, c j) • sparsifyProd Q J := by
  have hgen : ∀ l : List (Fin D₂),
      (l.map fun j => if j ∈ J then liftToCommScalars (c j • Q j)
        else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (c j • Q j))).prod =
      (l.map c).prod •
        (l.map fun j => if j ∈ J then liftToCommScalars (Q j)
          else algebraMap (MvPolynomial (Fin k) K) _ (abelianize (Q j))).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons]
      by_cases ha : a ∈ J
      · simp only [ha, ↓reduceIte, map_smul, smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          mul_comm]
      · simp only [ha, ↓reduceIte, map_smul]
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, ← Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
  rw [sparsifyProd, sparsifyProd, list_ofFn_eq_map_finRange, list_ofFn_eq_map_finRange, hgen,
    list_prod_map_finRange]

/-- Core inductive engine for **Lemma `poly-proj`** (*Product Sparsification Lemma*,
`main.tex:766-770`, Appendix B `main.tex:1191-1265`, generalized to arbitrary `k`-ordered
power-sum polynomials per Remark `prod-spars-gen`, `main.tex:772-775`). -/
theorem product_sparsification_weighted {K : Type*} [Field K] {k s D₂ : ℕ}
    {deg : Fin D₂ → ℕ}
    (β : Fin s → K) (Q : Fin s → Fin D₂ → FreeAlgebra K (Fin k))
    (hord : ∀ i j, IsOrderedPowerSum (Q i j))
    (hhom : ∀ i j, (Q i j).IsHomogeneous (deg j))
    (hne : ∑ i : Fin s, β i • (List.ofFn fun j => Q i j).prod ≠ 0) :
    ∃ J : Finset (Fin D₂), #J ≤ s - 1 ∧
      ∑ i : Fin s, β i • sparsifyProd (Q i) J ≠ 0 := by
  classical
  induction s using Nat.strong_induction_on generalizing D₂ with
  | ind s ih =>
    cases s with
    | zero => simp at hne
    | succ s' =>
      by_cases hzero : ∃ i₀ : Fin (s' + 1), β i₀ = 0 ∨ ∃ j : Fin D₂, Q i₀ j = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        have hterm0 : β i₀ • (List.ofFn fun j => Q i₀ j).prod = 0 := by
          rcases hi₀ with hβ | ⟨j, hj⟩
          · simp [hβ]
          · have hmem : (0 : FreeAlgebra K (Fin k)) ∈ List.ofFn fun j' => Q i₀ j' := by
              rw [List.mem_ofFn]; exact ⟨j, hj⟩
            rw [List.prod_eq_zero hmem, smul_zero]
        have hsp0 : ∀ J : Finset (Fin D₂), β i₀ • sparsifyProd (Q i₀) J = 0 := by
          intro J
          rcases hi₀ with hβ | ⟨j, hj⟩
          · simp [hβ]
          · have hmem : (0 : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)) ∈
                List.ofFn fun j' => if j' ∈ J then liftToCommScalars (Q i₀ j')
                  else algebraMap _ _ (abelianize (Q i₀ j')) := by
              rw [List.mem_ofFn]
              refine ⟨j, ?_⟩
              split_ifs <;> simp [hj]
            rw [sparsifyProd, List.prod_eq_zero hmem, smul_zero]
        let e := i₀.succAbove
        have hsum_drop : ∑ i : Fin s', β (e i) • (List.ofFn fun j => Q (e i) j).prod =
            ∑ i : Fin (s' + 1), β i • (List.ofFn fun j => Q i j).prod := by
          rw [Fin.sum_univ_succAbove _ i₀, hterm0, zero_add]
        obtain ⟨J, hJcard, hJne⟩ := ih s' (Nat.lt_succ_self s') (deg := deg)
          (fun i => β (e i)) (fun i => Q (e i))
          (fun i j => hord (e i) j) (fun i j => hhom (e i) j) (hsum_drop.symm ▸ hne)
        refine ⟨J, hJcard.trans (by omega), ?_⟩
        rw [Fin.sum_univ_succAbove _ i₀, hsp0 J, zero_add]
        exact hJne
      · push Not at hzero
        have hQne : ∀ i j, Q i j ≠ 0 := fun i j => (hzero i).2 j
        let i0 : Fin (s' + 1) := ⟨0, Nat.zero_lt_succ s'⟩
        by_cases hdep : ∀ j : Fin D₂, ∀ i : Fin (s' + 1), ∃ c : K, Q i j = c • Q i0 j
        · choose c hc using hdep
          have hP : ∀ i, (List.ofFn fun j => Q i j).prod =
              (∏ j : Fin D₂, c j i) • (List.ofFn fun j => Q i0 j).prod := by
            intro i
            have h1 : ∀ l : List (Fin D₂),
                (l.map fun j => Q i j).prod = (l.map fun j => c j i).prod •
                  (l.map fun j => Q i0 j).prod := by
              intro l
              induction l with
              | nil => simp
              | cons a t iht =>
                rw [List.map_cons, List.prod_cons, hc a i, iht, List.map_cons, List.prod_cons,
                  List.map_cons, List.prod_cons, smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
                  mul_comm]
            rw [list_ofFn_eq_map_finRange, list_ofFn_eq_map_finRange, h1, list_prod_map_finRange]
          have hsum_eq : ∑ i : Fin (s' + 1), β i • (List.ofFn fun j => Q i j).prod =
              (∑ i : Fin (s' + 1), β i * ∏ j : Fin D₂, c j i) •
                (List.ofFn fun j => Q i0 j).prod := by
            rw [Finset.sum_congr rfl fun i _ => by rw [hP i, smul_smul], ← Finset.sum_smul]
          have hα : ∑ i : Fin (s' + 1), β i * ∏ j : Fin D₂, c j i ≠ 0 := by
            intro h0
            rw [h0, zero_smul] at hsum_eq
            exact hne hsum_eq
          refine ⟨∅, by simp, ?_⟩
          have hsp : ∀ i, sparsifyProd (Q i) ∅ =
              (∏ j : Fin D₂, c j i) • sparsifyProd (Q i0) ∅ := by
            intro i
            have hq : Q i = fun j => c j i • Q i0 j := funext fun j => hc j i
            rw [hq, sparsifyProd_smul_factor]
          rw [Finset.sum_congr rfl fun i _ => by rw [hsp i, smul_smul], ← Finset.sum_smul]
          rw [sparsifyProd_eq_smul]
          have hprod_one : (List.ofFn fun _ : Fin D₂ =>
              (1 : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k))).prod = 1 := by
            rw [List.ofFn_const, List.prod_replicate, one_pow]
          have hfilt : (Finset.univ.filter fun j : Fin D₂ => j ∉ (∅ : Finset (Fin D₂))) =
              Finset.univ := by ext j; simp
          have hif_one : (List.ofFn fun j : Fin D₂ =>
              if j ∈ (∅ : Finset (Fin D₂)) then liftToCommScalars (Q i0 j) else 1).prod = 1 := by
            simpa only [Finset.notMem_empty, ↓reduceIte] using hprod_one
          rw [hfilt, hif_one]
          have hcomm_ne : ∏ j : Fin D₂, abelianize (Q i0 j) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro j _
            exact (isOrderedPowerSum_abelianize_ne_zero_iff (hord i0 j)).mp (hQne i0 j)
          intro h0
          rw [← algebraMap_smul (MvPolynomial (Fin k) K), smul_smul] at h0
          have hc1 := congrArg (FreeAlgebra.coeff (1 : FreeMonoid (Fin k))) h0
          rw [map_zero, map_smul, FreeAlgebra.coeff_one, Finsupp.single_eq_same,
            smul_eq_mul, mul_one, mul_eq_zero] at hc1
          rcases hc1 with hα0 | hcomm0
          · exact hα (MvPolynomial.C_eq_zero.mp hα0)
          · exact hcomm_ne hcomm0
        · push Not at hdep
          have hex : ∃ n : ℕ, ∃ hn : n < D₂, ∃ i : Fin (s' + 1),
              ∀ c : K, Q i ⟨n, hn⟩ ≠ c • Q i0 ⟨n, hn⟩ := by
            obtain ⟨j, i, hi⟩ := hdep
            exact ⟨j.1, j.2, i, hi⟩
          let n₀ := Nat.find hex
          obtain ⟨hn₀, i_ind, hi_ind⟩ := Nat.find_spec hex
          let j₀ : Fin D₂ := ⟨n₀, hn₀⟩
          have hmin : ∀ j : Fin D₂, j.1 < n₀ → ∀ i : Fin (s' + 1), ∃ c : K, Q i j = c • Q i0 j := by
            intro j hj
            have hnot := Nat.find_min hex hj
            push Not at hnot
            exact hnot j.2
          choose c_pref hc_pref using hmin
          obtain ⟨S_set, hSsub, hSspan, hSind⟩ :=
            exists_linearIndependent K (Set.range fun i : Fin (s' + 1) => Q i j₀)
          have hSfin : S_set.Finite := (Set.finite_range _).subset hSsub
          choose pick hpick using fun v : S_set => hSsub v.2
          let S : Finset (Fin (s' + 1)) := hSfin.toFinset.attach.image fun v =>
            pick ⟨v.1, hSfin.mem_toFinset.mp v.2⟩
          have hQ_S_inj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, Q r₁ j₀ = Q r₂ j₀ → r₁ = r₂ := by
            intro r₁ hr₁ r₂ hr₂ heq
            simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hr₁ hr₂
            obtain ⟨v₁, hv₁, rfl⟩ := hr₁
            obtain ⟨v₂, hv₂, rfl⟩ := hr₂
            have h1 := hpick ⟨v₁, hSfin.mem_toFinset.mp hv₁⟩
            have h2 := hpick ⟨v₂, hSfin.mem_toFinset.mp hv₂⟩
            have hv : v₁ = v₂ := h1.symm.trans (heq.trans h2)
            subst hv; rfl
          have hS_linInd : LinearIndependent K (fun r : S => Q r.1 j₀) := by
            have hcomp : (fun r : S => Q r.1 j₀) =
                (fun v : S_set => v.1) ∘
                (fun r : S => ⟨Q r.1 j₀, by
                  have hr := r.2
                  simp only [S, Finset.mem_image, Finset.mem_attach, true_and,
                    Subtype.exists] at hr
                  obtain ⟨v, hv, hrv⟩ := hr
                  have h1 := hpick ⟨v, hSfin.mem_toFinset.mp hv⟩
                  dsimp only at h1
                  rw [← hrv, h1]
                  exact hSfin.mem_toFinset.mp hv⟩) := rfl
            rw [hcomp]
            refine hSind.comp _ ?_
            intro r₁ r₂ heq
            exact Subtype.ext (hQ_S_inj r₁.1 r₁.2 r₂.1 r₂.2 (congrArg Subtype.val heq))
          have hS_span_eq : Submodule.span K (Set.range fun r : S => Q r.1 j₀) =
              Submodule.span K (Set.range fun i : Fin (s' + 1) => Q i j₀) := by
            rw [← hSspan]
            congr 1
            ext v
            simp only [Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨r, hr, rfl⟩
              simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hr
              obtain ⟨w, hw, rfl⟩ := hr
              have h1 := hpick ⟨w, hSfin.mem_toFinset.mp hw⟩
              dsimp only at h1
              rw [h1]
              exact hSfin.mem_toFinset.mp hw
            · intro hv
              refine ⟨pick ⟨v, hv⟩, ?_, hpick ⟨v, hv⟩⟩
              simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨v, hSfin.mem_toFinset.mpr hv, rfl⟩
          have hScard_ge : 2 ≤ #S := by
            by_contra hlt2
            have hle1 : #S ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
            · rw [Finset.card_eq_zero] at h0
              have hmem : Q i0 j₀ ∈ Submodule.span K (Set.range fun r : S => Q r.1 j₀) := by
                rw [hS_span_eq]; exact Submodule.subset_span ⟨i0, rfl⟩
              have hempty : (Set.range fun r : S => Q r.1 j₀) = ∅ := by
                ext x; simp [h0]
              rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
              exact hQne i0 j₀ hmem
            · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
              have hmem_all : ∀ i : Fin (s' + 1), ∃ a : K, Q i j₀ = a • Q r₀ j₀ := by
                intro i
                have hmem : Q i j₀ ∈ Submodule.span K (Set.range fun r : S => Q r.1 j₀) := by
                  rw [hS_span_eq]; exact Submodule.subset_span ⟨i, rfl⟩
                have hset : (Set.range fun r : S => Q r.1 j₀) = {Q r₀ j₀} := by
                  ext x; simp [hr₀, eq_comm]
                rw [hset, Submodule.mem_span_singleton] at hmem
                obtain ⟨a, ha⟩ := hmem
                exact ⟨a, ha.symm⟩
              obtain ⟨a₀, ha₀⟩ := hmem_all i0
              have ha₀_ne : a₀ ≠ 0 := by
                intro h0; rw [h0, zero_smul] at ha₀; exact hQne i0 j₀ ha₀
              obtain ⟨a₁, ha₁⟩ := hmem_all i_ind
              exact hi_ind (a₁ * a₀⁻¹) (by
                rw [ha₁, ha₀, smul_smul, mul_assoc, inv_mul_cancel₀ ha₀_ne, mul_one])
          have hcoeff_ex : ∀ i : Fin (s' + 1), ∃ α : Fin (s' + 1) → K,
              Q i j₀ = ∑ r ∈ S, α r • Q r j₀ ∧
              (i ∈ S → ∀ r ∈ S, α r = if r = i then 1 else 0) := by
            intro i
            by_cases hiS : i ∈ S
            · refine ⟨fun r => if r = i then 1 else 0, ?_, fun _ _ _ => rfl⟩
              simp [hiS]
            · have hmem : Q i j₀ ∈ Submodule.span K (Set.range fun r : S => Q r.1 j₀) := by
                rw [hS_span_eq]; exact Submodule.subset_span ⟨i, rfl⟩
              rw [Submodule.mem_span_range_iff_exists_fun] at hmem
              obtain ⟨f, hf⟩ := hmem
              refine ⟨fun r => if hr : r ∈ S then f ⟨r, hr⟩ else 0, ?_, fun h => (hiS h).elim⟩
              rw [← hf, ← Finset.sum_attach S (fun r => (if hr : r ∈ S then f ⟨r, hr⟩ else 0) •
                Q r j₀)]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp [r.2]
          choose α hα hαS using hcoeff_ex
          let pref : FreeAlgebra K (Fin k) :=
            (List.ofFn fun t : Fin n₀ => Q i0 ⟨t.1, Nat.lt_trans t.2 hn₀⟩).prod
          let cP : Fin (s' + 1) → K := fun i =>
            ∏ t : Fin n₀, c_pref ⟨t.1, Nat.lt_trans t.2 hn₀⟩ t.2 i
          have hpref_eq : ∀ i,
              (List.ofFn fun t : Fin n₀ => Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩).prod =
                cP i • pref := by
            intro i
            have h1 : ∀ l : List (Fin n₀),
                (l.map fun t => Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩).prod =
                (l.map fun t => c_pref ⟨t.1, Nat.lt_trans t.2 hn₀⟩ t.2 i).prod •
                  (l.map fun t => Q i0 ⟨t.1, Nat.lt_trans t.2 hn₀⟩).prod := by
              intro l
              induction l with
              | nil => simp
              | cons a t iht =>
                rw [List.map_cons, List.prod_cons, hc_pref ⟨a.1, Nat.lt_trans a.2 hn₀⟩ a.2 i,
                  iht, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
                  smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
            rw [list_ofFn_eq_map_finRange, h1, list_prod_map_finRange,
              ← list_ofFn_eq_map_finRange]
          let D₂' := D₂ - n₀ - 1
          let Q_suf : Fin (s' + 1) → Fin D₂' → FreeAlgebra K (Fin k) :=
            fun i t => Q i ⟨n₀ + 1 + t.1, by omega⟩
          let deg_suf : Fin D₂' → ℕ := fun t => deg ⟨n₀ + 1 + t.1, by omega⟩
          let sufProd : Fin (s' + 1) → FreeAlgebra K (Fin k) :=
            fun i => (List.ofFn fun t : Fin D₂' => Q_suf i t).prod
          let P_dbl : Fin (s' + 1) → FreeAlgebra K (Fin k) :=
            fun r => ∑ i : Fin (s' + 1), (β i * cP i * α i r) • sufProd i
          have hdecomp : ∑ i : Fin (s' + 1), β i • (List.ofFn fun j => Q i j).prod =
              pref * ∑ r ∈ S, Q r j₀ * P_dbl r := by
            rw [Finset.mul_sum]
            have h1 : ∀ i : Fin (s' + 1),
                β i • (List.ofFn fun j => Q i j).prod =
                  ∑ r ∈ S, pref * (Q r j₀ * ((β i * cP i * α i r) • sufProd i)) := by
              intro i
              rw [list_ofFn_prod_split (Q i) j₀, hpref_eq i, hα i]
              simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
                Finset.smul_sum, smul_smul, mul_assoc]
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [P_dbl, Finset.mul_sum]
          have hex_r₀ : ∃ r₀ ∈ S, P_dbl r₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            have h0 : pref * ∑ r ∈ S, Q r j₀ * P_dbl r = 0 := by
              rw [Finset.sum_eq_zero fun r hr => by rw [hall r hr, mul_zero], mul_zero]
            exact hne (hdecomp.trans h0)
          obtain ⟨r₀, hr₀S, hP_dbl_ne⟩ := hex_r₀
          let T : Finset (Fin (s' + 1)) := insert r₀ Sᶜ
          have hT_card : #T ≤ s' := by
            have hle : #T ≤ 1 + #Sᶜ := by
              calc #T ≤ #Sᶜ + 1 := Finset.card_insert_le r₀ Sᶜ
                _ = 1 + #Sᶜ := Nat.add_comm _ _
            have hcompl : #S + #Sᶜ = s' + 1 := by
              rw [Finset.card_add_card_compl, Fintype.card_fin]
            omega
          have hP_dbl_eq_T : P_dbl r₀ =
              ∑ i ∈ T, (β i * cP i * α i r₀) • sufProd i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ T) fun i _ hiT => ?_
            have hiS : i ∈ S := by
              by_contra hnot
              exact hiT (Finset.mem_insert_of_mem (Finset.mem_compl.mpr hnot))
            have hir : r₀ ≠ i := fun heq => hiT (heq ▸ Finset.mem_insert_self r₀ Sᶜ)
            rw [hαS i hiS r₀ hr₀S]
            simp [hir]
          let eT : Fin (#T) ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
          have hT_sum_ne :
              ∑ a : Fin (#T), (β (eT a).1 * cP (eT a).1 * α (eT a).1 r₀) •
                (List.ofFn fun t : Fin D₂' => Q_suf (eT a).1 t).prod ≠ 0 := by
            have heq : ∑ a : Fin (#T), (β (eT a).1 * cP (eT a).1 * α (eT a).1 r₀) •
                (List.ofFn fun t : Fin D₂' => Q_suf (eT a).1 t).prod = P_dbl r₀ := by
              rw [hP_dbl_eq_T, ← Finset.sum_attach T]
              exact Fintype.sum_equiv eT _ _ fun _ => rfl
            rwa [heq]
          obtain ⟨J', hJ'card, hJ'ne⟩ := ih (#T) (Nat.lt_succ_of_le hT_card) (deg := deg_suf)
            (fun a => β (eT a).1 * cP (eT a).1 * α (eT a).1 r₀)
            (fun a => Q_suf (eT a).1)
            (fun a t => hord (eT a).1 ⟨n₀ + 1 + t.1, by omega⟩)
            (fun a t => hhom (eT a).1 ⟨n₀ + 1 + t.1, by omega⟩)
            hT_sum_ne
          let P_dbl_sp : Fin (s' + 1) → FreeAlgebra (MvPolynomial (Fin k) K) (Fin k) :=
            fun r => ∑ i : Fin (s' + 1), (β i * cP i * α i r) • sparsifyProd (Q_suf i) J'
          have hP_dbl_sp_ne : P_dbl_sp r₀ ≠ 0 := by
            have heq : P_dbl_sp r₀ =
                ∑ a : Fin (#T), (β (eT a).1 * cP (eT a).1 * α (eT a).1 r₀) •
                  sparsifyProd (Q_suf (eT a).1) J' := by
              have hsub : P_dbl_sp r₀ =
                  ∑ i ∈ T, (β i * cP i * α i r₀) • sparsifyProd (Q_suf i) J' := by
                symm
                refine Finset.sum_subset (Finset.subset_univ T) fun i _ hiT => ?_
                have hiS : i ∈ S := by
                  by_contra hnot
                  exact hiT (Finset.mem_insert_of_mem (Finset.mem_compl.mpr hnot))
                have hir : r₀ ≠ i := fun heq => hiT (heq ▸ Finset.mem_insert_self r₀ Sᶜ)
                rw [hαS i hiS r₀ hr₀S]
                simp [hir]
              rw [hsub, ← Finset.sum_attach T]
              exact (Fintype.sum_equiv eT _ _ fun _ => rfl).symm
            rwa [heq]
          let liftIdx : Fin D₂' ↪ Fin D₂ :=
            ⟨fun t => ⟨n₀ + 1 + t.1, by omega⟩, fun a b h => by
              ext; have h1 := congrArg Fin.val h; dsimp only at h1; omega⟩
          let J : Finset (Fin D₂) := insert j₀ (J'.map liftIdx)
          have hJ_card : #J ≤ s' := by
            calc #J ≤ #(J'.map liftIdx) + 1 := Finset.card_insert_le _ _
              _ = #J' + 1 := by rw [Finset.card_map]
              _ ≤ (#T - 1) + 1 := Nat.add_le_add_right hJ'card 1
              _ ≤ s' := by
                have hTpos : 1 ≤ #T := Finset.card_pos.mpr ⟨r₀, Finset.mem_insert_self _ _⟩
                omega
          refine ⟨J, by simpa using hJ_card, ?_⟩
          let prefComm : MvPolynomial (Fin k) K :=
            ∏ t : Fin n₀, abelianize (Q i0 ⟨t.1, Nat.lt_trans t.2 hn₀⟩)
          have hprefComm_ne : prefComm ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro t _
            exact (isOrderedPowerSum_abelianize_ne_zero_iff (hord i0 _)).mp (hQne i0 _)
          have hsp_decomp : ∑ i : Fin (s' + 1), β i • sparsifyProd (Q i) J =
              prefComm • ∑ r ∈ S, liftToCommScalars (Q r j₀) * P_dbl_sp r := by
            have hterm : ∀ i : Fin (s' + 1),
                β i • sparsifyProd (Q i) J =
                  prefComm • ∑ r ∈ S, liftToCommScalars (Q r j₀) *
                    ((β i * cP i * α i r) • sparsifyProd (Q_suf i) J') := by
              intro i
              rw [sparsifyProd, list_ofFn_prod_split _ j₀]
              have hpref_notJ : ∀ t : Fin n₀, (⟨t.1, Nat.lt_trans t.2 hn₀⟩ : Fin D₂) ∉ J := by
                intro t ht
                simp only [J, Finset.mem_insert, Finset.mem_map, liftIdx] at ht
                rcases ht with h1 | ⟨u, _, h2⟩
                · have hval := congrArg Fin.val h1; dsimp [j₀] at hval; omega
                · have hval : n₀ + 1 + u.1 = t.1 := congrArg Fin.val h2; omega
              have hj0_inJ : j₀ ∈ J := Finset.mem_insert_self j₀ _
              have hsuf_inJ : ∀ t : Fin D₂', (⟨n₀ + 1 + t.1, by omega⟩ : Fin D₂) ∈ J ↔ t ∈ J' := by
                intro t
                simp only [J, Finset.mem_insert, Finset.mem_map, liftIdx]
                constructor
                · rintro (h1 | ⟨u, hu, h2⟩)
                  · have hval := congrArg Fin.val h1; dsimp [j₀] at hval; omega
                  · have hu_eq : u = t := by
                      ext; have hval : n₀ + 1 + u.1 = n₀ + 1 + t.1 := congrArg Fin.val h2; omega
                    rwa [← hu_eq]
                · intro ht; exact Or.inr ⟨t, ht, rfl⟩
              have hpref_sp : (List.ofFn fun t : Fin n₀ =>
                    if (⟨t.1, Nat.lt_trans t.2 hn₀⟩ : Fin D₂) ∈ J then
                      liftToCommScalars (Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩)
                    else algebraMap (MvPolynomial (Fin k) K) _
                      (abelianize (Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩))).prod =
                  (cP i • prefComm) • (1 : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)) := by
                have h1 : ∀ l : List (Fin n₀),
                    (l.map fun t => algebraMap (MvPolynomial (Fin k) K)
                      (FreeAlgebra (MvPolynomial (Fin k) K) (Fin k))
                      (abelianize (Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩))).prod =
                    ((l.map fun t => c_pref ⟨t.1, Nat.lt_trans t.2 hn₀⟩ t.2 i).prod •
                      (l.map fun t => abelianize (Q i0 ⟨t.1, Nat.lt_trans t.2 hn₀⟩)).prod) •
                      (1 : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)) := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons a t iht =>
                    rw [List.map_cons, List.prod_cons, hc_pref ⟨a.1, Nat.lt_trans a.2 hn₀⟩ a.2 i,
                      map_smul, iht, List.map_cons, List.prod_cons,
                      List.map_cons, List.prod_cons]
                    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
                    congr 1
                    simp only [Algebra.smul_def, map_mul]
                    ring
                have hcongr : (List.ofFn fun t : Fin n₀ =>
                    if (⟨t.1, Nat.lt_trans t.2 hn₀⟩ : Fin D₂) ∈ J then
                      liftToCommScalars (Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩)
                    else algebraMap (MvPolynomial (Fin k) K) _
                      (abelianize (Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩))) =
                    (List.finRange n₀).map fun t => algebraMap (MvPolynomial (Fin k) K) _
                      (abelianize (Q i ⟨t.1, Nat.lt_trans t.2 hn₀⟩)) := by
                  rw [list_ofFn_eq_map_finRange]
                  refine List.map_congr_left fun t _ => ?_
                  simp [hpref_notJ t]
                rw [hcongr, h1, list_prod_map_finRange, list_prod_map_finRange]
              have hsuf_sp : (List.ofFn fun t : Fin D₂' =>
                    if (⟨n₀ + 1 + t.1, by omega⟩ : Fin D₂) ∈ J then
                      liftToCommScalars (Q i ⟨n₀ + 1 + t.1, by omega⟩)
                    else algebraMap (MvPolynomial (Fin k) K) _
                      (abelianize (Q i ⟨n₀ + 1 + t.1, by omega⟩))).prod =
                  sparsifyProd (Q_suf i) J' := by
                rw [sparsifyProd]
                congr 1
                refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
                simp only [List.getElem_ofFn, Q_suf, hsuf_inJ]
              rw [hpref_sp, hsuf_sp, hα i, map_sum]
              simp only [hj0_inJ, ↓reduceIte, map_smul, Finset.mul_sum, Finset.sum_mul,
                smul_mul_assoc, one_mul, mul_smul_comm, Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hscal : ∀ (a b c : K) (p : MvPolynomial (Fin k) K)
                  (x : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)),
                  a • (c • ((b • p) • x)) = p • ((a * b * c) • x) := by
                intro a b c p x
                have hC : ∀ (t : K) (y : FreeAlgebra (MvPolynomial (Fin k) K) (Fin k)),
                    t • y = (MvPolynomial.C t) • y := fun t y =>
                  (algebraMap_smul (MvPolynomial (Fin k) K) t y).symm
                have hCb : algebraMap K (MvPolynomial (Fin k) K) b = MvPolynomial.C b := rfl
                have h2 : MvPolynomial.C a * MvPolynomial.C c * (b • p) =
                    p * MvPolynomial.C (a * b * c) := by
                  simp only [Algebra.smul_def, hCb, map_mul]
                  ring
                rw [hC a, hC c, hC (a * b * c), smul_smul, smul_smul, smul_smul, h2]
              exact hscal (β i) (cP i) (α i r) prefComm _
            simp_rw [hterm, ← Finset.smul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [P_dbl_sp, Finset.mul_sum]
          rw [hsp_decomp]
          have hinner_ne : ∑ r ∈ S, liftToCommScalars (Q r j₀) * P_dbl_sp r ≠ 0 := by
            obtain ⟨v, hv⟩ := FreeAlgebra.exists_coeff_ne_zero hP_dbl_sp_ne
            obtain ⟨μ, hμ⟩ : ∃ μ : Fin k →₀ ℕ,
                (FreeAlgebra.coeff v (P_dbl_sp r₀)).coeff μ ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hv (MvPolynomial.ext _ _ fun m => by
                rw [hall m]
                simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply])
            let w_coeff : S → K := fun r => (FreeAlgebra.coeff v (P_dbl_sp r.1)).coeff μ
            have hw_ne : ∑ r : S, w_coeff r • Q r.1 j₀ ≠ 0 := by
              intro h0
              have hall0 := Fintype.linearIndependent_iff.mp hS_linInd w_coeff h0
              exact hμ (hall0 ⟨r₀, hr₀S⟩)
            obtain ⟨u, hu⟩ := FreeAlgebra.exists_coeff_ne_zero hw_ne
            have hu_len : u.toList.length = deg j₀ := by
              have hhom_sum : (∑ r : S, w_coeff r • Q r.1 j₀).IsHomogeneous (deg j₀) :=
                IsHomogeneous.sum Finset.univ _ fun r _ => (hhom r.1 j₀).smul (w_coeff r)
              exact hhom_sum u hu
            intro hsum0
            have huv := congrArg (fun g => (FreeAlgebra.coeff (u * v) g).coeff μ) hsum0
            rw [map_zero, map_sum, MvPolynomial.coeff_sum] at huv
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at huv
            have hterm_eq : ∀ r ∈ S,
                (FreeAlgebra.coeff (u * v)
                  (liftToCommScalars (Q r j₀) * P_dbl_sp r)).coeff μ =
                FreeAlgebra.coeff u (Q r j₀) *
                  (FreeAlgebra.coeff v (P_dbl_sp r)).coeff μ := by
              intro r _
              rw [FreeAlgebra.coeff_mul_mul_of_isHomogeneous (P_dbl_sp r) u v
                (hu_len ▸ isHomogeneous_liftToCommScalars (hhom r j₀)),
                coeff_liftToCommScalars, MvPolynomial.coeff_C_mul]
            rw [Finset.sum_congr rfl hterm_eq] at huv
            have hlhs : FreeAlgebra.coeff u (∑ r : S, w_coeff r • Q r.1 j₀) =
                ∑ r ∈ S, FreeAlgebra.coeff u (Q r j₀) *
                  (FreeAlgebra.coeff v (P_dbl_sp r)).coeff μ := by
              rw [map_sum, ← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [map_smul, smul_eq_mul, mul_comm]
            exact hu (hlhs.trans huv)
          intro h0
          obtain ⟨w, hw⟩ := FreeAlgebra.exists_coeff_ne_zero hinner_ne
          have hcw := congrArg (FreeAlgebra.coeff w) h0
          rw [map_zero, map_smul, smul_eq_mul, mul_eq_zero] at hcw
          exact hcw.elim hprefComm_ne hw

/-- **Lemma `poly-proj`** (*Product Sparsification Lemma*, `main.tex:766-770`, Appendix B
`main.tex:1191-1265`, generalized to arbitrary `k`-ordered power-sum polynomials per
Remark `prod-spars-gen`, `main.tex:772-775`): for any nonzero sum of `s` products of `D₂`
homogeneous `k`-ordered power-sum polynomials `∑ i, ∏ j, Q i j ≠ 0`, there exists a subset
`J ⊆ Fin D₂` of cardinality `#J ≤ s - 1` keeping non-zeroness when factors in `J` remain
non-commutative and factors outside `J` are treated as commutative. -/
theorem product_sparsification {K : Type*} [Field K] {k s D₂ D₁ : ℕ}
    (Q : Fin s → Fin D₂ → FreeAlgebra K (Fin k))
    (hord : ∀ i j, IsOrderedPowerSum (Q i j))
    (hhom : ∀ i j, (Q i j).IsHomogeneous D₁)
    (hne : ∑ i : Fin s, (List.ofFn fun j => Q i j).prod ≠ 0) :
    ∃ J : Finset (Fin D₂), #J ≤ s - 1 ∧
      ∑ i : Fin s, sparsifyProd (Q i) J ≠ 0 := by
  simpa using product_sparsification_weighted (deg := fun _ => D₁) (fun _ => (1 : K)) Q hord hhom
    (by simpa using hne)

/-- **Product Sparsification for homogeneous linear forms** ([AJMR19] Lemma 6.2, cited at
`main.tex:254, 670, 763`): for any nonzero sum of `s` products of `D` homogeneous linear forms
`∑ i, β i • ∏ j, L i j ≠ 0`, there exists `J ⊆ Fin D` with `#J ≤ s - 1` preserving non-zeroness
when positions in `J` stay non-commutative and positions outside `J` become commutative. -/
theorem linearForm_product_sparsification {K : Type*} [Field K] {n s D : ℕ}
    (β : Fin s → K) (L : Fin s → Fin D → Fin n → K)
    (hne : ∑ i : Fin s, β i •
      (List.ofFn fun j : Fin D => ∑ a : Fin n, L i j a • FreeAlgebra.ι K a).prod ≠ 0) :
    ∃ J : Finset (Fin D), #J ≤ s - 1 ∧
      ∑ i : Fin s, β i • sparsifyProd
        (fun j => ∑ a : Fin n, L i j a • FreeAlgebra.ι K a) J ≠ 0 :=
  product_sparsification_weighted (deg := fun _ => 1) β
    (fun i j => ∑ a : Fin n, L i j a • FreeAlgebra.ι K a)
    (fun i j => isOrderedPowerSum_linearForm (L i j))
    (fun i j => IsHomogeneous.sum Finset.univ _ fun a _ =>
      (isHomogeneous_ι (R := K) a).smul (L i j a))
    hne

/-! ### Part 3: Commutative Transformation (Lemma `com-conversion`, Appendix C) -/

/-- The deterministic `(b * k)`-state substitution automaton of Step 3 (`fig2`,
`main.tex:1359-1415`), generalized to products of `b` `k`-ordered power-sum polynomials
(Remark `com-trans-gen`, `main.tex:834-837`).

States are pairs `(block, idx) : Fin b × Fin k` (total `b * k` states). On reading `ξ_r` from state
`(block, idx)`:
* if `idx ≤ r`, stay in `block`, move to `(block, r)`, and emit commuting variable `w_{block, r}`;
* if `r < idx` and `block + 1 < b`, advance to `(block + 1, r)`, emitting `w_{block + 1, r}`.
On a product of `b` strict `ξ`-patterns (`ℓ_1, ..., ℓ_{k-1} > 0, ℓ_k ≥ 0`), this matches Figure 2
(`main.tex:1361-1396`) with accepting states covering both `ℓ_k > 0` and `ℓ_k = 0`, and handles
arbitrary non-negative exponents `ℓ_j ≥ 0` uniformly. -/
noncomputable def stepThreeAutomaton (K : Type*) [CommSemiring K] (b k : ℕ)
    (hb : 0 < b) (hk : 0 < k) :
    SubstitutionNFA (Fin b × Fin k) (Fin k) (MvPolynomial (Fin b × Fin k) K) where
  mat r := Matrix.of fun p q =>
    if p.2 ≤ r then
      if q = (p.1, r) then MvPolynomial.X (p.1, r) else 0
    else if hlt : p.1.1 + 1 < b then
      if q = (⟨p.1.1 + 1, hlt⟩, r) then MvPolynomial.X (⟨p.1.1 + 1, hlt⟩, r) else 0
    else 0
  start := (⟨0, hb⟩, ⟨0, hk⟩)
  accept := Finset.univ

/-- Deterministic state transition function underlying `stepThreeAutomaton`. -/
def stepThreeStep {b k : ℕ} (p : Fin b × Fin k) (r : Fin k) : Option (Fin b × Fin k) :=
  if p.2 ≤ r then
    some (p.1, r)
  else if hlt : p.1.1 + 1 < b then
    some (⟨p.1.1 + 1, hlt⟩, r)
  else
    none

/-- Run `stepThreeStep` along a list of letters `l : List (Fin k)`, accumulating the commutative
monomial emitted along the unique deterministic path (or `none` if the block count exceeds `b`). -/
noncomputable def stepThreeRun {K : Type*} [CommSemiring K] {b k : ℕ}
    (p : Fin b × Fin k) : List (Fin k) → Option ((Fin b × Fin k) × MvPolynomial (Fin b × Fin k) K)
  | [] => some (p, 1)
  | r :: rs =>
    match stepThreeStep p r with
    | none => none
    | some p' =>
      match stepThreeRun p' rs with
      | none => none
      | some (q, m) => some (q, MvPolynomial.X p' * m)

/-- Matrix evaluation of `stepThreeAutomaton` on any list word equals the deterministic
`stepThreeRun` outcome. -/
theorem stepThreeAutomaton_evalWord {K : Type*} [CommSemiring K] {b k : ℕ}
    (hb : 0 < b) (hk : 0 < k) (l : List (Fin k)) (p q : Fin b × Fin k) :
    (stepThreeAutomaton K b k hb hk).evalWord (FreeMonoid.ofList l) p q =
      match stepThreeRun (K := K) p l with
      | none => 0
      | some (q', m) => if q = q' then m else 0 := by
  induction l generalizing p with
  | nil =>
    rw [FreeMonoid.ofList_nil, SubstitutionNFA.evalWord_one]
    simp only [Matrix.one_apply, stepThreeRun]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  | cons r rs ih =>
    rw [FreeMonoid.ofList_cons, SubstitutionNFA.evalWord_mul, SubstitutionNFA.evalWord_of,
      Matrix.mul_apply]
    simp only [stepThreeRun]
    have hmat : ∀ t : Fin b × Fin k, (stepThreeAutomaton K b k hb hk).mat r p t =
        match stepThreeStep p r with
        | none => 0
        | some p' => if t = p' then MvPolynomial.X p' else 0 := by
      intro t
      simp only [stepThreeAutomaton, Matrix.of_apply, stepThreeStep]
      by_cases h1 : p.2 ≤ r
      · simp [h1]
      · by_cases h2 : p.1.1 + 1 < b <;> simp [h1, h2]
    cases hst : stepThreeStep p r with
    | none =>
      simp only [hmat, hst, zero_mul, Finset.sum_const_zero]
    | some p' =>
      simp only [hmat, hst, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ih p']
      cases stepThreeRun (K := K) p' rs with
      | none => simp
      | some qm =>
        rcases qm with ⟨q', m⟩
        dsimp only
        split_ifs <;> simp

/-- A word `w : FreeMonoid (Fin k)` has at most `b` ascending runs (equivalently, is a product of
`b` ordered words `orderedWord (e 0) * ⋯ * orderedWord (e (b - 1))`). -/
def IsProductOfOrderedWords {b k : ℕ} (w : FreeMonoid (Fin k)) : Prop :=
  ∃ e : Fin b → Fin k → ℕ, w = (List.ofFn fun j : Fin b => orderedWord (e j)).prod

/-- Count strict descents (`a > c`) in a list `l : List (Fin k)` starting after state `idx`. -/
def descentCount {k : ℕ} (idx : Fin k) : List (Fin k) → ℕ
  | [] => 0
  | r :: rs => (if idx ≤ r then 0 else 1) + descentCount r rs

/-- The exponent vector `((block, r) ↦ multiplicity)` emitted by `stepThreeRun` from `(block, idx)`
on list `l`. -/
noncomputable def stepThreeDeg {b k : ℕ} (p : Fin b × Fin k) :
    List (Fin k) → (Fin b × Fin k) →₀ ℕ
  | [] => 0
  | r :: rs =>
    match stepThreeStep p r with
    | none => 0
    | some p' => Finsupp.single p' 1 + stepThreeDeg p' rs

/-- If `p.1.1 + descentCount p.2 l < b`, then `stepThreeRun p l` succeeds and emits the monomial
`MvPolynomial.monomial (stepThreeDeg p l) 1`, ending in block `p.1.1 + descentCount p.2 l`. -/
theorem stepThreeRun_eq_some_of_descentCount_lt {K : Type*} [CommSemiring K] {b k : ℕ}
    (p : Fin b × Fin k) (l : List (Fin k)) (hlt : p.1.1 + descentCount p.2 l < b) :
    ∃ q : Fin b × Fin k, q.1.1 = p.1.1 + descentCount p.2 l ∧
      stepThreeRun (K := K) p l = some (q, MvPolynomial.monomial (stepThreeDeg p l) 1) := by
  induction l generalizing p with
  | nil =>
    exact ⟨p, by simp [descentCount],
      by simp [stepThreeRun, stepThreeDeg, MvPolynomial.monomial_zero']⟩
  | cons r rs ih =>
    simp only [descentCount] at hlt
    by_cases hle : p.2 ≤ r
    · have hstep : stepThreeStep p r = some (p.1, r) := by simp [stepThreeStep, hle]
      have hlt' : p.1.1 + descentCount r rs < b := by simp [hle] at hlt; omega
      obtain ⟨q, hq, hrun⟩ := ih (p.1, r) hlt'
      refine ⟨q, by simp [descentCount, hle, hq], ?_⟩
      simp only [stepThreeRun, stepThreeDeg, hstep, hrun, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
    · have hinc : p.1.1 + 1 < b := by simp [hle] at hlt; omega
      have hstep : stepThreeStep p r = some (⟨p.1.1 + 1, hinc⟩, r) := by
        simp [stepThreeStep, hle, hinc]
      have hlt' : (⟨p.1.1 + 1, hinc⟩ : Fin b).1 + descentCount r rs < b := by
        simp only [hle, ↓reduceIte] at hlt
        dsimp only
        omega
      obtain ⟨q, hq, hrun⟩ := ih (⟨p.1.1 + 1, hinc⟩, r) hlt'
      refine ⟨q, by simp [descentCount, hle, hq]; omega, ?_⟩
      simp only [stepThreeRun, stepThreeDeg, hstep, hrun, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- Every key in the support of `stepThreeDeg p l` has block index `≥ p.1.1`, and if block equals
`p.1.1`, its letter index is `≥ p.2`. -/
private theorem stepThreeDeg_support_ge {b k : ℕ} (p : Fin b × Fin k) (l : List (Fin k))
    (x : Fin b × Fin k) (hx : stepThreeDeg p l x ≠ 0) :
    p.1.1 < x.1.1 ∨ (x.1 = p.1 ∧ p.2 ≤ x.2) := by
  induction l generalizing p with
  | nil => simp [stepThreeDeg] at hx
  | cons r rs ih =>
    simp only [stepThreeDeg] at hx
    cases hst : stepThreeStep p r with
    | none => simp [hst] at hx
    | some p' =>
      rw [hst, Finsupp.add_apply] at hx
      have hp'_ge : p.1.1 < p'.1.1 ∨ (p'.1 = p.1 ∧ p.2 ≤ p'.2) := by
        simp only [stepThreeStep] at hst
        split_ifs at hst with hle hlt
        · injection hst with h; subst h; exact Or.inr ⟨rfl, hle⟩
        · injection hst with h; subst h; exact Or.inl (Nat.lt_succ_self _)
      by_cases h1 : Finsupp.single p' (1 : ℕ) x ≠ 0
      · have hxp : x = p' := by
          by_contra hne
          exact h1 (Finsupp.single_eq_of_ne hne)
        exact hxp ▸ hp'_ge
      · push Not at h1
        rw [h1, zero_add] at hx
        rcases ih p' hx with hgt | ⟨heq, hle⟩
        · rcases hp'_ge with h1' | ⟨heq', _⟩
          · exact Or.inl (Nat.lt_trans h1' hgt)
          · exact Or.inl (heq' ▸ hgt)
        · rcases hp'_ge with h1' | ⟨heq', hle'⟩
          · exact Or.inl (heq ▸ h1')
          · exact Or.inr ⟨heq.trans heq', hle'.trans hle⟩

/-- **Injectivity of `stepThreeDeg`**: two words `l₁, l₂` with fewer than `b` descents that emit
the same commutative monomial in `Fin b × Fin k` must be identical. -/
theorem stepThreeDeg_injective {b k : ℕ} (p : Fin b × Fin k) (l₁ l₂ : List (Fin k))
    (h₁ : p.1.1 + descentCount p.2 l₁ < b) (h₂ : p.1.1 + descentCount p.2 l₂ < b)
    (heq : stepThreeDeg p l₁ = stepThreeDeg p l₂) : l₁ = l₂ := by
  induction l₁ generalizing p l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons r₂ rs₂ =>
      simp only [stepThreeDeg] at heq
      have hst₂ : ∃ p₂', stepThreeStep p r₂ = some p₂' := by
        simp only [stepThreeStep]
        by_cases hle : p.2 ≤ r₂
        · exact ⟨(p.1, r₂), by simp [hle]⟩
        · have hinc : p.1.1 + 1 < b := by simp [descentCount, hle] at h₂; omega
          exact ⟨(⟨p.1.1 + 1, hinc⟩, r₂), by simp [hle, hinc]⟩
      obtain ⟨p₂', hp₂'⟩ := hst₂
      rw [hp₂'] at heq
      have h0 := congrArg (fun f : (Fin b × Fin k) →₀ ℕ => f p₂') heq
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply,
        Finsupp.single_eq_same] at h0
      omega
  | cons r₁ rs₁ ih =>
    cases l₂ with
    | nil =>
      simp only [stepThreeDeg] at heq
      have hst₁ : ∃ p₁', stepThreeStep p r₁ = some p₁' := by
        simp only [stepThreeStep]
        by_cases hle : p.2 ≤ r₁
        · exact ⟨(p.1, r₁), by simp [hle]⟩
        · have hinc : p.1.1 + 1 < b := by simp [descentCount, hle] at h₁; omega
          exact ⟨(⟨p.1.1 + 1, hinc⟩, r₁), by simp [hle, hinc]⟩
      obtain ⟨p₁', hp₁'⟩ := hst₁
      rw [hp₁'] at heq
      have h0 := congrArg (fun f : (Fin b × Fin k) →₀ ℕ => f p₁') heq
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply,
        Finsupp.single_eq_same] at h0
      omega
    | cons r₂ rs₂ =>
      have hst₁ : ∃ p₁', stepThreeStep p r₁ = some p₁' := by
        simp only [stepThreeStep]
        by_cases hle : p.2 ≤ r₁
        · exact ⟨(p.1, r₁), by simp [hle]⟩
        · have hinc : p.1.1 + 1 < b := by simp [descentCount, hle] at h₁; omega
          exact ⟨(⟨p.1.1 + 1, hinc⟩, r₁), by simp [hle, hinc]⟩
      have hst₂ : ∃ p₂', stepThreeStep p r₂ = some p₂' := by
        simp only [stepThreeStep]
        by_cases hle : p.2 ≤ r₂
        · exact ⟨(p.1, r₂), by simp [hle]⟩
        · have hinc : p.1.1 + 1 < b := by simp [descentCount, hle] at h₂; omega
          exact ⟨(⟨p.1.1 + 1, hinc⟩, r₂), by simp [hle, hinc]⟩
      obtain ⟨p₁', hp₁'⟩ := hst₁
      obtain ⟨p₂', hp₂'⟩ := hst₂
      simp only [stepThreeDeg, hp₁', hp₂'] at heq
      have hp1_in : (Finsupp.single p₂' (1 : ℕ) + stepThreeDeg p₂' rs₂) p₁' ≠ 0 := by
        rw [← heq]; simp
      have hp2_in : (Finsupp.single p₁' (1 : ℕ) + stepThreeDeg p₁' rs₁) p₂' ≠ 0 := by
        rw [heq]; simp
      have hle_order : ∀ a c : Fin b × Fin k,
          (Finsupp.single c (1 : ℕ) + stepThreeDeg c rs₂) a ≠ 0 →
          (c.1.1 < a.1.1 ∨ (a.1 = c.1 ∧ c.2 ≤ a.2)) := by
        intro a c ha
        rw [Finsupp.add_apply] at ha
        by_cases h1 : Finsupp.single c (1 : ℕ) a ≠ 0
        · have hac : a = c := by
            by_contra h
            exact h1 (Finsupp.single_eq_of_ne h)
          exact Or.inr ⟨congrArg Prod.fst hac, le_of_eq (congrArg Prod.snd hac).symm⟩
        · push Not at h1
          rw [h1, zero_add] at ha
          exact stepThreeDeg_support_ge c rs₂ a ha
      have hle_order1 : p₁'.1.1 < p₂'.1.1 ∨ (p₂'.1 = p₁'.1 ∧ p₁'.2 ≤ p₂'.2) := by
        rw [Finsupp.add_apply] at hp2_in
        by_cases h1 : Finsupp.single p₁' (1 : ℕ) p₂' ≠ 0
        · have h : p₂' = p₁' := by
            by_contra h
            exact h1 (Finsupp.single_eq_of_ne h)
          exact Or.inr ⟨congrArg Prod.fst h, le_of_eq (congrArg Prod.snd h).symm⟩
        · push Not at h1
          rw [h1, zero_add] at hp2_in
          exact stepThreeDeg_support_ge p₁' rs₁ p₂' hp2_in
      have hle_order2 : p₂'.1.1 < p₁'.1.1 ∨ (p₁'.1 = p₂'.1 ∧ p₂'.2 ≤ p₁'.2) :=
        hle_order p₁' p₂' hp1_in
      have hp_eq : p₁' = p₂' := by
        rcases hle_order1 with hlt1 | ⟨heq1, hle1⟩
        · rcases hle_order2 with hlt2 | ⟨heq2, _⟩
          · omega
          · rw [heq2] at hlt1; exact (Nat.lt_irrefl _ hlt1).elim
        · rcases hle_order2 with hlt2 | ⟨_, hle2⟩
          · rw [heq1] at hlt2; exact (Nat.lt_irrefl _ hlt2).elim
          · exact Prod.ext heq1.symm (le_antisymm hle1 hle2)
      have hr_eq : r₁ = r₂ := by
        have h1 : p₁'.2 = r₁ := by
          simp only [stepThreeStep] at hp₁'
          split_ifs at hp₁' <;> (injection hp₁' with h; simp [← h])
        have h2 : p₂'.2 = r₂ := by
          simp only [stepThreeStep] at hp₂'
          split_ifs at hp₂' <;> (injection hp₂' with h; simp [← h])
        exact h1.symm.trans ((congrArg Prod.snd hp_eq).trans h2)
      subst hr_eq
      have hp_eq' : p₁' = p₂' := Option.some.inj (hp₁'.symm.trans hp₂')
      subst hp_eq'
      have hrs_eq : stepThreeDeg p₁' rs₁ = stepThreeDeg p₁' rs₂ := add_left_cancel heq
      have h1' : p₁'.1.1 + descentCount p₁'.2 rs₁ < b := by
        simp only [stepThreeStep] at hp₁'
        simp only [descentCount] at h₁
        split_ifs at hp₁' with hle hlt
        · injection hp₁' with h; subst h; simp only [hle, ↓reduceIte, zero_add] at h₁; exact h₁
        · injection hp₁' with h; subst h; simp only [hle, ↓reduceIte] at h₁; dsimp only; omega
      have h2' : p₁'.1.1 + descentCount p₁'.2 rs₂ < b := by
        simp only [stepThreeStep] at hp₁'
        simp only [descentCount] at h₂
        split_ifs at hp₁' with hle hlt
        · injection hp₁' with h; subst h; simp only [hle, ↓reduceIte, zero_add] at h₂; exact h₂
        · injection hp₁' with h; subst h; simp only [hle, ↓reduceIte] at h₂; dsimp only; omega
      rw [ih p₁' rs₂ h1' h2' hrs_eq]

/-- `descentCount` of an append `l₁ ++ l₂` is at most
`descentCount idx l₁ + 1 + descentCount 0 l₂`. -/
private theorem descentCount_append_le {k : ℕ} (hk : 0 < k) (idx : Fin k)
    (l₁ l₂ : List (Fin k)) :
    descentCount idx (l₁ ++ l₂) ≤ descentCount idx l₁ + 1 + descentCount ⟨0, hk⟩ l₂ := by
  induction l₁ generalizing idx with
  | nil =>
    cases l₂ with
    | nil => simp [descentCount]
    | cons r rs =>
      simp only [List.nil_append, descentCount, zero_add]
      have h0 : (⟨0, hk⟩ : Fin k) ≤ r := Nat.zero_le r.1
      simp only [h0, ↓reduceIte, zero_add]
      split_ifs <;> omega
  | cons a t ih =>
    have hih := ih a
    simp only [List.cons_append, descentCount] at hih ⊢
    omega

/-- An ordered word `orderedWord e` has `descentCount ⟨0, hk⟩ = 0`. -/
private theorem descentCount_orderedWord {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ) :
    descentCount ⟨0, hk⟩ (orderedWord e).toList = 0 := by
  have hsorted : ∀ (l : List (Fin k)) (idx : Fin k),
      (∀ x ∈ l, idx ≤ x) → l.Pairwise (· ≤ ·) → descentCount idx l = 0 := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons a t ih =>
      intro idx hge hp
      rw [List.pairwise_cons] at hp
      have ha : idx ≤ a := hge a (by simp)
      simp only [descentCount, ha, ↓reduceIte, zero_add]
      exact ih a hp.1 hp.2
  refine hsorted _ ⟨0, hk⟩ (fun x _ => Nat.zero_le x.1) ?_
  have hpow_list : ∀ (i : Fin k) (m : ℕ),
      ((FreeMonoid.of i) ^ m).toList = List.replicate m i := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
      rfl
  have hgen : ∀ l : List (Fin k), l.Pairwise (· ≤ ·) →
      ((l.map fun i => (FreeMonoid.of i) ^ (e i)).prod).toList.Pairwise (· ≤ ·) := by
    intro l hp
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hp
      rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, hpow_list, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hp.2, ?_⟩
      intro x hx y hy
      rcases List.mem_replicate.mp hx with ⟨_, hxa⟩
      subst hxa
      have hmem : ∃ b ∈ t, y = b := by
        clear hp ih
        induction t with
        | nil => simp at hy
        | cons c cs ihc =>
          rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, hpow_list,
            List.mem_append, List.mem_replicate] at hy
          rcases hy with ⟨_, hcy⟩ | htail
          · exact ⟨c, by simp, hcy⟩
          · obtain ⟨d, hd, hdy⟩ := ihc htail
            exact ⟨d, List.mem_cons_of_mem c hd, hdy⟩
      obtain ⟨b, hb, hby⟩ := hmem
      exact hby ▸ hp.1 b hb
  rw [orderedWord_eq_prod, list_ofFn_eq_map_finRange]
  have hfin : (List.finRange k).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.getElem_finRange]
    exact Fin.le_def.mpr (le_of_lt hlt)
  exact hgen (List.finRange k) hfin

/-- Every product of `b` ordered words has `descentCount ⟨0, hk⟩ < b` (for `0 < b`). -/
theorem descentCount_lt_of_isProductOfOrderedWords {b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    {w : FreeMonoid (Fin k)} (hw : IsProductOfOrderedWords (b := b) w) :
    descentCount ⟨0, hk⟩ w.toList < b := by
  obtain ⟨e, rfl⟩ := hw
  have hgen : ∀ (m : ℕ) (f : Fin m → Fin k → ℕ), 0 < m →
      descentCount ⟨0, hk⟩ ((List.ofFn fun j : Fin m => orderedWord (f j)).prod).toList < m := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro f _
      cases m with
      | zero =>
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        rw [descentCount_orderedWord hk]
        exact Nat.zero_lt_one
      | succ m' =>
        rw [List.ofFn_succ, List.prod_cons, FreeMonoid.toList_mul]
        have h1 := descentCount_append_le hk ⟨0, hk⟩ (orderedWord (f 0)).toList
          ((List.ofFn fun j : Fin (m' + 1) => orderedWord (f j.succ)).prod).toList
        have h2 := descentCount_orderedWord hk (f 0)
        have h3 := ih (fun j => f j.succ) (Nat.zero_lt_succ m')
        omega
  exact hgen b e hb

/-- **Lemma `com-conversion`** (*Step 3: Commutative Transformation*, `main.tex:826-832`,
Appendix C `main.tex:1306-1415`, generalized to products of `b` `k`-ordered power-sum polynomials
per Remark `com-trans-gen`, `main.tex:834-837`): if every word in the support of
`g : FreeAlgebra K (Fin k)` is a product of `b` `k`-ordered words (in particular, if
`g = ∑ i, β i • ∏_{j : Fin b} Q i j` with each `Q i j` a `k`-ordered power-sum polynomial),
then the `(b * k)`-state substitution automaton `stepThreeAutomaton` transforms `g` into a
commutative polynomial in `MvPolynomial (Fin b × Fin k) K` while preserving non-zeroness. -/
theorem com_conversion {K : Type*} [CommSemiring K] {b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    {g : FreeAlgebra K (Fin k)}
    (hg : ∀ w : FreeMonoid (Fin k), FreeAlgebra.coeff w g ≠ 0 →
      IsProductOfOrderedWords (b := b) w) :
    g ≠ 0 ↔ (stepThreeAutomaton K b k hb hk).output g ≠ 0 := by
  classical
  constructor
  · intro hne hout0
    obtain ⟨w₀, hw₀⟩ := FreeAlgebra.exists_coeff_ne_zero hne
    have hlt₀ : descentCount ⟨0, hk⟩ w₀.toList < b :=
      descentCount_lt_of_isProductOfOrderedWords hb hk (hg w₀ hw₀)
    let μ₀ := stepThreeDeg (b := b) (⟨0, hb⟩, ⟨0, hk⟩) w₀.toList
    have hout_word : ∀ w : FreeMonoid (Fin k),
        FreeAlgebra.coeff w g ≠ 0 →
        (stepThreeAutomaton K b k hb hk).output (FreeMonoid.lift (FreeAlgebra.ι K) w) =
          MvPolynomial.monomial (stepThreeDeg (b := b) (⟨0, hb⟩, ⟨0, hk⟩) w.toList) (1 : K) := by
      intro w hw
      have hlt := descentCount_lt_of_isProductOfOrderedWords hb hk (hg w hw)
      obtain ⟨q, _, hrun⟩ := stepThreeRun_eq_some_of_descentCount_lt (K := K)
        (⟨0, hb⟩, ⟨0, hk⟩) w.toList (by simpa using hlt)
      rw [SubstitutionNFA.output_eq_sum]
      simp only [SubstitutionNFA.evalPoly_monomial]
      have hstep : ∀ t : Fin b × Fin k,
          (stepThreeAutomaton K b k hb hk).evalWord w (⟨0, hb⟩, ⟨0, hk⟩) t =
            if t = q then
              MvPolynomial.monomial (stepThreeDeg (b := b) (⟨0, hb⟩, ⟨0, hk⟩) w.toList) 1
            else 0 := by
        intro t
        have he := stepThreeAutomaton_evalWord (K := K) hb hk w.toList (⟨0, hb⟩, ⟨0, hk⟩) t
        rw [FreeMonoid.ofList_toList] at he
        rw [he, hrun]
      change ∑ t ∈ Finset.univ,
          (stepThreeAutomaton K b k hb hk).evalWord w (⟨0, hb⟩, ⟨0, hk⟩) t = _
      rw [Finset.sum_congr rfl fun t _ => hstep t]
      simp
    have hcoeff_out : ((stepThreeAutomaton K b k hb hk).output g).coeff μ₀ =
        FreeAlgebra.coeff w₀ g := by
      conv_lhs => rw [freeAlgebra_eq_sum_monomials g]
      have hlin : ∀ (t : Finset (FreeMonoid (Fin k))) (c : FreeMonoid (Fin k) → K),
          (stepThreeAutomaton K b k hb hk).output
            (∑ w ∈ t, c w • FreeMonoid.lift (FreeAlgebra.ι K) w) =
          ∑ w ∈ t, c w • (stepThreeAutomaton K b k hb hk).output
            (FreeMonoid.lift (FreeAlgebra.ι K) w) := by
        intro t c
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, SubstitutionNFA.output_add, SubstitutionNFA.output_smul, ih,
            Finset.sum_insert ha]
      rw [hlin, MvPolynomial.coeff_sum]
      have hterm : ∀ w ∈ wordSupport g,
          (FreeAlgebra.coeff w g •
            (stepThreeAutomaton K b k hb hk).output (FreeMonoid.lift (FreeAlgebra.ι K) w)).coeff
              μ₀ =
          if w = w₀ then FreeAlgebra.coeff w g else 0 := by
        intro w hw
        have hwne : FreeAlgebra.coeff w g ≠ 0 := mem_wordSupport.mp hw
        rw [hout_word w hwne, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        have hiff : stepThreeDeg (b := b) (⟨0, hb⟩, ⟨0, hk⟩) w.toList = μ₀ ↔ w = w₀ := by
          constructor
          · intro hdeg
            have hlt := descentCount_lt_of_isProductOfOrderedWords hb hk (hg w hwne)
            have hlist := stepThreeDeg_injective (⟨0, hb⟩, ⟨0, hk⟩) w.toList w₀.toList
              (by simpa using hlt) (by simpa using hlt₀) hdeg
            rw [← FreeMonoid.ofList_toList w, ← FreeMonoid.ofList_toList w₀, hlist]
          · rintro rfl; rfl
        exact if_congr hiff rfl rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [mem_wordSupport.mpr hw₀]
    rw [hout0] at hcoeff_out
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff_out
    exact hw₀ hcoeff_out.symm
  · intro hne h0
    rw [h0, SubstitutionNFA.output_zero] at hne
    exact hne rfl

/-- Products of `b` `k`-ordered power-sum polynomials are supported on `IsProductOfOrderedWords`. -/
theorem isProductOfOrderedWords_of_prod_orderedPowerSum {K : Type*} [CommSemiring K] {b k : ℕ}
    (Q : Fin b → FreeAlgebra K (Fin k)) (hord : ∀ j, IsOrderedPowerSum (Q j)) :
    ∀ w : FreeMonoid (Fin k),
      FreeAlgebra.coeff w ((List.ofFn Q).prod) ≠ 0 → IsProductOfOrderedWords (b := b) w := by
  induction b with
  | zero =>
    intro w hw
    simp only [List.ofFn_zero, List.prod_nil, FreeAlgebra.coeff_one] at hw
    have hw1 : w = 1 := by
      by_contra h
      exact hw (Finsupp.single_eq_of_ne h)
    subst hw1
    exact ⟨fun j => j.elim0, by simp⟩
  | succ b ih =>
    intro w hw
    rw [List.ofFn_succ, List.prod_cons, FreeAlgebra.coeff_mul] at hw
    obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 := (isOrderedWord_iff _).mp
      ((isOrderedPowerSum_iff (Q 0)).mp (hord 0) _ (left_ne_zero_of_mul hne))
    have h2 := ih (fun j => Q j.succ) (fun j => hord j.succ) _ (right_ne_zero_of_mul hne)
    obtain ⟨e₀, he₀⟩ := h1
    obtain ⟨e', he'⟩ := h2
    refine ⟨Fin.cons e₀ e', ?_⟩
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← he₀, ← he', ← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList]

/-- Corollary of `com_conversion` for sums of products of `b` `k`-ordered power-sum polynomials
(`main.tex:826-832`, Remark `com-trans-gen`, `main.tex:834-837`). -/
theorem com_conversion_sum_prod {K : Type*} [CommSemiring K] {s b k : ℕ}
    (hb : 0 < b) (hk : 0 < k) (β : Fin s → K)
    (Q : Fin s → Fin b → FreeAlgebra K (Fin k))
    (hord : ∀ i j, IsOrderedPowerSum (Q i j)) :
    (∑ i : Fin s, β i • (List.ofFn fun j => Q i j).prod) ≠ 0 ↔
      (stepThreeAutomaton K b k hb hk).output
        (∑ i : Fin s, β i • (List.ofFn fun j => Q i j).prod) ≠ 0 := by
  refine com_conversion hb hk fun w hw => ?_
  rw [map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [map_smul, smul_eq_mul] at hi
  exact isProductOfOrderedWords_of_prod_orderedPowerSum (Q i) (hord i) w (right_ne_zero_of_mul hi)

end Papers.arxiv_2411_06569
