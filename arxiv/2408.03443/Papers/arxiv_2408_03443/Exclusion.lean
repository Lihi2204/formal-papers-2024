module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel L. Freed, "Combinatorial
   Nullstellensatz Techniques", arXiv:2408.03443 (v2), https://arxiv.org/abs/2408.03443v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LasonNullstellensatz
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.ChevalleyWarning

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic

/-!
# Combinatorial Nullstellensatz, Point Exclusion, and Chevalley–Warning

This module formalizes the Introduction, Section 1 ("Excluding a Value"), and Warning's
extension from Section 1.1 of Daniel L. Freed's preprint *Combinatorial Nullstellensatz
Techniques* (`arXiv:2408.03443v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_03443.monomialOfTuple`, `Papers.arxiv_2408_03443.monomialOfTuple_def`,
  `Papers.arxiv_2408_03443.monomialOfTuple_apply`,
  `Papers.arxiv_2408_03443.degree_monomialOfTuple`: tuple-indexed monomial exponents
  `Fin n →₀ ℕ` corresponding to `t : Fin n → ℕ`.
- `Papers.arxiv_2408_03443.polySupp`, `Papers.arxiv_2408_03443.polySupp_def`,
  `Papers.arxiv_2408_03443.mem_polySupp_iff`: support of a multivariate polynomial in
  `Finset (Fin n → ℕ)`.
- `Papers.arxiv_2408_03443.IsMaximalInSupp`, `Papers.arxiv_2408_03443.isMaximalInSupp_def`,
  `Papers.arxiv_2408_03443.isMaximalInSupp_iff`,
  `Papers.arxiv_2408_03443.isMaximalInSupp_iff_isMaximalMonomial`: coordinatewise maximality
  in the polynomial support.
- `Papers.arxiv_2408_03443.combinatorial_nullstellensatz`: Alon's Combinatorial
  Nullstellensatz for tuple-indexed leading monomials over a field.
- `Papers.arxiv_2408_03443.generalized_combinatorial_nullstellensatz`: Lasoń's Generalized
  Combinatorial Nullstellensatz for maximal support elements over a field.
- `Papers.arxiv_2408_03443.pointExclusionPoly`,
  `Papers.arxiv_2408_03443.pointExclusionPoly_def`,
  `Papers.arxiv_2408_03443.eval_pointExclusionPoly_self`,
  `Papers.arxiv_2408_03443.eval_pointExclusionPoly_of_ne`,
  `Papers.arxiv_2408_03443.totalDegree_pointExclusionPoly_le`,
  `Papers.arxiv_2408_03443.coeff_pointExclusionPoly_top`: multivariate point-exclusion
  polynomial over a finite field, its evaluations, total-degree bound, and top coefficient.
- `Papers.arxiv_2408_03443.commonRootIndicator`,
  `Papers.arxiv_2408_03443.commonRootIndicator_def`,
  `Papers.arxiv_2408_03443.eval_commonRootIndicator_of_forall`,
  `Papers.arxiv_2408_03443.eval_commonRootIndicator_of_ne_zero`,
  `Papers.arxiv_2408_03443.eval_commonRootIndicator`,
  `Papers.arxiv_2408_03443.totalDegree_commonRootIndicator_le`: indicator polynomial of the
  common zero locus of a finite family of multivariate polynomials over a finite field.
- `Papers.arxiv_2408_03443.chevalley_theorem_finiteField`,
  `Papers.arxiv_2408_03443.chevalley_theorem`: Chevalley's theorem proved via the
  point-exclusion polynomial and Combinatorial Nullstellensatz over an arbitrary finite field
  and over `ZMod p`.
- `Papers.arxiv_2408_03443.warning_theorem_finiteField`,
  `Papers.arxiv_2408_03443.warning_theorem_zmod`: Warning's divisibility extension over an
  arbitrary finite field of characteristic `p` and over `ZMod p`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03443v2`):
- Introduction, Theorem 1 (lines 86–88): `combinatorial_nullstellensatz`.
- Introduction, `Supp(f)` and Theorem 2 (lines 90–92): `monomialOfTuple`, `polySupp`,
  `IsMaximalInSupp`, `generalized_combinatorial_nullstellensatz`.
- Section 1, exclusion polynomial and common-root indicator (lines 97–99, 115–130):
  `pointExclusionPoly`, `commonRootIndicator`, and their evaluation/degree/coefficient lemmas.
- Section 1, Theorem 3 (lines 108–130): `chevalley_theorem` and `chevalley_theorem_finiteField`.
- Section 1.1 and Footnote 2, Warning's extension (lines 133–144): `warning_theorem_zmod` and
  `warning_theorem_finiteField`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03443

/-! ### Tuple-indexed monomials and polynomial support -/

/-- The finitely supported exponent `Fin n →₀ ℕ` corresponding to an `n`-tuple `t : Fin n → ℕ`. -/
noncomputable def monomialOfTuple {n : ℕ} (t : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm t

/-- Definitional unfolding of `monomialOfTuple`. -/
lemma monomialOfTuple_def {n : ℕ} (t : Fin n → ℕ) :
    monomialOfTuple t = Finsupp.equivFunOnFinite.symm t :=
  rfl

/-- Evaluating `monomialOfTuple t` at coordinate `i` yields `t i`. -/
@[simp]
lemma monomialOfTuple_apply {n : ℕ} (t : Fin n → ℕ) (i : Fin n) :
    monomialOfTuple t i = t i :=
  rfl

/-- The total degree of `monomialOfTuple t` is `∑ i, t i`. -/
@[simp]
lemma degree_monomialOfTuple {n : ℕ} (t : Fin n → ℕ) :
    (monomialOfTuple t).degree = ∑ i, t i := by
  rw [Finsupp.degree_eq_sum]
  rfl

/-- The support of a multivariate polynomial `f : MvPolynomial (Fin n) F` as a finite set of
exponent tuples in `Fin n → ℕ`. -/
noncomputable def polySupp {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) : Finset (Fin n → ℕ) :=
  f.support.image Finsupp.equivFunOnFinite

/-- Definitional unfolding of `polySupp`. -/
lemma polySupp_def {n : ℕ} {F : Type*} [CommSemiring F] (f : MvPolynomial (Fin n) F) :
    polySupp f = f.support.image Finsupp.equivFunOnFinite :=
  rfl

/-- Membership in `polySupp f` characterizes nonzero monomial coefficients of `f`. -/
@[simp]
lemma mem_polySupp_iff {n : ℕ} {F : Type*} [CommSemiring F]
    {f : MvPolynomial (Fin n) F} {a : Fin n → ℕ} :
    a ∈ polySupp f ↔ f.coeff (monomialOfTuple a) ≠ 0 := by
  simp only [polySupp_def, Finset.mem_image, MvPolynomial.mem_support_iff, ne_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [monomialOfTuple_def] using hd
  · intro ha
    exact ⟨monomialOfTuple a, ha, Finsupp.equivFunOnFinite.apply_symm_apply a⟩

/-- An exponent tuple `a : Fin n → ℕ` is maximal in `polySupp f` if `a ∈ polySupp f` and no
distinct `b ∈ polySupp f` satisfies `a ≤ b` coordinatewise. -/
def IsMaximalInSupp {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) (a : Fin n → ℕ) : Prop :=
  a ∈ polySupp f ∧ ∀ b ∈ polySupp f, a ≤ b → b = a

/-- Definitional unfolding of `IsMaximalInSupp`. -/
lemma isMaximalInSupp_def {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) (a : Fin n → ℕ) :
    IsMaximalInSupp f a ↔ a ∈ polySupp f ∧ ∀ b ∈ polySupp f, a ≤ b → b = a :=
  Iff.rfl

/-- Coefficientwise characterization of `IsMaximalInSupp`. -/
@[simp]
lemma isMaximalInSupp_iff {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) (a : Fin n → ℕ) :
    IsMaximalInSupp f a ↔
      f.coeff (monomialOfTuple a) ≠ 0 ∧
        ∀ b : Fin n → ℕ, f.coeff (monomialOfTuple b) ≠ 0 → a ≤ b → b = a := by
  simp only [isMaximalInSupp_def, mem_polySupp_iff]

/-- Equivalence between `IsMaximalInSupp f a` and `f.IsMaximalMonomial (monomialOfTuple a)`. -/
lemma isMaximalInSupp_iff_isMaximalMonomial {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) (a : Fin n → ℕ) :
    IsMaximalInSupp f a ↔ f.IsMaximalMonomial (monomialOfTuple a) := by
  rw [isMaximalInSupp_iff, MvPolynomial.isMaximalMonomial_iff]
  constructor
  · rintro ⟨ha, hmax⟩
    refine ⟨ha, fun u hu hau ↦ ?_⟩
    have hle : a ≤ Finsupp.equivFunOnFinite u := fun i ↦ hau i
    have hu' : f.coeff (monomialOfTuple (Finsupp.equivFunOnFinite u)) ≠ 0 := by
      simpa [monomialOfTuple_def] using hu
    have heq := hmax (Finsupp.equivFunOnFinite u) hu' hle
    simpa [monomialOfTuple_def] using congrArg Finsupp.equivFunOnFinite.symm heq
  · rintro ⟨ha, hmax⟩
    refine ⟨ha, fun b hb hab ↦ ?_⟩
    have hle : monomialOfTuple a ≤ monomialOfTuple b := fun i ↦ hab i
    have heq := hmax (monomialOfTuple b) hb hle
    exact funext fun i ↦ congrArg (fun g : Fin n →₀ ℕ ↦ g i) heq

/-! ### Combinatorial Nullstellensatz and Lasoń's generalization -/

/-- **Combinatorial Nullstellensatz**: if `f : MvPolynomial (Fin n) F` over a field `F` has
`f.totalDegree = ∑ i, t i` and nonzero coefficient at `monomialOfTuple t`, and `S i : Finset F`
satisfies `t i < (S i).card` for each `i`, then there exists `s : Fin n → F` with `s i ∈ S i`
for all `i` such that `MvPolynomial.eval s f ≠ 0`. -/
theorem combinatorial_nullstellensatz {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (t : Fin n → ℕ)
    (hdeg : f.totalDegree = ∑ i, t i)
    (hcoeff : f.coeff (monomialOfTuple t) ≠ 0)
    (S : Fin n → Finset F) (hS : ∀ i, t i < (S i).card) :
    ∃ s : Fin n → F, (∀ i, s i ∈ S i) ∧ MvPolynomial.eval s f ≠ 0 :=
  MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq
    hcoeff (hdeg.trans (degree_monomialOfTuple t).symm) S hS

/-- **Generalized Combinatorial Nullstellensatz**: if `a : Fin n → ℕ` is coordinatewise maximal
in the support of `f : MvPolynomial (Fin n) F` over a field `F`, and `A i : Finset F` satisfies
`a i + 1 ≤ (A i).card` for each `i`, then there exists `s : Fin n → F` with `s i ∈ A i` for all
`i` such that `MvPolynomial.eval s f ≠ 0`. -/
theorem generalized_combinatorial_nullstellensatz {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (a : Fin n → ℕ)
    (ha : IsMaximalInSupp f a)
    (A : Fin n → Finset F) (hA : ∀ i, a i + 1 ≤ (A i).card) :
    ∃ s : Fin n → F, (∀ i, s i ∈ A i) ∧ MvPolynomial.eval s f ≠ 0 :=
  MvPolynomial.exists_eval_ne_zero_of_isMaximalMonomial
    ((isMaximalInSupp_iff_isMaximalMonomial f a).mp ha) A fun i ↦ Nat.lt_of_succ_le (hA i)

/-! ### Point-exclusion polynomial and common-root indicator -/

/-- Multivariate point-exclusion polynomial over a finite field `F` taking value `-v` at `c`
and `0` at every `x ≠ c`. -/
noncomputable def pointExclusionPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (v : F) : MvPolynomial (Fin n) F :=
  MvPolynomial.C (-v * (-1 : F) ^ n) *
    ∏ j : Fin n, ∏ q ∈ Finset.univ.erase (c j), (MvPolynomial.X j - MvPolynomial.C q)

/-- Definitional unfolding of `pointExclusionPoly`. -/
lemma pointExclusionPoly_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (v : F) :
    pointExclusionPoly c v =
      MvPolynomial.C (-v * (-1 : F) ^ n) *
        ∏ j : Fin n, ∏ q ∈ Finset.univ.erase (c j), (MvPolynomial.X j - MvPolynomial.C q) :=
  rfl

private lemma prod_erase_sub_eq_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) :
    ∏ q ∈ Finset.univ.erase a, (a - q) = -1 := by
  have hbij : ∏ q ∈ Finset.univ.erase a, (a - q) = ∏ u : Fˣ, (u : F) := by
    refine (Finset.prod_bij (fun (u : Fˣ) (_ : u ∈ Finset.univ) ↦ a - (u : F)) ?_ ?_ ?_ ?_).symm
    · intro u _
      exact Finset.mem_erase.mpr ⟨fun h ↦ u.ne_zero (sub_eq_self.mp h), Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext (sub_right_injective h)
    · intro q hq
      have hne : a - q ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm
      exact ⟨Units.mk0 (a - q) hne, Finset.mem_univ _, by simp⟩
    · intro u _
      simp
  rw [hbij]
  have hunits : (∏ u : Fˣ, (u : F)) = ((∏ u : Fˣ, u : Fˣ) : F) :=
    (Units.coe_prod id Finset.univ).symm
  rw [hunits, FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg, Units.val_one]

/-- Evaluating `pointExclusionPoly c v` at `c` yields `-v`. -/
@[simp]
lemma eval_pointExclusionPoly_self {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (v : F) :
    MvPolynomial.eval c (pointExclusionPoly c v) = -v := by
  simp only [pointExclusionPoly_def, map_mul, MvPolynomial.eval_C, map_prod, map_sub,
    MvPolynomial.eval_X, prod_erase_sub_eq_neg_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  calc
    -v * (-1 : F) ^ n * (-1 : F) ^ n
      = -v * ((-1 : F) * (-1 : F)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = -v := by simp

/-- Evaluating `pointExclusionPoly c v` at any point `x ≠ c` yields `0`. -/
@[simp]
lemma eval_pointExclusionPoly_of_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (v : F) {x : Fin n → F} (hx : x ≠ c) :
    MvPolynomial.eval x (pointExclusionPoly c v) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  simp only [pointExclusionPoly_def, map_mul, MvPolynomial.eval_C, map_prod, map_sub,
    MvPolynomial.eval_X]
  have hinner : ∏ q ∈ Finset.univ.erase (c j), (x j - q) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) ?_
    exact sub_self (x j)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hinner, mul_zero]

/-- Upper bound `n * (Fintype.card F - 1)` on the total degree of `pointExclusionPoly c v`. -/
lemma totalDegree_pointExclusionPoly_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (v : F) :
    (pointExclusionPoly c v).totalDegree ≤ n * (Fintype.card F - 1) := by
  rw [pointExclusionPoly_def]
  calc
    (MvPolynomial.C (-v * (-1 : F) ^ n) *
        ∏ j : Fin n,
          ∏ q ∈ Finset.univ.erase (c j), (MvPolynomial.X j - MvPolynomial.C q)).totalDegree
      ≤ (MvPolynomial.C (-v * (-1 : F) ^ n) : MvPolynomial (Fin n) F).totalDegree +
          (∏ j : Fin n, ∏ q ∈ Finset.univ.erase (c j),
            (MvPolynomial.X j - MvPolynomial.C q)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ j : Fin n, (∏ q ∈ Finset.univ.erase (c j),
          (MvPolynomial.X j - MvPolynomial.C q)).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j : Fin n, ∑ q ∈ Finset.univ.erase (c j),
          (MvPolynomial.X j - MvPolynomial.C q : MvPolynomial (Fin n) F).totalDegree := by
        exact Finset.sum_le_sum fun j _ ↦ MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Fin n, (Fintype.card F - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          ∑ q ∈ Finset.univ.erase (c j),
              (MvPolynomial.X j - MvPolynomial.C q : MvPolynomial (Fin n) F).totalDegree
            ≤ ∑ _q ∈ Finset.univ.erase (c j), 1 := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              calc
                (MvPolynomial.X j - MvPolynomial.C q : MvPolynomial (Fin n) F).totalDegree
                  ≤ max (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree
                      (MvPolynomial.C q : MvPolynomial (Fin n) F).totalDegree :=
                    MvPolynomial.totalDegree_sub _ _
                _ ≤ 1 := by simp
          _ = Fintype.card F - 1 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ (c j))]
    _ = n * (Fintype.card F - 1) := by simp

private lemma single_var_prod_props {F : Type*} [CommRing F] {n : ℕ}
    (j : Fin n) (S : Finset F) :
    (∀ m : Fin n →₀ ℕ,
      (∏ q ∈ S, (MvPolynomial.X j - MvPolynomial.C q)).coeff m ≠ 0 →
        (∀ i ≠ j, m i = 0) ∧ m j ≤ S.card) ∧
      (∏ q ∈ S, (MvPolynomial.X j - MvPolynomial.C q)).coeff (Finsupp.single j S.card) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    rw [Finset.prod_empty, MvPolynomial.coeff_one] at hm
    split_ifs at hm with hm0
    · subst hm0
      simp
    · exact (hm rfl).elim
  | @insert a S' ha ih =>
    obtain ⟨ih_supp, ih_coeff⟩ := ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : (MvPolynomial.X j - MvPolynomial.C a) *
        ∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q) =
      MvPolynomial.X j * (∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q)) -
        MvPolynomial.C a * (∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q)) := sub_mul _ _ _
    rw [hsplit]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · simp only [← MvPolynomial.coeffAddMonoidHom_apply, map_sub] at hm
      simp only [MvPolynomial.coeffAddMonoidHom_apply] at hm
      by_cases hC : (MvPolynomial.C a * ∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q)).coeff m = 0
      · rw [hC, sub_zero, MvPolynomial.coeff_X_mul'] at hm
        split_ifs at hm with hj
        · have h' := ih_supp (m - Finsupp.single j 1) hm
          refine ⟨fun i hij ↦ ?_, ?_⟩
          · have hi := h'.1 i hij
            simpa [Finsupp.single_eq_of_ne hij] using hi
          · have hj' := h'.2
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj'
            have hpos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
            omega
        · exact (hm rfl).elim
      · rw [MvPolynomial.coeff_C_mul] at hC
        have h' := ih_supp m (right_ne_zero_of_mul hC)
        exact ⟨h'.1, Nat.le_succ_of_le h'.2⟩
    · rw [← MvPolynomial.coeffAddMonoidHom_apply, map_sub]
      have h1 : (MvPolynomial.X j * ∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q)).coeff
          (Finsupp.single j (S'.card + 1)) = 1 := by
        have hadd : Finsupp.single j (S'.card + 1) =
            Finsupp.single j 1 + Finsupp.single j S'.card := by
          rw [← Finsupp.single_add, add_comm]
        rw [hadd, MvPolynomial.coeff_X_mul, ih_coeff]
      have h2 : (MvPolynomial.C a * ∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q)).coeff
          (Finsupp.single j (S'.card + 1)) = 0 := by
        rw [MvPolynomial.coeff_C_mul]
        suffices hzero : (∏ q ∈ S', (MvPolynomial.X j - MvPolynomial.C q)).coeff
            (Finsupp.single j (S'.card + 1)) = 0 by
          rw [hzero, mul_zero]
        by_contra hne
        have hle := (ih_supp _ hne).2
        simp at hle
      simp only [MvPolynomial.coeffAddMonoidHom_apply, h1, h2, sub_zero]

private lemma prod_finset_vars_props {F : Type*} [CommRing F] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) F) (d : ℕ)
    (hP_supp : ∀ j m, (P j).coeff m ≠ 0 → (∀ i ≠ j, m i = 0) ∧ m j ≤ d)
    (hP_coeff : ∀ j, (P j).coeff (Finsupp.single j d) = 1) (J : Finset (Fin n)) :
    (∀ m : Fin n →₀ ℕ, (∏ j ∈ J, P j).coeff m ≠ 0 →
      (∀ i ∉ J, m i = 0) ∧ (∀ i ∈ J, m i ≤ d)) ∧
    (∏ j ∈ J, P j).coeff (∑ j ∈ J, Finsupp.single j d) = 1 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    rw [Finset.prod_empty, MvPolynomial.coeff_one] at hm
    split_ifs at hm with hm0
    · subst hm0
      simp
    · exact (hm rfl).elim
  | @insert k J' hk ih =>
    obtain ⟨ih_supp, ih_coeff⟩ := ih
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [MvPolynomial.coeff_mul] at hm
      obtain ⟨xy, hxy_mem, hxy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hxy_eq : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy_mem
      have hk_supp := hP_supp k xy.1 (left_ne_zero_of_mul hxy_ne)
      have hJ_supp := ih_supp xy.2 (right_ne_zero_of_mul hxy_ne)
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Finset.mem_insert, not_or] at hi
        rw [← hxy_eq, Finsupp.add_apply, hk_supp.1 i hi.1, hJ_supp.1 i hi.2, add_zero]
      · rw [← hxy_eq, Finsupp.add_apply]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · rw [hJ_supp.1 i hk, add_zero]
          exact hk_supp.2
        · have hik : i ≠ k := fun h ↦ hk (h ▸ hi')
          rw [hk_supp.1 i hik, zero_add]
          exact hJ_supp.2 i hi'
    · rw [MvPolynomial.coeff_mul]
      let target : Fin n →₀ ℕ := Finsupp.single k d + ∑ j ∈ J', Finsupp.single j d
      have hsingle : ∀ xy ∈ Finset.antidiagonal target,
          xy ≠ (Finsupp.single k d, ∑ j ∈ J', Finsupp.single j d) →
            (P k).coeff xy.1 * (∏ j ∈ J', P j).coeff xy.2 = 0 := by
        intro xy hxy hne
        by_contra hmul
        have hk_supp := hP_supp k xy.1 (left_ne_zero_of_mul hmul)
        have hJ_supp := ih_supp xy.2 (right_ne_zero_of_mul hmul)
        have hxy_eq : xy.1 + xy.2 = target := Finset.mem_antidiagonal.mp hxy
        have hsum_k : (∑ j ∈ J', Finsupp.single j d) k = 0 := by
          rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun h ↦ hk (h ▸ hj))
        have h1 : xy.1 = Finsupp.single k d := by
          ext i
          by_cases hik : i = k
          · rw [hik, Finsupp.single_eq_same]
            have hsum := congrArg (fun g : Fin n →₀ ℕ ↦ g k) hxy_eq
            simp only [target, Finsupp.add_apply, Finsupp.single_eq_same, hsum_k, add_zero,
              hJ_supp.1 k hk] at hsum
            exact hsum
          · rw [hk_supp.1 i hik, Finsupp.single_eq_of_ne hik]
        have h2 : xy.2 = ∑ j ∈ J', Finsupp.single j d := by
          ext i
          by_cases hik : i = k
          · rw [hik, hJ_supp.1 k hk, hsum_k]
          · have hsum := congrArg (fun g : Fin n →₀ ℕ ↦ g i) hxy_eq
            simp only [target, Finsupp.add_apply, hk_supp.1 i hik, zero_add] at hsum
            rwa [Finsupp.single_eq_of_ne hik, zero_add] at hsum
        exact hne (Prod.ext h1 h2)
      have hmem : (Finsupp.single k d, ∑ j ∈ J', Finsupp.single j d) ∈
          Finset.antidiagonal target :=
        Finset.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single _ hsingle (fun h ↦ (h hmem).elim),
        hP_coeff k, ih_coeff, mul_one]

/-- Coefficient of the top monomial `∏ j, x_j ^ (Fintype.card F - 1)` in
`pointExclusionPoly c v`. -/
lemma coeff_pointExclusionPoly_top {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) (v : F) :
    (pointExclusionPoly c v).coeff (monomialOfTuple fun _ ↦ Fintype.card F - 1) =
      -v * (-1 : F) ^ n := by
  let d : ℕ := Fintype.card F - 1
  let P : Fin n → MvPolynomial (Fin n) F := fun j ↦
    ∏ q ∈ Finset.univ.erase (c j), (MvPolynomial.X j - MvPolynomial.C q)
  have hcard : ∀ j : Fin n, (Finset.univ.erase (c j)).card = d := fun j ↦ by
    simp [d, Finset.card_erase_of_mem (Finset.mem_univ (c j))]
  have hprod := (prod_finset_vars_props P d
    (fun j m hm ↦ by
      have h := (single_var_prod_props j (Finset.univ.erase (c j))).1 m hm
      rw [hcard j] at h
      exact h)
    (fun j ↦ by
      have h := (single_var_prod_props j (Finset.univ.erase (c j))).2
      rw [hcard j] at h
      exact h)
    Finset.univ).2
  have hsum : (∑ j : Fin n, Finsupp.single j d) = monomialOfTuple (fun _ ↦ d) := by
    ext i
    simp [Finset.sum_apply', Finsupp.single_apply]
  rw [pointExclusionPoly_def, MvPolynomial.coeff_C_mul]
  change (-v * (-1 : F) ^ n) * (∏ j ∈ Finset.univ, P j).coeff (monomialOfTuple (fun _ ↦ d)) = _
  rw [← hsum, hprod, mul_one]

/-- Indicator polynomial `∏ i, (1 - P_i ^ (|F| - 1))` of the common zero locus of a family `P`
over a finite field `F`. -/
noncomputable def commonRootIndicator {F : Type*} [CommRing F] [Fintype F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∏ i : Fin m, (1 - P i ^ (Fintype.card F - 1))

/-- Definitional unfolding of `commonRootIndicator`. -/
lemma commonRootIndicator_def {F : Type*} [CommRing F] [Fintype F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) :
    commonRootIndicator P = ∏ i : Fin m, (1 - P i ^ (Fintype.card F - 1)) :=
  rfl

/-- Evaluation of `commonRootIndicator P` at a common root equals `1`. -/
lemma eval_commonRootIndicator_of_forall {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) {x : Fin n → F}
    (hx : ∀ i, MvPolynomial.eval x (P i) = 0) :
    MvPolynomial.eval x (commonRootIndicator P) = 1 := by
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [commonRootIndicator_def, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [hx i, zero_pow hq.ne']

/-- Evaluation of `commonRootIndicator P` at a non-root equals `0`. -/
lemma eval_commonRootIndicator_of_ne_zero {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) {x : Fin n → F} {i : Fin m}
    (hx : MvPolynomial.eval x (P i) ≠ 0) :
    MvPolynomial.eval x (commonRootIndicator P) = 0 := by
  rw [commonRootIndicator_def, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [FiniteField.pow_card_sub_one_eq_one (MvPolynomial.eval x (P i)) hx]

/-- Evaluation of `commonRootIndicator P` equals `1` at common roots of `P` and `0` otherwise. -/
@[simp]
lemma eval_commonRootIndicator {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (commonRootIndicator P) =
      if ∀ i, MvPolynomial.eval x (P i) = 0 then 1 else 0 := by
  split_ifs with hx
  · exact eval_commonRootIndicator_of_forall P hx
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact eval_commonRootIndicator_of_ne_zero P hi

/-- Upper bound `(Fintype.card F - 1) * ∑ i, (P i).totalDegree` on the total degree of
`commonRootIndicator P`. -/
lemma totalDegree_commonRootIndicator_le {F : Type*} [CommRing F] [Fintype F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) :
    (commonRootIndicator P).totalDegree ≤ (Fintype.card F - 1) * ∑ i, (P i).totalDegree := by
  rw [commonRootIndicator_def]
  calc
    (∏ i : Fin m, (1 - P i ^ (Fintype.card F - 1))).totalDegree
      ≤ ∑ i : Fin m, (1 - P i ^ (Fintype.card F - 1)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin m, (Fintype.card F - 1) * (P i).totalDegree := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          (1 - P i ^ (Fintype.card F - 1)).totalDegree
            ≤ max (1 : MvPolynomial (Fin n) F).totalDegree
                (P i ^ (Fintype.card F - 1)).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ ≤ (P i ^ (Fintype.card F - 1)).totalDegree := by simp
          _ ≤ (Fintype.card F - 1) * (P i).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
    _ = (Fintype.card F - 1) * ∑ i, (P i).totalDegree :=
        (Finset.mul_sum _ _ _).symm

/-! ### Chevalley's theorem and Warning's extension -/

/-- **Chevalley's Theorem (arbitrary finite field)**: if `P : Fin m → MvPolynomial (Fin n) F`
over a finite field `F` has a common root `c` and `∑ i, (P i).totalDegree < n`, then `P` has
another common root `d ≠ c`. Proved via the common-root indicator, point-exclusion polynomial,
and Combinatorial Nullstellensatz. -/
theorem chevalley_theorem_finiteField {F : Type*} [Field F] [Finite F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) (c : Fin n → F)
    (hc : ∀ i, MvPolynomial.eval c (P i) = 0)
    (hdeg : ∑ i, (P i).totalDegree < n) :
    ∃ d : Fin n → F, d ≠ c ∧ ∀ i, MvPolynomial.eval d (P i) = 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let qSub : ℕ := Fintype.card F - 1
  have hqSub_pos : 0 < qSub := Nat.sub_pos_of_lt Fintype.one_lt_card
  let t : Fin n → ℕ := fun _ ↦ qSub
  have ht_sum : ∑ i : Fin n, t i = n * qSub := by simp [t]
  let f : MvPolynomial (Fin n) F := commonRootIndicator P
  let g : MvPolynomial (Fin n) F := pointExclusionPoly c 1
  have hf_deg : f.totalDegree < n * qSub := by
    calc
      f.totalDegree ≤ qSub * ∑ i, (P i).totalDegree := totalDegree_commonRootIndicator_le P
      _ < qSub * n := Nat.mul_lt_mul_of_pos_left hdeg hqSub_pos
      _ = n * qSub := mul_comm _ _
  have hf_coeff : f.coeff (monomialOfTuple t) = 0 := by
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    have hsupp : (∑ i ∈ (monomialOfTuple t).support, (monomialOfTuple t) i) = n * qSub := by
      change (monomialOfTuple t).degree = n * qSub
      rw [degree_monomialOfTuple, ht_sum]
    rw [hsupp]
    exact hf_deg
  have hg_coeff : g.coeff (monomialOfTuple t) = -1 * (-1 : F) ^ n :=
    coeff_pointExclusionPoly_top c 1
  have hfg_coeff : (f + g).coeff (monomialOfTuple t) ≠ 0 := by
    rw [← MvPolynomial.coeffAddMonoidHom_apply, map_add, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeffAddMonoidHom_apply, hf_coeff, zero_add, hg_coeff]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
  have hfg_deg : (f + g).totalDegree = ∑ i, t i := by
    rw [ht_sum]
    apply le_antisymm
    · calc
        (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := MvPolynomial.totalDegree_add f g
        _ ≤ n * qSub := max_le hf_deg.le (totalDegree_pointExclusionPoly_le c 1)
    · have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hfg_coeff)
      have hsum : ((monomialOfTuple t).sum fun _ e ↦ e) = n * qSub := by
        change (monomialOfTuple t).degree = n * qSub
        rw [degree_monomialOfTuple, ht_sum]
      rwa [hsum] at hle
  obtain ⟨d, _, hd_eval⟩ := combinatorial_nullstellensatz (f + g) t hfg_deg hfg_coeff
    (fun _ ↦ Finset.univ) (fun _ ↦ by
      simpa [t, qSub] using Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
  have hdc : d ≠ c := by
    rintro rfl
    apply hd_eval
    simp [f, g, hc]
  have hd_root : ∀ i, MvPolynomial.eval d (P i) = 0 := by
    by_contra hnot
    apply hd_eval
    simp [f, g, hdc, hnot]
  exact ⟨d, hdc, hd_root⟩

/-- **Chevalley's Theorem**: if `P : Fin m → MvPolynomial (Fin n) (ZMod p)` over a prime field
`ZMod p` has a common root `c` and `∑ i, (P i).totalDegree < n`, then `P` has another common
root `d ≠ c`. -/
theorem chevalley_theorem {p : ℕ} [Fact p.Prime] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) (ZMod p)) (c : Fin n → ZMod p)
    (hc : ∀ i, MvPolynomial.eval c (P i) = 0)
    (hdeg : ∑ i, (P i).totalDegree < n) :
    ∃ d : Fin n → ZMod p, d ≠ c ∧ ∀ i, MvPolynomial.eval d (P i) = 0 :=
  chevalley_theorem_finiteField P c hc hdeg

/-- **Warning's Extension (arbitrary finite field)**: for any family
`P : Fin m → MvPolynomial (Fin n) F` over a finite field `F` of characteristic `p` with
`∑ i, (P i).totalDegree < n`, the number of common roots of `P` in `Fin n → F` is divisible
by `p`. -/
theorem warning_theorem_finiteField {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) F)
    (hdeg : ∑ i, (P i).totalDegree < n) :
    p ∣ (Finset.univ.filter fun x : Fin n → F ↦ ∀ i, MvPolynomial.eval x (P i) = 0).card := by
  rw [← Fintype.card_subtype]
  convert char_dvd_card_solutions_of_fintype_sum_lt p (f := P) (by simpa using hdeg)

/-- **Warning's Extension**: for any family `P : Fin m → MvPolynomial (Fin n) (ZMod p)` over
`ZMod p` with `∑ i, (P i).totalDegree < n`, the number of common roots of `P` in `Fin n → ZMod p`
is divisible by `p`. -/
theorem warning_theorem_zmod {p : ℕ} [Fact p.Prime] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) (ZMod p))
    (hdeg : ∑ i, (P i).totalDegree < n) :
    p ∣ (Finset.univ.filter fun x : Fin n → ZMod p ↦ ∀ i, MvPolynomial.eval x (P i) = 0).card :=
  warning_theorem_finiteField p P hdeg

end Papers.arxiv_2408_03443
