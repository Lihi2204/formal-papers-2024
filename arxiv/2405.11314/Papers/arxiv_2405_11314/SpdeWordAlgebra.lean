module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.DiamondLemma.Basic
public import PaperLib.RingTheory.Groebner.DiamondLemma.QuotientBasis
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.List.Sort

import Mathlib.LinearAlgebra.Basis.Basic

/-!
# SPDE Word Algebra, Bergman Diamond Lemma Normal-Form Basis, and Canonical Variables

This module formalizes Section 4.1 of Y. Bruned and Y. Hou,
*Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`,
`Explicit_formulae_coproduct_Main.tex`, lines 3185–3267):

1. **Alphabet `SpdeLetter d` and well-founded linear order**:
   `SpdeLetter d` has spatial letters `b i` (`i : Fin (d + 1)`) and multi-index letters `n u`
   (`u : Fin (d + 1) → ℕ`), ordered via `Bool ×ₗ FreeMonoid.DegLex ℕ` with `b i < n u`.
2. **SPDE rewriting system (`\eqref{relation_words}`) and Bergman's Diamond Lemma**:
   `spdeRuleLhs` and `spdeRuleRhs` encode `b_j b_i ↦ b_i b_j` (`i < j`),
   `n_v n_u ↦ n_u n_v` (`u < v`), and `n_u b_i ↦ b_i n_u + n_{u - e_i}` (guarded by `0 < u i`),
   establishing `isCompl_spdeRule` and `isReductionUnique_spdeRule`.
3. **Word algebra `SpdeAlg R d` and normal-form basis `CanonWord d` (`\cA` and `\cA_c`)**:
   `SpdeAlg R d` is the `RingQuot` of `FreeAlgebra R (SpdeLetter d)`, with generators `genB`,
   `genN`, equivalence `irreducibleEquivCanonWord`, `R`-basis `spdeBasis`, and `canonElem u v`.
4. **Homogeneity of `|w|` and canonical variables `spdeVar` (`z_{(\mathfrak{l}, w)}`)**:
   `canonLength c := c.2.degree` gives the `n`-letter grading `homogSubmodule R d k`, and
   `spdeVar l : SpdeAlg R d →ₗ[R] MvPolynomial (L × CanonWord d) R` is the injective formal
   variable map.
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Spde

/-! ### 1. SPDE Alphabet and Well-Founded Linear Order -/

section Alphabet

/-- Generators of `\mathcal{A}`: `b i` for `\partial_{x_i}` and `n u` for
`\partial_{u^{(\mathbf{n})}}`. -/
inductive SpdeLetter (d : ℕ) : Type
  | b (i : Fin (d + 1))
  | n (u : Fin (d + 1) → ℕ)
  deriving DecidableEq

/-- Embedding of `Fin (d + 1) → ℕ` into `FreeMonoid.DegLex ℕ` for lexicographic comparison. -/
def spdeIndexKey {d : ℕ} (u : Fin (d + 1) → ℕ) : FreeMonoid.DegLex ℕ :=
  FreeMonoid.toDegLex (FreeMonoid.ofList (List.ofFn u))

lemma spdeIndexKey_injective (d : ℕ) : Function.Injective (spdeIndexKey (d := d)) :=
  fun _ _ h ↦ List.ofFn_injective
    (by simpa using congr_arg FreeMonoid.toList (FreeMonoid.toDegLex.injective h))

/-- Strict linear order on `Fin (d + 1) → ℕ` induced by `spdeIndexKey`. -/
def spdeIndexLt {d : ℕ} (u v : Fin (d + 1) → ℕ) : Prop :=
  spdeIndexKey u < spdeIndexKey v

private lemma list_lex_ofFn_iff :
    ∀ {k : ℕ} {u v : Fin k → ℕ},
      List.Lex (· < ·) (List.ofFn u) (List.ofFn v) ↔
        ∃ i : Fin k, (∀ j : Fin k, j < i → u j = v j) ∧ u i < v i
  | 0, _, _ => by simp
  | _ + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ]
    refine ⟨?_, ?_⟩
    · generalize ha : u 0 = a; generalize hb : v 0 = b
      intro h; cases h with
      | rel h0 => exact ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, ha ▸ hb ▸ h0⟩
      | cons htail =>
        obtain ⟨i, hpre, hi⟩ := list_lex_ofFn_iff.mp htail
        refine ⟨i.succ, fun j hj ↦ ?_, hi⟩
        cases j using Fin.cases with
        | zero => exact ha.trans hb.symm
        | succ j' => exact hpre j' (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hpre, hi⟩; cases i using Fin.cases with
      | zero => exact .rel hi
      | succ i' =>
        rw [hpre 0 (Fin.succ_pos i')]
        exact .cons (list_lex_ofFn_iff.mpr ⟨i', fun j' hj' ↦
          hpre j'.succ (Fin.succ_lt_succ_iff.mpr hj'), hi⟩)

lemma spdeIndexLt_iff_exists {d : ℕ} {u v : Fin (d + 1) → ℕ} :
    spdeIndexLt u v ↔ ∃ i : Fin (d + 1), (∀ j : Fin (d + 1), j < i → u j = v j) ∧ u i < v i := by
  rw [spdeIndexLt, spdeIndexKey, spdeIndexKey, FreeMonoid.DegLex.lt_iff]
  simp only [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_ofList, List.length_ofFn,
    lt_self_iff_false, true_and, false_or]
  exact list_lex_ofFn_iff

lemma spdeIndexLt_irrefl {d : ℕ} (u : Fin (d + 1) → ℕ) : ¬ spdeIndexLt u u :=
  lt_irrefl (spdeIndexKey u)

lemma spdeIndexLt_trans {d : ℕ} {u v w : Fin (d + 1) → ℕ} (huv : spdeIndexLt u v)
    (hvw : spdeIndexLt v w) : spdeIndexLt u w := lt_trans huv hvw

lemma spdeIndexLt_trichotomous {d : ℕ} (u v : Fin (d + 1) → ℕ) :
    spdeIndexLt u v ∨ u = v ∨ spdeIndexLt v u := by
  rcases lt_trichotomy (spdeIndexKey u) (spdeIndexKey v) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (spdeIndexKey_injective d h))
  · exact Or.inr (Or.inr h)

lemma spdeIndexLt_sub_single {d : ℕ} {u : Fin (d + 1) → ℕ} {i : Fin (d + 1)} (hi : 0 < u i) :
    spdeIndexLt (u - Pi.single i 1) u := by
  rw [spdeIndexLt_iff_exists]
  exact ⟨i, fun j hj ↦ by simp [Pi.sub_apply, hj.ne],
    by simp only [Pi.sub_apply, Pi.single_eq_same]; omega⟩

/-- Embedding of `SpdeLetter d` into `Bool ×ₗ FreeMonoid.DegLex ℕ`, placing `b i < n u`. -/
def spdeLetterKey {d : ℕ} : SpdeLetter d → Bool ×ₗ FreeMonoid.DegLex ℕ
  | .b i => toLex (false, FreeMonoid.toDegLex (FreeMonoid.of i.1))
  | .n u => toLex (true, spdeIndexKey u)

lemma spdeLetterKey_injective (d : ℕ) : Function.Injective (spdeLetterKey (d := d)) := by
  intro x y hxy
  have hp := Prod.ext_iff.mp (ofLex.injective hxy)
  cases x with
  | b i => cases y with
    | b j =>
      have h1 := congr_arg FreeMonoid.toList (FreeMonoid.toDegLex.injective hp.2)
      simp only [FreeMonoid.toList_of, List.cons.injEq, and_true] at h1
      exact congr_arg SpdeLetter.b (Fin.ext h1)
    | n _ => cases hp.1
  | n u => cases y with
    | b _ => cases hp.1
    | n v => exact congr_arg SpdeLetter.n (spdeIndexKey_injective d hp.2)

/-- Canonical linear order on `SpdeLetter d`. -/
noncomputable instance instLinearOrderSpdeLetter (d : ℕ) : LinearOrder (SpdeLetter d) :=
  LinearOrder.lift' spdeLetterKey (spdeLetterKey_injective d)

/-- Well-foundedness of `<` on `SpdeLetter d`. -/
instance instWellFoundedLTSpdeLetter (d : ℕ) : WellFoundedLT (SpdeLetter d) :=
  ⟨(InvImage.wf (spdeLetterKey (d := d)) wellFounded_lt).apply⟩

@[simp, grind =]
theorem spdeLetter_b_lt_b_iff {d : ℕ} (i j : Fin (d + 1)) :
    (SpdeLetter.b i < SpdeLetter.b j) ↔ i < j := by
  change spdeLetterKey (SpdeLetter.b i) < spdeLetterKey (SpdeLetter.b j) ↔ i < j
  simp [spdeLetterKey, Prod.Lex.toLex_lt_toLex, FreeMonoid.DegLex.lt_iff]

@[simp, grind =]
theorem spdeLetter_b_le_b_iff {d : ℕ} (i j : Fin (d + 1)) :
    (SpdeLetter.b i ≤ SpdeLetter.b j) ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, spdeLetter_b_lt_b_iff]

@[simp, grind =]
theorem spdeLetter_n_lt_n_iff {d : ℕ} (u v : Fin (d + 1) → ℕ) :
    (SpdeLetter.n u < SpdeLetter.n v) ↔ spdeIndexLt u v := by
  change spdeLetterKey (SpdeLetter.n u) < spdeLetterKey (SpdeLetter.n v) ↔ spdeIndexLt u v
  simp [spdeLetterKey, Prod.Lex.toLex_lt_toLex, spdeIndexLt]

@[simp] theorem spdeLetter_b_lt_n {d : ℕ} (i : Fin (d + 1)) (u : Fin (d + 1) → ℕ) :
    SpdeLetter.b i < SpdeLetter.n u := by
  change spdeLetterKey (SpdeLetter.b i) < spdeLetterKey (SpdeLetter.n u)
  simp [spdeLetterKey, Prod.Lex.toLex_lt_toLex]

@[simp] theorem spdeLetter_b_le_n {d : ℕ} (i : Fin (d + 1)) (u : Fin (d + 1) → ℕ) :
    SpdeLetter.b i ≤ SpdeLetter.n u := (spdeLetter_b_lt_n i u).le

@[simp] theorem not_spdeLetter_n_lt_b {d : ℕ} (u : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    ¬ (SpdeLetter.n u < SpdeLetter.b i) := not_lt_of_gt (spdeLetter_b_lt_n i u)

@[simp] theorem not_spdeLetter_n_le_b {d : ℕ} (u : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    ¬ (SpdeLetter.n u ≤ SpdeLetter.b i) := not_le_of_gt (spdeLetter_b_lt_n i u)

end Alphabet

/-! ### 2. SPDE Rewriting System and Bergman's Diamond Lemma -/

section RewritingSystem

/-- Rule index for the SPDE word algebra presentation (`\eqref{relation_words}`). -/
inductive SpdeRuleIdx (d : ℕ) : Type
  | bb (i j : Fin (d + 1)) (hij : i < j)
  | nn (u v : Fin (d + 1) → ℕ) (huv : spdeIndexLt u v)
  | nb (u : Fin (d + 1) → ℕ) (i : Fin (d + 1))

/-- Left-hand rule word `w r` in `FreeMonoid (SpdeLetter d)`. -/
def spdeRuleLhs (d : ℕ) : SpdeRuleIdx d → FreeMonoid (SpdeLetter d)
  | .bb i j _ => FreeMonoid.of (.b j) * FreeMonoid.of (.b i)
  | .nn u v _ => FreeMonoid.of (.n v) * FreeMonoid.of (.n u)
  | .nb u i => FreeMonoid.of (.n u) * FreeMonoid.of (.b i)

@[simp, grind =] lemma spdeRuleLhs_bb (d : ℕ) (i j : Fin (d + 1)) (hij : i < j) :
    spdeRuleLhs d (.bb i j hij) = FreeMonoid.of (.b j) * FreeMonoid.of (.b i) := rfl

@[simp, grind =] lemma spdeRuleLhs_nn (d : ℕ) (u v : Fin (d + 1) → ℕ) (huv : spdeIndexLt u v) :
    spdeRuleLhs d (.nn u v huv) = FreeMonoid.of (.n v) * FreeMonoid.of (.n u) := rfl

@[simp, grind =] lemma spdeRuleLhs_nb (d : ℕ) (u : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    spdeRuleLhs d (.nb u i) = FreeMonoid.of (.n u) * FreeMonoid.of (.b i) := rfl

@[simp] lemma spdeRuleLhs_length (d : ℕ) (r : SpdeRuleIdx d) :
    (spdeRuleLhs d r).toList.length = 2 := by cases r <;> simp

lemma spdeRuleLhs_injective (d : ℕ) : Function.Injective (spdeRuleLhs d) := by
  intro r₁ r₂ h
  have hl := congr_arg FreeMonoid.toList h
  cases r₁ <;> cases r₂ <;> simp only [spdeRuleLhs_bb, spdeRuleLhs_nn, spdeRuleLhs_nb,
    FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at hl
  · cases hl.1; cases hl.2; rfl
  · cases hl.1
  · cases hl.1
  · cases hl.1
  · cases hl.1; cases hl.2; rfl
  · cases hl.2
  · cases hl.1
  · cases hl.2
  · cases hl.1; cases hl.2; rfl

/-- Right-hand side `rhs r` in `MonoidAlgebra R (FreeMonoid (SpdeLetter d))` encoding
`\eqref{relation_words}`, guarded by `0 < u i` to prevent `ℕ`-subtraction truncation. -/
noncomputable def spdeRuleRhs (R : Type*) [CommRing R] (d : ℕ) :
    SpdeRuleIdx d → MonoidAlgebra R (FreeMonoid (SpdeLetter d))
  | .bb i j _ => MonoidAlgebra.single (FreeMonoid.of (.b i) * FreeMonoid.of (.b j)) 1
  | .nn u v _ => MonoidAlgebra.single (FreeMonoid.of (.n u) * FreeMonoid.of (.n v)) 1
  | .nb u i => MonoidAlgebra.single (FreeMonoid.of (.b i) * FreeMonoid.of (.n u)) 1 +
      if 0 < u i then MonoidAlgebra.single (FreeMonoid.of (.n (u - Pi.single i 1))) 1 else 0

@[simp, grind =] lemma spdeRuleRhs_bb (R : Type*) [CommRing R] (d : ℕ) (i j : Fin (d + 1))
    (hij : i < j) : spdeRuleRhs R d (.bb i j hij) =
      MonoidAlgebra.single (FreeMonoid.of (.b i) * FreeMonoid.of (.b j)) 1 := rfl

@[simp, grind =] lemma spdeRuleRhs_nn (R : Type*) [CommRing R] (d : ℕ) (u v : Fin (d + 1) → ℕ)
    (huv : spdeIndexLt u v) : spdeRuleRhs R d (.nn u v huv) =
      MonoidAlgebra.single (FreeMonoid.of (.n u) * FreeMonoid.of (.n v)) 1 := rfl

@[simp, grind =] lemma spdeRuleRhs_nb (R : Type*) [CommRing R] (d : ℕ) (u : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) : spdeRuleRhs R d (.nb u i) =
      MonoidAlgebra.single (FreeMonoid.of (.b i) * FreeMonoid.of (.n u)) 1 +
        if 0 < u i then MonoidAlgebra.single (FreeMonoid.of (.n (u - Pi.single i 1))) 1
        else 0 := rfl

section DiamondLemma

open scoped FreeMonoid.DegLex

/-- Under `FreeMonoid.DegLex (SpdeLetter d)`, the SPDE rewriting system satisfies
`IsCompatibleSemigroupOrder` over any commutative ring `R`. -/
theorem isCompatibleSemigroupOrder_spdeRule (R : Type*) [CommRing R] (d : ℕ) :
    MonoidAlgebra.IsCompatibleSemigroupOrder (spdeRuleLhs d) (spdeRuleRhs R d) := by
  rw [MonoidAlgebra.isCompatibleSemigroupOrder_iff]
  refine ⟨fun A B B' C h ↦ FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both A C h, fun r U hU ↦ ?_⟩
  classical
  cases r with
  | bb i j hij =>
    rw [spdeRuleRhs_bb, MonoidAlgebra.coeff_single] at hU
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hU)
    rw [spdeRuleLhs_bb, FreeMonoid.DegLex.freeMonoid_lt_iff]
    exact Or.inr ⟨by simp, List.Lex.rel ((spdeLetter_b_lt_b_iff i j).mpr hij)⟩
  | nn u v huv =>
    rw [spdeRuleRhs_nn, MonoidAlgebra.coeff_single] at hU
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hU)
    rw [spdeRuleLhs_nn, FreeMonoid.DegLex.freeMonoid_lt_iff]
    exact Or.inr ⟨by simp, List.Lex.rel ((spdeLetter_n_lt_n_iff u v).mpr huv)⟩
  | nb u i =>
    rw [spdeRuleRhs_nb, MonoidAlgebra.coeff_add] at hU
    rcases Finset.mem_union.mp (Finsupp.support_add hU) with hU₁ | hU₂
    · rw [MonoidAlgebra.coeff_single] at hU₁
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hU₁)
      rw [spdeRuleLhs_nb, FreeMonoid.DegLex.freeMonoid_lt_iff]
      exact Or.inr ⟨by simp, List.Lex.rel (spdeLetter_b_lt_n i u)⟩
    · by_cases hui : 0 < u i
      · simp only [hui, ↓reduceIte, MonoidAlgebra.coeff_single] at hU₂
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hU₂)
        rw [spdeRuleLhs_nb, FreeMonoid.DegLex.freeMonoid_lt_iff]; exact Or.inl (by simp)
      · simp [hui] at hU₂

/-- All inclusion ambiguities of the SPDE rewriting system are vacuously resolvable. -/
theorem isInclusionResolvable_spdeRule (R : Type*) [CommRing R] (d : ℕ) :
    MonoidAlgebra.IsInclusionResolvable (spdeRuleLhs d) (spdeRuleRhs R d) := by
  rw [MonoidAlgebra.isInclusionResolvable_iff]
  intro r₁ r₂ A C hne hEq
  have hlen := congr_arg (fun w : FreeMonoid (SpdeLetter d) ↦ w.toList.length) hEq
  simp only [spdeRuleLhs_length, FreeMonoid.toList_mul, List.length_append] at hlen
  obtain rfl : A = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  obtain rfl : C = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  rw [one_mul, mul_one] at hEq
  exact (hne (spdeRuleLhs_injective d hEq)).elim

private lemma notMem_add {R α : Type*} [CommSemiring R] {x y : MonoidAlgebra R α} {a : α}
    (hx : a ∉ x.coeff.support) (hy : a ∉ y.coeff.support) : a ∉ (x + y).coeff.support := by
  classical exact fun h ↦ (Finset.mem_union.mp (Finsupp.support_add h)).elim hx hy

private lemma notMem_single {R α : Type*} [CommRing R] {V W : FreeMonoid α}
    (h : V.toList ≠ W.toList) : W ∉ (MonoidAlgebra.single V (1 : R)).coeff.support := by
  intro hm; rw [MonoidAlgebra.coeff_single] at hm
  exact h (congr_arg FreeMonoid.toList
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hm)).symm)

private lemma notMem_ite {R α : Type*} [CommRing R] {P : Prop} [Decidable P]
    {V W : FreeMonoid α} (h : V.toList ≠ W.toList) :
    W ∉ (if P then MonoidAlgebra.single V (1 : R) else 0).coeff.support := by
  split_ifs; exacts [notMem_single h, by simp]

private lemma red_single {R : Type*} [CommRing R] {d : ℕ}
    (A C : FreeMonoid (SpdeLetter d)) (r : SpdeRuleIdx d) :
    MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
      (MonoidAlgebra.single (A * spdeRuleLhs d r * C) (1 : R))
      (MonoidAlgebra.single A 1 * spdeRuleRhs R d r * MonoidAlgebra.single C 1) := by
  have h := MonoidAlgebra.ReducesTo.elemReduce (spdeRuleLhs d) (spdeRuleRhs R d) A r C
    (MonoidAlgebra.single (A * spdeRuleLhs d r * C) (1 : R))
  rwa [MonoidAlgebra.elemReduce_single_eq, one_smul] at h

private lemma red_add {R : Type*} [CommRing R] {d : ℕ}
    (A C : FreeMonoid (SpdeLetter d)) (r : SpdeRuleIdx d)
    (rest : MonoidAlgebra R (FreeMonoid (SpdeLetter d)))
    (hrest : A * spdeRuleLhs d r * C ∉ rest.coeff.support) :
    MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
      (MonoidAlgebra.single (A * spdeRuleLhs d r * C) (1 : R) + rest)
      (MonoidAlgebra.single A 1 * spdeRuleRhs R d r * MonoidAlgebra.single C 1 + rest) := by
  have h := MonoidAlgebra.ReducesTo.elemReduce (spdeRuleLhs d) (spdeRuleRhs R d) A r C
    (MonoidAlgebra.single (A * spdeRuleLhs d r * C) (1 : R) + rest)
  rwa [map_add, MonoidAlgebra.elemReduce_single_eq, one_smul,
    MonoidAlgebra.elemReduce_eq_self_of_notMem_support hrest] at h

private lemma red_bb {R : Type*} [CommRing R] {d : ℕ} (A C : FreeMonoid (SpdeLetter d))
    {i j : Fin (d + 1)} (hij : i < j) (rest : MonoidAlgebra R (FreeMonoid (SpdeLetter d)))
    (hrest : A * FreeMonoid.of (.b j) * FreeMonoid.of (.b i) * C ∉ rest.coeff.support) :
    MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
      (MonoidAlgebra.single (A * FreeMonoid.of (.b j) * FreeMonoid.of (.b i) * C) (1 : R) + rest)
      (MonoidAlgebra.single (A * FreeMonoid.of (.b i) * FreeMonoid.of (.b j) * C) 1 + rest) := by
  simpa [spdeRuleLhs_bb, spdeRuleRhs_bb, MonoidAlgebra.single_mul_single, mul_assoc] using
    red_add A C (.bb i j hij) rest (by simpa [spdeRuleLhs_bb, mul_assoc] using hrest)

private lemma red_nn {R : Type*} [CommRing R] {d : ℕ} (A C : FreeMonoid (SpdeLetter d))
    {u v : Fin (d + 1) → ℕ} (huv : spdeIndexLt u v)
    (rest : MonoidAlgebra R (FreeMonoid (SpdeLetter d)))
    (hrest : A * FreeMonoid.of (.n v) * FreeMonoid.of (.n u) * C ∉ rest.coeff.support) :
    MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
      (MonoidAlgebra.single (A * FreeMonoid.of (.n v) * FreeMonoid.of (.n u) * C) (1 : R) + rest)
      (MonoidAlgebra.single (A * FreeMonoid.of (.n u) * FreeMonoid.of (.n v) * C) 1 + rest) := by
  simpa [spdeRuleLhs_nn, spdeRuleRhs_nn, MonoidAlgebra.single_mul_single, mul_assoc] using
    red_add A C (.nn u v huv) rest (by simpa [spdeRuleLhs_nn, mul_assoc] using hrest)

private lemma red_nb {R : Type*} [CommRing R] {d : ℕ} (A C : FreeMonoid (SpdeLetter d))
    (u : Fin (d + 1) → ℕ) (i : Fin (d + 1)) (rest : MonoidAlgebra R (FreeMonoid (SpdeLetter d)))
    (hrest : A * FreeMonoid.of (.n u) * FreeMonoid.of (.b i) * C ∉ rest.coeff.support) :
    MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
      (MonoidAlgebra.single (A * FreeMonoid.of (.n u) * FreeMonoid.of (.b i) * C) (1 : R) + rest)
      (MonoidAlgebra.single (A * FreeMonoid.of (.b i) * FreeMonoid.of (.n u) * C) 1 +
        (if 0 < u i then MonoidAlgebra.single (A * FreeMonoid.of (.n (u - Pi.single i 1)) * C) 1
         else 0) + rest) := by
  have h := red_add A C (.nb u i) rest (by simpa [spdeRuleLhs_nb, mul_assoc] using hrest)
  by_cases hui : 0 < u i <;>
    simpa [spdeRuleLhs_nb, spdeRuleRhs_nb, hui, add_mul, mul_add,
      MonoidAlgebra.single_mul_single, mul_assoc] using h

private lemma reducesTo_of_eq {R : Type*} [CommRing R] {d : ℕ}
    {a b : MonoidAlgebra R (FreeMonoid (SpdeLetter d))} (h : a = b) :
    MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d) a b :=
  h ▸ .refl a

private lemma overlap_bbb {R : Type*} [CommRing R] (d : ℕ) (i j k : Fin (d + 1))
    (hij : i < j) (hjk : j < k) :
    ∃ z : MonoidAlgebra R (FreeMonoid (SpdeLetter d)),
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (spdeRuleRhs R d (.bb j k hjk) * MonoidAlgebra.single (FreeMonoid.of (.b i)) 1) z ∧
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (MonoidAlgebra.single (FreeMonoid.of (.b k)) 1 * spdeRuleRhs R d (.bb i j hij)) z := by
  have hik := hij.trans hjk
  refine ⟨MonoidAlgebra.single (FreeMonoid.of (.b i) * .of (.b j) * .of (.b k)) 1, ?_, ?_⟩
  · have h1 := red_single (R := R) (FreeMonoid.of (.b j)) 1 (.bb i k hik)
    have h2 := red_single (R := R) 1 (FreeMonoid.of (.b k)) (.bb i j hij)
    simp only [spdeRuleLhs_bb, spdeRuleRhs_bb, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      mul_assoc] at h1 h2
    rw [spdeRuleRhs_bb, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]; exact h1.trans h2
  · have h1 := red_single (R := R) 1 (FreeMonoid.of (.b j)) (.bb i k hik)
    have h2 := red_single (R := R) (FreeMonoid.of (.b i)) 1 (.bb j k hjk)
    simp only [spdeRuleLhs_bb, spdeRuleRhs_bb, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      mul_assoc] at h1 h2
    rw [spdeRuleRhs_bb, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]; exact h1.trans h2

private lemma overlap_nnn {R : Type*} [CommRing R] (d : ℕ) (u v w : Fin (d + 1) → ℕ)
    (huv : spdeIndexLt u v) (hvw : spdeIndexLt v w) :
    ∃ z : MonoidAlgebra R (FreeMonoid (SpdeLetter d)),
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (spdeRuleRhs R d (.nn v w hvw) * MonoidAlgebra.single (FreeMonoid.of (.n u)) 1) z ∧
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (MonoidAlgebra.single (FreeMonoid.of (.n w)) 1 * spdeRuleRhs R d (.nn u v huv)) z := by
  have huw := spdeIndexLt_trans huv hvw
  refine ⟨MonoidAlgebra.single (FreeMonoid.of (.n u) * .of (.n v) * .of (.n w)) 1, ?_, ?_⟩
  · have h1 := red_single (R := R) (FreeMonoid.of (.n v)) 1 (.nn u w huw)
    have h2 := red_single (R := R) 1 (FreeMonoid.of (.n w)) (.nn u v huv)
    simp only [spdeRuleLhs_nn, spdeRuleRhs_nn, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      mul_assoc] at h1 h2
    rw [spdeRuleRhs_nn, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]; exact h1.trans h2
  · have h1 := red_single (R := R) 1 (FreeMonoid.of (.n v)) (.nn u w huw)
    have h2 := red_single (R := R) (FreeMonoid.of (.n u)) 1 (.nn v w hvw)
    simp only [spdeRuleLhs_nn, spdeRuleRhs_nn, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      mul_assoc] at h1 h2
    rw [spdeRuleRhs_nn, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]; exact h1.trans h2

private lemma overlap_nbb {R : Type*} [CommRing R] (d : ℕ) (u : Fin (d + 1) → ℕ)
    (i j : Fin (d + 1)) (hij : i < j) :
    ∃ z : MonoidAlgebra R (FreeMonoid (SpdeLetter d)),
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (spdeRuleRhs R d (.nb u j) * MonoidAlgebra.single (FreeMonoid.of (.b i)) 1) z ∧
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (MonoidAlgebra.single (FreeMonoid.of (.n u)) 1 * spdeRuleRhs R d (.bb i j hij)) z := by
  let fb (x : Fin (d + 1)) := FreeMonoid.of (SpdeLetter.b x)
  let fn (x : Fin (d + 1) → ℕ) := FreeMonoid.of (SpdeLetter.n x)
  let sg (W : FreeMonoid (SpdeLetter d)) : MonoidAlgebra R _ := MonoidAlgebra.single W 1
  let t0 := sg (fb i * fb j * fn u)
  let ti := if 0 < u i then sg (fb j * fn (u - Pi.single i 1)) else 0
  let tj := if 0 < u j then sg (fb i * fn (u - Pi.single j 1)) else 0
  let tij := if 0 < u i ∧ 0 < u j then sg (fn (u - Pi.single i 1 - Pi.single j 1)) else 0
  have hcomm : u - Pi.single j 1 - Pi.single i 1 = u - Pi.single i 1 - Pi.single j 1 := by
    ext k; simp only [Pi.sub_apply]; omega
  refine ⟨t0 + ti + tj + tij, ?_, ?_⟩
  · have h1 := red_nb (fb j) 1 u i
      (if 0 < u j then sg (fn (u - Pi.single j 1) * fb i) else 0) (notMem_ite (by simp [fb, fn]))
    have h2 := red_bb 1 (fn u) hij
      (ti + if 0 < u j then sg (fn (u - Pi.single j 1) * fb i) else 0)
      (notMem_add (notMem_ite (by simp [fb, fn])) (notMem_ite (by simp [fb, fn])))
    refine (reducesTo_of_eq (by simp [spdeRuleRhs_nb, add_mul, ite_mul, zero_mul,
      MonoidAlgebra.single_mul_single, sg, fb, fn, mul_assoc])).trans (h1.trans ?_)
    refine (reducesTo_of_eq (by simp [ti, sg, fb, fn]; abel)).trans (h2.trans ?_)
    by_cases huj : 0 < u j
    · have hpi : (Pi.single j (1 : ℕ) : Fin (d + 1) → ℕ) i = 0 := Pi.single_eq_of_ne hij.ne 1
      have h3 := red_nb 1 1 (u - Pi.single j 1) i (t0 + ti)
        (notMem_add (notMem_single (by simp [fb, fn])) (notMem_ite (by simp [fb, fn])))
      refine (reducesTo_of_eq (by simp [huj, t0, sg, fb, fn]; abel)).trans
        (h3.trans (reducesTo_of_eq ?_))
      by_cases hui : 0 < u i
      · simp [tj, tij, sg, fb, fn, huj, hui, hpi, hcomm]; abel
      · simp [tj, tij, sg, fb, fn, huj, hui, hpi]; abel
    · exact reducesTo_of_eq (by simp [t0, tj, tij, sg, fb, fn, huj])
  · have h1 := red_nb (R := R) 1 (fb j) u i 0 (by simp)
    have h2 := red_nb (fb i) 1 u j
      (if 0 < u i then sg (fn (u - Pi.single i 1) * fb j) else 0) (notMem_ite (by simp [fb, fn]))
    refine (reducesTo_of_eq (by simp [spdeRuleRhs_bb, MonoidAlgebra.single_mul_single,
      fb, mul_assoc])).trans (h1.trans ?_)
    refine (reducesTo_of_eq (by simp [sg, fb, fn, mul_assoc])).trans (h2.trans ?_)
    by_cases hui : 0 < u i
    · have hpi : (Pi.single i (1 : ℕ) : Fin (d + 1) → ℕ) j = 0 := Pi.single_eq_of_ne hij.ne' 1
      have h3 := red_nb 1 1 (u - Pi.single i 1) j (t0 + tj)
        (notMem_add (notMem_single (by simp [fb, fn])) (notMem_ite (by simp [fb, fn])))
      refine (reducesTo_of_eq (by simp [hui, t0, tj, sg, fb, fn, mul_assoc]; abel)).trans
        (h3.trans (reducesTo_of_eq ?_))
      by_cases huj : 0 < u j
      · simp [ti, tij, sg, fb, fn, hui, huj, hpi]; abel
      · simp [ti, tij, sg, fb, fn, hui, huj, hpi]; abel
    · exact reducesTo_of_eq (by simp [t0, ti, tj, tij, sg, fb, fn, hui, mul_assoc])

private lemma toList_nn_ne {d : ℕ} {a b c e : Fin (d + 1) → ℕ} (h : b ≠ e) :
    (FreeMonoid.of (SpdeLetter.n a) * FreeMonoid.of (SpdeLetter.n b)).toList ≠
      (1 * FreeMonoid.of (SpdeLetter.n c) * FreeMonoid.of (SpdeLetter.n e) * 1).toList := by
  simp only [one_mul, mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
    List.nil_append, ne_eq, List.cons.injEq, SpdeLetter.n.injEq, and_true]
  exact fun ⟨_, hbe⟩ ↦ h hbe

private lemma overlap_nnb {R : Type*} [CommRing R] (d : ℕ) (u v : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (huv : spdeIndexLt u v) :
    ∃ z : MonoidAlgebra R (FreeMonoid (SpdeLetter d)),
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (spdeRuleRhs R d (.nn u v huv) * MonoidAlgebra.single (FreeMonoid.of (.b i)) 1) z ∧
      MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (MonoidAlgebra.single (FreeMonoid.of (.n v)) 1 * spdeRuleRhs R d (.nb u i)) z := by
  classical
  let fb (x : Fin (d + 1)) := FreeMonoid.of (SpdeLetter.b x)
  let fn (x : Fin (d + 1) → ℕ) := FreeMonoid.of (SpdeLetter.n x)
  let sg (W : FreeMonoid (SpdeLetter d)) : MonoidAlgebra R _ := MonoidAlgebra.single W 1
  let t0 := sg (fb i * fn u * fn v)
  let tu := if 0 < u i then sg (fn (u - Pi.single i 1) * fn v) else 0
  let tv := if 0 < v i then
    if spdeIndexLt (v - Pi.single i 1) u then sg (fn (v - Pi.single i 1) * fn u)
    else sg (fn u * fn (v - Pi.single i 1)) else 0
  have huv_ne : u ≠ v := fun h ↦ spdeIndexLt_irrefl u (h ▸ huv)
  have hsub_ne : ∀ (w : Fin (d + 1) → ℕ), 0 < w i → w - Pi.single i 1 ≠ w := fun w hw heq ↦ by
    have hci := congr_fun heq i; simp only [Pi.sub_apply, Pi.single_eq_same] at hci; omega
  refine ⟨t0 + tu + tv, ?_, ?_⟩
  · have h1 := red_nb (R := R) (fn u) 1 v i 0 (by simp)
    have h2 := red_nb 1 (fn v) u i
      (if 0 < v i then sg (fn u * fn (v - Pi.single i 1)) else 0) (notMem_ite (by simp [fn]))
    refine (reducesTo_of_eq (by simp [spdeRuleRhs_nn, MonoidAlgebra.single_mul_single,
      fn])).trans (h1.trans ?_)
    refine (reducesTo_of_eq (by simp [sg, fn])).trans (h2.trans ?_)
    by_cases hvi : 0 < v i
    · by_cases hvu : spdeIndexLt (v - Pi.single i 1) u
      · have h3 := red_nn 1 1 hvu (t0 + tu) (notMem_add (notMem_single (by simp [fb, fn]))
          (notMem_ite (toList_nn_ne (hsub_ne v hvi).symm)))
        refine (reducesTo_of_eq (by simp [hvi, t0, tu, sg, fb, fn]; abel)).trans
          (h3.trans (reducesTo_of_eq (by simp [tv, hvi, hvu, sg, fn]; abel)))
      · exact reducesTo_of_eq (by simp [t0, tu, tv, hvi, hvu, sg, fb, fn])
    · exact reducesTo_of_eq (by simp [t0, tu, tv, hvi, sg, fb, fn])
  · have h1 := red_nb 1 (fn u) v i
      (if 0 < u i then sg (fn v * fn (u - Pi.single i 1)) else 0) (notMem_ite (by simp [fn]))
    have h2 := red_nn (fb i) 1 huv
      ((if 0 < v i then sg (fn (v - Pi.single i 1) * fn u) else 0) +
        if 0 < u i then sg (fn v * fn (u - Pi.single i 1)) else 0)
      (notMem_add (notMem_ite (by simp [fb, fn])) (notMem_ite (by simp [fb, fn])))
    refine (reducesTo_of_eq (by simp [spdeRuleRhs_nb, mul_add, mul_ite, mul_zero,
      MonoidAlgebra.single_mul_single, sg, fn, mul_assoc])).trans (h1.trans ?_)
    refine (reducesTo_of_eq (by simp [sg, fb, fn]; abel)).trans (h2.trans ?_)
    have h3 : MonoidAlgebra.ReducesTo (spdeRuleLhs d) (spdeRuleRhs R d)
        (sg (fb i * fn u * fn v * 1) +
          ((if 0 < v i then sg (fn (v - Pi.single i 1) * fn u) else 0) +
            if 0 < u i then sg (fn v * fn (u - Pi.single i 1)) else 0))
        (t0 + tu + if 0 < v i then sg (fn (v - Pi.single i 1) * fn u) else 0) := by
      by_cases hui : 0 < u i
      · have hs := red_nn 1 1 (spdeIndexLt_trans (spdeIndexLt_sub_single hui) huv)
          (t0 + if 0 < v i then sg (fn (v - Pi.single i 1) * fn u) else 0)
          (notMem_add (notMem_single (by simp [fb, fn]))
            (notMem_ite (toList_nn_ne (hsub_ne u hui).symm)))
        refine (reducesTo_of_eq (by simp [hui, t0, sg, fb, fn]; abel)).trans
          (hs.trans (reducesTo_of_eq (by simp [tu, hui, sg, fn]; abel)))
      · exact reducesTo_of_eq (by simp [t0, tu, hui, sg, fb, fn])
    refine h3.trans ?_
    by_cases hvi : 0 < v i
    · rcases spdeIndexLt_trichotomous u (v - Pi.single i 1) with huv' | huv' | hvu'
      · have hnot : ¬ spdeIndexLt (v - Pi.single i 1) u :=
          fun h ↦ spdeIndexLt_irrefl u (spdeIndexLt_trans huv' h)
        have hs := red_nn 1 1 huv' (t0 + tu)
          (notMem_add (notMem_single (by simp [fb, fn])) (notMem_ite (toList_nn_ne huv_ne.symm)))
        refine (reducesTo_of_eq (by simp [hvi, sg, fn]; abel)).trans
          (hs.trans (reducesTo_of_eq (by simp [tv, hvi, hnot, sg, fn]; abel)))
      · exact reducesTo_of_eq (by simp [tv, hvi, huv'])
      · exact reducesTo_of_eq (by simp [tv, hvi, hvu'])
    · exact reducesTo_of_eq (by simp [tv, hvi])

/-- Every overlap ambiguity of the SPDE rewriting system is resolvable. -/
theorem isOverlapResolvable_spdeRule (R : Type*) [CommRing R] (d : ℕ) :
    MonoidAlgebra.IsOverlapResolvable (spdeRuleLhs d) (spdeRuleRhs R d) := by
  rw [MonoidAlgebra.isOverlapResolvable_iff]
  intro r₁ r₂ A B C hA hB hC h₁ h₂
  have h1 := congr_arg (fun w : FreeMonoid (SpdeLetter d) ↦ w.toList.length) h₁
  have h2 := congr_arg (fun w : FreeMonoid (SpdeLetter d) ↦ w.toList.length) h₂
  simp only [spdeRuleLhs_length, FreeMonoid.toList_mul, List.length_append] at h1 h2
  have hl0 : ∀ {W : FreeMonoid (SpdeLetter d)}, W ≠ 1 → W.toList.length ≠ 0 :=
    fun hW h0 ↦ hW (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hA0 := hl0 hA; have hB0 := hl0 hB; have hC0 := hl0 hC
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by omega : A.toList.length = 1)
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (by omega : B.toList.length = 1)
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (by omega : C.toList.length = 1)
  obtain rfl : A = FreeMonoid.of a := FreeMonoid.ext ha
  obtain rfl : B = FreeMonoid.of b := FreeMonoid.ext hb
  obtain rfl : C = FreeMonoid.of c := FreeMonoid.ext hc
  have hl₁ := congr_arg FreeMonoid.toList h₁
  have hl₂ := congr_arg FreeMonoid.toList h₂
  cases r₁ with
  | bb j k hjk =>
    simp only [spdeRuleLhs_bb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.cons.injEq, and_true] at hl₁
    rcases hl₁ with ⟨rfl, rfl⟩
    cases r₂ with
    | bb i j' hij =>
      simp only [spdeRuleLhs_bb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq, SpdeLetter.b.injEq, and_true] at hl₂
      rcases hl₂ with ⟨hj', rfl⟩; subst j'; exact overlap_bbb d i j k hij hjk
    | nn _ _ _ | nb _ _ => simp at hl₂
  | nn v w hvw =>
    simp only [spdeRuleLhs_nn, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.cons.injEq, and_true] at hl₁
    rcases hl₁ with ⟨rfl, rfl⟩
    cases r₂ with
    | bb _ _ _ => simp at hl₂
    | nn u v' huv =>
      simp only [spdeRuleLhs_nn, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq, SpdeLetter.n.injEq, and_true] at hl₂
      rcases hl₂ with ⟨hv', rfl⟩; subst v'; exact overlap_nnn d u v w huv hvw
    | nb u i =>
      simp only [spdeRuleLhs_nb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq, SpdeLetter.n.injEq, and_true] at hl₂
      rcases hl₂ with ⟨hu, rfl⟩; subst u; exact overlap_nnb d v w i hvw
  | nb u j =>
    simp only [spdeRuleLhs_nb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.cons.injEq, and_true] at hl₁
    rcases hl₁ with ⟨rfl, rfl⟩
    cases r₂ with
    | bb i j' hij =>
      simp only [spdeRuleLhs_bb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq, SpdeLetter.b.injEq, and_true] at hl₂
      rcases hl₂ with ⟨hj', rfl⟩; subst j'; exact overlap_nbb d u i j hij
    | nn _ _ _ | nb _ _ => simp at hl₂

/-- Every element of `MonoidAlgebra R (FreeMonoid (SpdeLetter d))` is reduction-unique. -/
theorem isReductionUnique_spdeRule (R : Type*) [CommRing R] (d : ℕ)
    (a : MonoidAlgebra R (FreeMonoid (SpdeLetter d))) :
    MonoidAlgebra.IsReductionUnique (spdeRuleLhs d) (spdeRuleRhs R d) a :=
  (MonoidAlgebra.forall_isReductionUnique_iff_resolvable
    (isCompatibleSemigroupOrder_spdeRule R d)).mpr
    ⟨isOverlapResolvable_spdeRule R d, isInclusionResolvable_spdeRule R d⟩ a

/-- Bergman's Diamond Lemma direct-sum decomposition for the SPDE rewriting system. -/
theorem isCompl_spdeRule (R : Type*) [CommRing R] (d : ℕ) :
    IsCompl (MonoidAlgebra.irreducibleSubmodule R (spdeRuleLhs d))
      (MonoidAlgebra.ruleSubmodule R (spdeRuleLhs d) (spdeRuleRhs R d)) :=
  (MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_iff_resolvable
    (isCompatibleSemigroupOrder_spdeRule R d)).mpr
    ⟨isOverlapResolvable_spdeRule R d, isInclusionResolvable_spdeRule R d⟩

end DiamondLemma

end RewritingSystem

/-! ### 3. SPDE Word Algebra `SpdeAlg` and Canonical Basis `CanonWord` -/

section WordAlgebraAndBasis

/-- The noncommutative SPDE word algebra `\mathcal{A}` (`\eqref{relation_words}`) over `R`. -/
abbrev SpdeAlg (R : Type*) [CommRing R] (d : ℕ) :=
  RingQuot (FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d))

/-- Generator `b_i` (representing `\partial_{x_i}`) in `SpdeAlg R d`. -/
noncomputable def genB {R : Type*} [CommRing R] {d : ℕ} (i : Fin (d + 1)) : SpdeAlg R d :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.b i))

/-- Generator `n_u` (representing `\partial_{u^{(\mathbf{n})}}`) in `SpdeAlg R d`. -/
noncomputable def genN {R : Type*} [CommRing R] {d : ℕ} (u : Fin (d + 1) → ℕ) : SpdeAlg R d :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.n u))

private lemma equivMonoidAlgebra_iota {R : Type*} [CommRing R] {d : ℕ} (x : SpdeLetter d) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- The spatial derivative generators `b_i` pairwise commute in `SpdeAlg R d`. -/
theorem genB_comm {R : Type*} [CommRing R] {d : ℕ} (i j : Fin (d + 1)) :
    (genB i : SpdeAlg R d) * genB j = genB j * genB i := by
  have hlt : ∀ {a b : Fin (d + 1)}, a < b → (genB a : SpdeAlg R d) * genB b = genB b * genB a :=
    fun {a b} hab ↦ by
      have hrel : FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d)
          (FreeAlgebra.ι R (.b b) * FreeAlgebra.ι R (.b a))
          (FreeAlgebra.ι R (.b a) * FreeAlgebra.ι R (.b b)) := by
        rw [FreeAlgebra.ruleRel_iff]
        refine ⟨.bb a b hab, ?_, ?_⟩ <;>
          simp [map_mul, equivMonoidAlgebra_iota, MonoidAlgebra.single_mul_single]
      simpa only [genB, ← map_mul] using (RingQuot.mkAlgHom_rel R hrel).symm
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij
  · rfl
  · exact (hlt hji).symm

/-- The multi-index derivative generators `n_u` pairwise commute in `SpdeAlg R d`. -/
theorem genN_comm {R : Type*} [CommRing R] {d : ℕ} (u v : Fin (d + 1) → ℕ) :
    (genN u : SpdeAlg R d) * genN v = genN v * genN u := by
  have hlt : ∀ {a b : Fin (d + 1) → ℕ}, spdeIndexLt a b →
      (genN a : SpdeAlg R d) * genN b = genN b * genN a :=
    fun {a b} hab ↦ by
      have hrel : FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d)
          (FreeAlgebra.ι R (.n b) * FreeAlgebra.ι R (.n a))
          (FreeAlgebra.ι R (.n a) * FreeAlgebra.ι R (.n b)) := by
        rw [FreeAlgebra.ruleRel_iff]
        refine ⟨.nn a b hab, ?_, ?_⟩ <;>
          simp [map_mul, equivMonoidAlgebra_iota, MonoidAlgebra.single_mul_single]
      simpa only [genN, ← map_mul] using (RingQuot.mkAlgHom_rel R hrel).symm
  rcases spdeIndexLt_trichotomous u v with huv | rfl | hvu
  · exact hlt huv
  · rfl
  · exact (hlt hvu).symm

/-- Noncommutative commutation relation between `n_u` and `b_i` in `SpdeAlg R d`
(`\eqref{relation_words}`): `n_u * b_i = b_i * n_u + (if 0 < u i then n_{u - e_i} else 0)`. -/
theorem genN_mul_genB {R : Type*} [CommRing R] {d : ℕ} (u : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) :
    (genN u : SpdeAlg R d) * genB i =
      genB i * genN u + if 0 < u i then genN (u - Pi.single i 1) else 0 := by
  have hrel : FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d)
      (FreeAlgebra.ι R (.n u) * FreeAlgebra.ι R (.b i))
      (FreeAlgebra.ι R (.b i) * FreeAlgebra.ι R (.n u) +
        if 0 < u i then FreeAlgebra.ι R (.n (u - Pi.single i 1)) else 0) := by
    rw [FreeAlgebra.ruleRel_iff]
    refine ⟨.nb u i, ?_, ?_⟩
    · simp [map_mul, equivMonoidAlgebra_iota, MonoidAlgebra.single_mul_single]
    · by_cases hui : 0 < u i <;>
        simp [hui, map_add, map_mul, equivMonoidAlgebra_iota, MonoidAlgebra.single_mul_single]
  by_cases hui : 0 < u i <;>
    simpa [genB, genN, hui, map_add, map_mul] using RingQuot.mkAlgHom_rel R hrel

/-- Canonical normal-form basis index `(u, v)` of `\mathcal{A}_c`. -/
abbrev CanonWord (d : ℕ) := (Fin (d + 1) → ℕ) × ((Fin (d + 1) → ℕ) →₀ ℕ)

/-- Count occurrences of `b_i` in a list of `SpdeLetter d`. -/
def countB {d : ℕ} (l : List (SpdeLetter d)) (i : Fin (d + 1)) : ℕ := l.count (.b i)

/-- Count occurrences of `n_u` in a list of `SpdeLetter d`. -/
noncomputable def countN {d : ℕ} : List (SpdeLetter d) → ((Fin (d + 1) → ℕ) →₀ ℕ)
  | [] => 0
  | .b _ :: xs => countN xs
  | .n u :: xs => countN xs + Finsupp.single u 1

private lemma countN_apply {d : ℕ} (l : List (SpdeLetter d)) (u : Fin (d + 1) → ℕ) :
    countN l u = l.count (.n u) := by
  induction l with
  | nil => simp [countN]
  | cons x xs ih => cases x with
    | b _ => simp [countN, ih]
    | n v => by_cases h : v = u <;> simp [countN, ih, h]

/-- Multiplicity of `SpdeLetter d` in `v : (Fin (d + 1) → ℕ) →₀ ℕ`. -/
def spdeLetterCount {d : ℕ} (v : (Fin (d + 1) → ℕ) →₀ ℕ) : SpdeLetter d → ℕ
  | .b _ => 0
  | .n m => v m

/-- Canonical normal-form `FreeMonoid` word of `b`-letters for `u : Fin (d + 1) → ℕ`. -/
def canonB {d : ℕ} (u : Fin (d + 1) → ℕ) : FreeMonoid (SpdeLetter d) :=
  FreeMonoid.ofList ((List.finRange (d + 1)).flatMap fun i ↦ List.replicate (u i) (.b i))

/-- Canonical normal-form `FreeMonoid` word of `n`-letters for `v : (Fin (d + 1) → ℕ) →₀ ℕ`. -/
noncomputable def canonN {d : ℕ} (v : (Fin (d + 1) → ℕ) →₀ ℕ) : FreeMonoid (SpdeLetter d) :=
  FreeMonoid.ofList
    (((v.support.image SpdeLetter.n).sort (· ≤ ·)).flatMap
      fun x ↦ List.replicate (spdeLetterCount v x) x)

/-- Canonical normal-form word in `FreeMonoid (SpdeLetter d)` associated to `(u, v)`. -/
noncomputable def canonToFreeMonoid {d : ℕ} (c : CanonWord d) : FreeMonoid (SpdeLetter d) :=
  canonB c.1 * canonN c.2

private lemma sortedLE_flatMap_replicate {α : Type*} [LinearOrder α] (f : α → ℕ) :
    ∀ {L : List α}, L.Pairwise (· ≤ ·) → (L.flatMap fun x ↦ List.replicate (f x) x).SortedLE
  | [], _ => List.sortedLE_nil
  | x :: xs, hL => by
    rw [List.pairwise_cons] at hL; rw [List.flatMap_cons, List.sortedLE_append]
    refine ⟨List.sortedLE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl)),
      sortedLE_flatMap_replicate f hL.2, fun a ha b hb ↦ ?_⟩
    rw [(List.mem_replicate.mp ha).2]
    rcases List.mem_flatMap.mp hb with ⟨y, hy, hby⟩
    rw [(List.mem_replicate.mp hby).2]; exact hL.1 y hy

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ {L : List α}, L.Nodup → ∀ y : α,
      (L.flatMap fun x ↦ List.replicate (f x) x).count y = if y ∈ L then f y else 0
  | [], _, y => by simp
  | x :: xs, hL, y => by
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.count_append, count_flatMap_replicate f hL.2 y]
    by_cases hyx : y = x
    · subst hyx; simp [hL.1]
    · simp [List.count_replicate, beq_false_of_ne (Ne.symm hyx), hyx]

/-- Every canonical word `canonToFreeMonoid c` has a sorted letter list. -/
lemma sortedLE_canonToFreeMonoid {d : ℕ} (c : CanonWord d) :
    (canonToFreeMonoid c).toList.SortedLE := by
  rw [canonToFreeMonoid, FreeMonoid.toList_mul, List.sortedLE_append]
  have hB : (canonB c.1).toList.SortedLE := by
    have hm : ((List.finRange (d + 1)).map SpdeLetter.b).Pairwise (· ≤ ·) :=
      (List.sortedLT_finRange (d + 1)).pairwise.map SpdeLetter.b fun _ _ h ↦
        ((spdeLetter_b_lt_b_iff _ _).mpr h).le
    rw [show (canonB c.1).toList = ((List.finRange (d + 1)).map SpdeLetter.b).flatMap
        fun x ↦ List.replicate (match x with | .b i => c.1 i | .n _ => 0) x from by
      simp [canonB, List.flatMap_map]]
    exact sortedLE_flatMap_replicate _ hm
  have hN : (canonN c.2).toList.SortedLE :=
    sortedLE_flatMap_replicate (spdeLetterCount c.2) (Finset.pairwise_sort _ _)
  refine ⟨hB, hN, fun a ha b hb ↦ ?_⟩
  simp only [canonB, FreeMonoid.toList_ofList, List.mem_flatMap, List.mem_finRange,
    List.mem_replicate, true_and] at ha
  rcases ha with ⟨i, _, rfl⟩
  simp only [canonN, FreeMonoid.toList_ofList, List.mem_flatMap, Finset.mem_sort,
    Finset.mem_image, Finsupp.mem_support_iff, List.mem_replicate] at hb
  rcases hb with ⟨x, ⟨m, _, rfl⟩, _, rfl⟩; exact spdeLetter_b_le_n i m

private lemma countB_canonB {d : ℕ} (u : Fin (d + 1) → ℕ) : countB (canonB u).toList = u := by
  ext i
  have hnd : ((List.finRange (d + 1)).map SpdeLetter.b).Nodup :=
    (List.nodup_finRange (d + 1)).map fun _ _ h ↦ SpdeLetter.b.inj h
  rw [countB, show (canonB u).toList = ((List.finRange (d + 1)).map SpdeLetter.b).flatMap
      fun x ↦ List.replicate (match x with | .b j => u j | .n _ => 0) x from by
    simp [canonB, List.flatMap_map], count_flatMap_replicate _ hnd (.b i)]
  simp

private lemma countN_canonB {d : ℕ} (u : Fin (d + 1) → ℕ) : countN (canonB u).toList = 0 := by
  ext m; rw [countN_apply]
  simp [canonB, List.count_eq_zero, List.mem_flatMap, List.mem_replicate]

private lemma countB_canonN {d : ℕ} (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    countB (canonN v).toList = 0 := by
  ext i; simp [countB, canonN, List.count_eq_zero, List.mem_flatMap, List.mem_replicate]

private lemma countN_canonN {d : ℕ} (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    countN (canonN v).toList = v := by
  ext m; rw [countN_apply]
  change (((v.support.image SpdeLetter.n).sort (· ≤ ·)).flatMap
    fun x ↦ List.replicate (spdeLetterCount v x) x).count (.n m) = v m
  refine (count_flatMap_replicate (spdeLetterCount v) (Finset.sort_nodup _ _) (.n m)).trans ?_
  simp only [Finset.mem_sort, Finset.mem_image, Finsupp.mem_support_iff, SpdeLetter.n.injEq,
    exists_eq_right, spdeLetterCount]
  by_cases hm : v m = 0 <;> simp [hm]

private lemma eq_of_perm_of_sortedLE {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.SortedLE → l₂.SortedLE → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l₁, b :: l₂, hp, hs₁, hs₂ => by
    rw [List.sortedLE_cons] at hs₁ hs₂
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb'
        · rfl
        · exact le_antisymm (hs₁.1 b hb') (hs₂.1 a ha')
    subst hab; exact congrArg (a :: ·) (eq_of_perm_of_sortedLE hp.cons_inv hs₁.2 hs₂.2)

private lemma isChain_le_of_no_rule {d : ℕ} :
    ∀ {l : List (SpdeLetter d)},
      (∀ (A C : List (SpdeLetter d)) (r : SpdeRuleIdx d),
        l ≠ A ++ (spdeRuleLhs d r).toList ++ C) → l.IsChain (· ≤ ·)
  | [], _ => .nil
  | [x], _ => .singleton x
  | x :: y :: xs, h => by
    rw [List.isChain_cons_cons]
    refine ⟨?_, isChain_le_of_no_rule fun A C r hEq ↦ h (x :: A) C r (by simp [hEq])⟩
    by_contra hlt; rw [not_le] at hlt
    cases x with
    | b j => cases y with
      | b i => exact h [] xs (.bb i j ((spdeLetter_b_lt_b_iff i j).mp hlt)) (by simp)
      | n u => exact not_spdeLetter_n_lt_b u j hlt
    | n u => cases y with
      | b i => exact h [] xs (.nb u i) (by simp)
      | n v => exact h [] xs (.nn v u ((spdeLetter_n_lt_n_iff v u).mp hlt)) (by simp)

/-- A word `U` is irreducible for the SPDE rewriting system iff `U.toList.SortedLE`. -/
theorem isIrreducibleWord_spdeRule_iff {d : ℕ} {U : FreeMonoid (SpdeLetter d)} :
    FreeMonoid.IsIrreducibleWord (spdeRuleLhs d) U ↔ U.toList.SortedLE := by
  rw [FreeMonoid.isIrreducibleWord_iff]
  refine ⟨fun h ↦ List.sortedLE_iff_isChain.mpr (isChain_le_of_no_rule fun A C r hEq ↦
      h (FreeMonoid.ofList A) (FreeMonoid.ofList C) r (FreeMonoid.ext (by simpa using hEq))),
    fun h A C r hEq ↦ ?_⟩
  rw [hEq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.sortedLE_append,
    List.sortedLE_append] at h
  have hmid := h.1.2.1
  cases r with
  | bb i j hij =>
    simp only [spdeRuleLhs_bb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.sortedLE_cons, List.mem_singleton, forall_eq,
      spdeLetter_b_le_b_iff] at hmid
    exact absurd hmid.1 (not_le_of_gt hij)
  | nn u v huv =>
    simp only [spdeRuleLhs_nn, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.sortedLE_cons, List.mem_singleton, forall_eq] at hmid
    exact absurd hmid.1 (not_le_of_gt ((spdeLetter_n_lt_n_iff u v).mpr huv))
  | nb u i =>
    simp only [spdeRuleLhs_nb, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.nil_append, List.sortedLE_cons, List.mem_singleton, forall_eq] at hmid
    exact not_spdeLetter_n_le_b u i hmid.1

/-- Equivalence between irreducible words under `spdeRuleLhs d` and canonical pairs `CanonWord d`.
-/
noncomputable def irreducibleEquivCanonWord (d : ℕ) :
    {U : FreeMonoid (SpdeLetter d) // FreeMonoid.IsIrreducibleWord (spdeRuleLhs d) U} ≃
      CanonWord d where
  toFun U := (countB U.1.toList, countN U.1.toList)
  invFun c := ⟨canonToFreeMonoid c,
    isIrreducibleWord_spdeRule_iff.mpr (sortedLE_canonToFreeMonoid c)⟩
  left_inv U := by
    apply Subtype.ext; apply FreeMonoid.ext; dsimp only
    refine eq_of_perm_of_sortedLE (List.perm_iff_count.mpr fun x ↦ ?_)
      (sortedLE_canonToFreeMonoid _) (isIrreducibleWord_spdeRule_iff.mp U.2)
    rw [canonToFreeMonoid, FreeMonoid.toList_mul, List.count_append]
    cases x with
    | b i =>
      have h1 := congr_fun (countB_canonB (countB U.1.toList)) i
      have h2 := congr_fun (countB_canonN (countN U.1.toList)) i
      simp only [countB, Pi.zero_apply] at h1 h2 ⊢; omega
    | n m =>
      rw [← countN_apply, ← countN_apply, ← countN_apply]
      have h1 := DFunLike.congr_fun (countN_canonB (countB U.1.toList)) m
      have h2 := DFunLike.congr_fun (countN_canonN (countN U.1.toList)) m
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
      rw [h1, h2, zero_add]
  right_inv c := by
    ext x
    · have h1 := congr_fun (countB_canonB c.1) x
      have h2 := congr_fun (countB_canonN c.2) x
      simp only [canonToFreeMonoid, FreeMonoid.toList_mul, countB, List.count_append,
        Pi.zero_apply] at h1 h2 ⊢; omega
    · simp only [canonToFreeMonoid, FreeMonoid.toList_mul, countN_apply, List.count_append]
      rw [← countN_apply, ← countN_apply, countN_canonB, countN_canonN]; simp

/-- Canonical normal-ordered `R`-module basis of `SpdeAlg R d` indexed by `CanonWord d`. -/
noncomputable def spdeBasis (R : Type*) [CommRing R] (d : ℕ) :
    Module.Basis (CanonWord d) R (SpdeAlg R d) :=
  (FreeAlgebra.basisRingQuot (isCompl_spdeRule R d)).reindex (irreducibleEquivCanonWord d)

/-- Canonical normal-ordered basis element of `SpdeAlg R d` corresponding to `(u, v)`. -/
noncomputable def canonElem {R : Type*} [CommRing R] {d : ℕ}
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) : SpdeAlg R d :=
  RingQuot.mkAlgHom R _ (FreeMonoid.lift (FreeAlgebra.ι R) (canonToFreeMonoid (u, v)))

@[simp, grind =] theorem spdeBasis_apply {R : Type*} [CommRing R] (d : ℕ)
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    spdeBasis R d (u, v) = canonElem u v := by
  rw [spdeBasis, Module.Basis.reindex_apply, FreeAlgebra.basisRingQuot_apply]; rfl

/-- Product `\prod_{i=0}^d b_i^{u_i}` in `SpdeAlg R d`. -/
noncomputable def prodB {R : Type*} [CommRing R] {d : ℕ} (u : Fin (d + 1) → ℕ) : SpdeAlg R d :=
  Finset.univ.noncommProd (fun i ↦ (genB i : SpdeAlg R d) ^ u i)
    fun i _ j _ _ ↦ Commute.pow_pow (genB_comm i j) (u i) (u j)

/-- Product `\prod_{m \in v.support} n_m^{v(m)}` in `SpdeAlg R d`. -/
noncomputable def prodN {R : Type*} [CommRing R] {d : ℕ}
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) : SpdeAlg R d :=
  v.support.noncommProd (fun m ↦ (genN m : SpdeAlg R d) ^ v m)
    fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (genN_comm m₁ m₂) (v m₁) (v m₂)

private lemma prodB_eq_list_prod {R : Type*} [CommRing R] {d : ℕ} (u : Fin (d + 1) → ℕ) :
    (prodB u : SpdeAlg R d) =
      ((List.finRange (d + 1)).map fun i ↦ (genB i : SpdeAlg R d) ^ u i).prod := by
  rw [prodB]
  calc Finset.univ.noncommProd (fun i ↦ (genB i : SpdeAlg R d) ^ u i) _
      = (List.finRange (d + 1)).toFinset.noncommProd (fun i ↦ (genB i : SpdeAlg R d) ^ u i) _ :=
        Finset.noncommProd_congr (by ext; simp) (fun _ _ ↦ rfl) _
    _ = ((List.finRange (d + 1)).map fun i ↦ (genB i : SpdeAlg R d) ^ u i).prod :=
        Finset.noncommProd_toFinset _ _ _ (List.nodup_finRange _)

private lemma prodB_zero {R : Type*} [CommRing R] {d : ℕ} : (prodB 0 : SpdeAlg R d) = 1 :=
  (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)

private lemma prodN_zero {R : Type*} [CommRing R] {d : ℕ} : (prodN 0 : SpdeAlg R d) = 1 := by
  simp [prodN]

private noncomputable def evalLetter {R : Type*} [CommRing R] {d : ℕ} :
    SpdeLetter d → SpdeAlg R d
  | .b i => genB i
  | .n m => genN m

private lemma lift_ofList_eval {R : Type*} [CommRing R] {d : ℕ} (l : List (SpdeLetter d)) :
    RingQuot.mkAlgHom R (FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d))
        (FreeMonoid.lift (FreeAlgebra.ι R) (FreeMonoid.ofList l)) =
      (l.map (evalLetter (R := R))).prod := by
  change (RingQuot.mkAlgHom R (FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d))).toMonoidHom
    (FreeMonoid.lift (FreeAlgebra.ι R) (FreeMonoid.ofList l)) = _
  rw [FreeMonoid.hom_map_lift, FreeMonoid.lift_ofList]
  exact congrArg List.prod (List.map_congr_left fun x _ ↦ by cases x <;> rfl)

private lemma map_flatMap_replicate_prod {α β M : Type*} [Monoid M]
    (f : α → ℕ) (h : α → β) (g : β → M) :
    ∀ L : List α,
      ((L.flatMap fun x ↦ List.replicate (f x) (h x)).map g).prod =
        (L.map fun x ↦ g (h x) ^ f x).prod
  | [] => rfl
  | x :: xs => by
    have hrep : ∀ k : ℕ, ((List.replicate k (h x)).map g).prod = g (h x) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, pow_succ']
    rw [List.flatMap_cons, List.map_append, List.prod_append, hrep,
      map_flatMap_replicate_prod f h g xs, List.map_cons, List.prod_cons]

private lemma eval_canonN_eq_prodN {R : Type*} [CommRing R] {d : ℕ}
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    RingQuot.mkAlgHom R (FreeAlgebra.RuleRel (spdeRuleLhs d) (spdeRuleRhs R d))
        (FreeMonoid.lift (FreeAlgebra.ι R) (canonN v)) = prodN v := by
  have hprod := map_flatMap_replicate_prod (spdeLetterCount v) id (evalLetter (R := R))
    ((v.support.image SpdeLetter.n).sort (· ≤ ·))
  dsimp only [id_eq] at hprod
  rw [canonN, lift_ofList_eval, hprod]
  let L := (v.support.image SpdeLetter.n).sort (· ≤ ·)
  have hsort : L.toFinset = v.support.image SpdeLetter.n := Finset.sort_toFinset _ _
  have hcommL : Set.Pairwise ↑L.toFinset
      (Function.onFun Commute fun x ↦ (evalLetter x : SpdeAlg R d) ^ spdeLetterCount v x) := by
    rintro _ hx _ hy _
    rw [hsort] at hx hy
    rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
    exact Commute.pow_pow (genN_comm m₁ m₂) _ _
  have h1 : (L.map fun x ↦ (evalLetter x : SpdeAlg R d) ^ spdeLetterCount v x).prod =
      (v.support.image SpdeLetter.n).noncommProd
        (fun x ↦ (evalLetter x : SpdeAlg R d) ^ spdeLetterCount v x) _ :=
    (Finset.noncommProd_toFinset L _ hcommL (Finset.sort_nodup _ _)).symm.trans
      (Finset.noncommProd_congr hsort (fun _ _ ↦ rfl) hcommL)
  rw [h1, prodN]
  have himg : ∀ (s : Finset (Fin (d + 1) → ℕ))
      (hs : Set.Pairwise ↑(s.image SpdeLetter.n)
        (Function.onFun Commute fun x ↦ (evalLetter x : SpdeAlg R d) ^ spdeLetterCount v x))
      (hs' : Set.Pairwise ↑s (Function.onFun Commute fun m ↦ (genN m : SpdeAlg R d) ^ v m)),
      (s.image SpdeLetter.n).noncommProd
          (fun x ↦ (evalLetter x : SpdeAlg R d) ^ spdeLetterCount v x) hs =
        s.noncommProd (fun m ↦ (genN m : SpdeAlg R d) ^ v m) hs' := by
    intro s; induction s using Finset.cons_induction_on with
    | empty => intro _ _; simp
    | cons a s ha ih =>
      intro hs hs'
      have hna : SpdeLetter.n a ∉ s.image SpdeLetter.n := by simpa using ha
      have hcons : (Finset.cons a s ha).image SpdeLetter.n =
          Finset.cons (.n a) (s.image SpdeLetter.n) hna := by ext; simp
      have hcomm1 : Set.Pairwise ↑(Finset.cons (SpdeLetter.n a) (s.image SpdeLetter.n) hna)
          (Function.onFun Commute
            fun x ↦ (evalLetter x : SpdeAlg R d) ^ spdeLetterCount v x) :=
        fun x hx y hy hxy ↦ hs (hcons ▸ hx) (hcons ▸ hy) hxy
      calc ((Finset.cons a s ha).image SpdeLetter.n).noncommProd _ hs
          = (Finset.cons (.n a) (s.image SpdeLetter.n) hna).noncommProd _ hcomm1 :=
            (Finset.noncommProd_congr hcons.symm (fun _ _ ↦ rfl) hcomm1).symm
        _ = (genN a : SpdeAlg R d) ^ v a * (s.image SpdeLetter.n).noncommProd _ _ := by
            rw [Finset.noncommProd_cons]; rfl
        _ = (genN a : SpdeAlg R d) ^ v a * s.noncommProd _ _ := congrArg _ (ih _ _)
        _ = (Finset.cons a s ha).noncommProd _ hs' := by rw [Finset.noncommProd_cons]
  exact himg v.support _ _

/-- Explicit factorization of `canonElem u v` as `prodB u * prodN v`. -/
theorem canonElem_eq_noncommProd {R : Type*} [CommRing R] {d : ℕ}
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    (canonElem u v : SpdeAlg R d) = prodB u * prodN v := by
  rw [canonElem, canonToFreeMonoid, map_mul, map_mul, eval_canonN_eq_prodN]
  congr 1
  rw [canonB, lift_ofList_eval, map_flatMap_replicate_prod _ SpdeLetter.b, prodB_eq_list_prod]
  rfl

@[simp, grind =] theorem canonElem_zero_zero {R : Type*} [CommRing R] {d : ℕ} :
    (canonElem 0 0 : SpdeAlg R d) = 1 := by
  rw [canonElem_eq_noncommProd, prodB_zero, prodN_zero, one_mul]

@[simp, grind =] theorem canonElem_single_b {R : Type*} [CommRing R] {d : ℕ}
    (i : Fin (d + 1)) : (canonElem (Pi.single i 1) 0 : SpdeAlg R d) = genB i := by
  rw [canonElem_eq_noncommProd, prodN_zero, mul_one, prodB]
  have hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ (genB j : SpdeAlg R d) ^ Pi.single i 1 j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (genB_comm a b) _ _
  have hcomm_erase : Set.Pairwise ↑(Finset.univ.erase i)
      (Function.onFun Commute fun j ↦ (genB j : SpdeAlg R d) ^ Pi.single i 1 j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (genB_comm a b) _ _
  have herase : (Finset.univ.erase i).noncommProd
      (fun j ↦ (genB j : SpdeAlg R d) ^ Pi.single i 1 j) hcomm_erase = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1]).trans (one_pow _)
  change Finset.univ.noncommProd (fun j ↦ (genB j : SpdeAlg R d) ^ Pi.single i 1 j) hcomm = _
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) _ hcomm,
    herase, mul_one, Pi.single_eq_same, pow_one]

@[simp, grind =] theorem canonElem_single_n {R : Type*} [CommRing R] {d : ℕ}
    (m : Fin (d + 1) → ℕ) : (canonElem 0 (Finsupp.single m 1) : SpdeAlg R d) = genN m := by
  have hs : (Finsupp.single m 1).support = {m} := Finsupp.support_single m one_ne_zero
  rw [canonElem_eq_noncommProd, prodB_zero, one_mul, prodN]
  have h1 : (Finsupp.single m 1).support.noncommProd
      (fun m₁ ↦ (genN m₁ : SpdeAlg R d) ^ (Finsupp.single m 1) m₁)
      (fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (genN_comm m₁ m₂) _ _) =
      ({m} : Finset (Fin (d + 1) → ℕ)).noncommProd
        (fun m₁ ↦ (genN m₁ : SpdeAlg R d) ^ (Finsupp.single m 1) m₁)
        (fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (genN_comm m₁ m₂) _ _) :=
    Finset.noncommProd_congr hs (fun _ _ ↦ rfl) _
  rw [h1, Finset.noncommProd_singleton, Finsupp.single_eq_same, pow_one]

private lemma prodB_add {R : Type*} [CommRing R] {d : ℕ} (u₁ u₂ : Fin (d + 1) → ℕ) :
    (prodB (u₁ + u₂) : SpdeAlg R d) = prodB u₁ * prodB u₂ := by
  rw [prodB, prodB, prodB]
  refine (Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _).trans
    (Finset.noncommProd_mul_distrib (fun i ↦ (genB i : SpdeAlg R d) ^ u₁ i)
      (fun i ↦ (genB i : SpdeAlg R d) ^ u₂ i) _ _
      (fun i _ j _ _ ↦ Commute.pow_pow (genB_comm i j) _ _))
  simp [Pi.add_apply, pow_add]

private lemma prodN_add_single {R : Type*} [CommRing R] {d : ℕ}
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) (m : Fin (d + 1) → ℕ) :
    (prodN (v + Finsupp.single m 1) : SpdeAlg R d) = prodN v * genN m := by
  let s := insert m v.support
  have hsupp : (v + Finsupp.single m 1).support = s := by
    ext k; simp only [s, Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply]
    by_cases h : k = m
    · simp [h]
    · simp [h, Ne.symm h]
  have hcomm : ∀ (f : (Fin (d + 1) → ℕ) → ℕ),
      Set.Pairwise ↑s (Function.onFun Commute fun k ↦ (genN k : SpdeAlg R d) ^ f k) :=
    fun f a _ b _ _ ↦ Commute.pow_pow (genN_comm a b) _ _
  have hv : (prodN v : SpdeAlg R d) = s.noncommProd (fun k ↦ genN k ^ v k) (hcomm v) := by
    by_cases hm : m ∈ v.support
    · exact Finset.noncommProd_congr (Finset.insert_eq_of_mem hm).symm (fun _ _ ↦ rfl) _
    · rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hm, Finsupp.notMem_support_iff.mp hm,
        pow_zero, one_mul]; rfl
  have hcomm_erase : Set.Pairwise ↑(s.erase m)
      (Function.onFun Commute fun k ↦ (genN k : SpdeAlg R d) ^ if k = m then 1 else 0) :=
    fun a _ b _ _ ↦ Commute.pow_pow (genN_comm a b) _ _
  have hm_prod : (genN m : SpdeAlg R d) =
      s.noncommProd (fun k ↦ genN k ^ if k = m then 1 else 0) (hcomm _) := by
    rw [← Finset.mul_noncommProd_erase s (Finset.mem_insert_self m v.support) _ (hcomm _)]
    have he : (s.erase m).noncommProd
        (fun k ↦ (genN k : SpdeAlg R d) ^ if k = m then 1 else 0) hcomm_erase = 1 :=
      (Finset.noncommProd_eq_pow_card _ _ _ 1 fun k hk ↦ by
        simp [(Finset.mem_erase.mp hk).1]).trans (one_pow _)
    rw [he, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pow_one]
  have hsum : (prodN (v + Finsupp.single m 1) : SpdeAlg R d) =
      s.noncommProd (fun k ↦ genN k ^ (v k + if k = m then 1 else 0)) (hcomm _) :=
    Finset.noncommProd_congr hsupp (fun k _ ↦ by by_cases h : k = m <;> simp [h]) _
  rw [hsum, hv, hm_prod]
  refine (Finset.noncommProd_congr rfl (fun k _ ↦ ?_) _).trans
    (Finset.noncommProd_mul_distrib (fun k ↦ (genN k : SpdeAlg R d) ^ v k)
      (fun k ↦ (genN k : SpdeAlg R d) ^ if k = m then 1 else 0) _ _
      (fun k₁ _ k₂ _ _ ↦ Commute.pow_pow (genN_comm k₁ k₂) _ _))
  simp [Pi.mul_apply, pow_add]

@[simp, grind =] theorem genB_mul_canonElem {R : Type*} [CommRing R] {d : ℕ} (i : Fin (d + 1))
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    (genB i : SpdeAlg R d) * canonElem u v = canonElem (u + Pi.single i 1) v := by
  rw [canonElem_eq_noncommProd, canonElem_eq_noncommProd, ← mul_assoc, ← canonElem_single_b,
    canonElem_eq_noncommProd, prodN_zero, mul_one, ← prodB_add, add_comm u (Pi.single i 1)]

@[simp, grind =] theorem canonElem_mul_genN {R : Type*} [CommRing R] {d : ℕ}
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) (m : Fin (d + 1) → ℕ) :
    (canonElem u v : SpdeAlg R d) * genN m = canonElem u (v + Finsupp.single m 1) := by
  rw [canonElem_eq_noncommProd, canonElem_eq_noncommProd, mul_assoc, prodN_add_single]

end WordAlgebraAndBasis

/-! ### 4. Homogeneity of `|w|` and Canonical Variables `z_{(\mathfrak{l}, w)}` -/

section HomogeneityAndSpdeVar

/-- Number `|w|` of `n`-letters in `(u, v) : CanonWord d`, ignoring `b`-letters
(`\eqref{populated_SPDE}`). -/
def canonLength {d : ℕ} (c : CanonWord d) : ℕ := c.2.degree

@[simp, grind =] lemma canonLength_zero {d : ℕ} :
    canonLength (0 : CanonWord d) = 0 := by simp [canonLength]

@[simp, grind =] lemma canonLength_add_b {d : ℕ} (u₁ u₂ : Fin (d + 1) → ℕ)
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    canonLength (d := d) (u₁ + u₂, v) = canonLength (u₁, v) := rfl

@[simp, grind =] lemma canonLength_add_single_n {d : ℕ} (u : Fin (d + 1) → ℕ)
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) (m : Fin (d + 1) → ℕ) :
    canonLength (d := d) (u, v + Finsupp.single m 1) = canonLength (u, v) + 1 := by
  simp [canonLength, map_add, Finsupp.degree_single]

/-- `n`-letter length of an arbitrary `FreeMonoid (SpdeLetter d)` word. -/
noncomputable def wordLengthN {d : ℕ} (U : FreeMonoid (SpdeLetter d)) : ℕ :=
  (countN U.toList).degree

@[simp, grind =] theorem wordLengthN_canonToFreeMonoid {d : ℕ} (c : CanonWord d) :
    wordLengthN (canonToFreeMonoid c) = canonLength c := by
  simp only [wordLengthN, canonToFreeMonoid, FreeMonoid.toList_mul]
  have h1 : countN ((canonB c.1).toList ++ (canonN c.2).toList) = c.2 := by
    ext m
    rw [countN_apply, List.count_append, ← countN_apply, ← countN_apply,
      countN_canonB, countN_canonN, Finsupp.coe_zero, Pi.zero_apply, zero_add]
  rw [h1]; rfl

/-- The `k`-homogeneous `R`-submodule of `SpdeAlg R d` spanned by canonical basis elements of
`n`-letter length `k`. -/
noncomputable def homogSubmodule (R : Type*) [CommRing R] (d k : ℕ) :
    Submodule R (SpdeAlg R d) :=
  Submodule.span R
    {x : SpdeAlg R d | ∃ c : CanonWord d, canonLength c = k ∧ x = canonElem c.1 c.2}

lemma canonElem_mem_homogSubmodule {R : Type*} [CommRing R] {d : ℕ}
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    (canonElem u v : SpdeAlg R d) ∈ homogSubmodule R d (canonLength (d := d) (u, v)) :=
  Submodule.subset_span ⟨(u, v), rfl, rfl⟩

/-- Left multiplication by `genB i` preserves `homogSubmodule R d k`. -/
theorem genB_mul_mem_homogSubmodule {R : Type*} [CommRing R] {d k : ℕ} (i : Fin (d + 1))
    {x : SpdeAlg R d} (hx : x ∈ homogSubmodule R d k) :
    (genB i : SpdeAlg R d) * x ∈ homogSubmodule R d k := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [mul_add]; exact add_mem ha hb) (fun r a _ ha ↦ by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨⟨u, v⟩, rfl, rfl⟩
  rw [genB_mul_canonElem]; exact canonElem_mem_homogSubmodule (u + Pi.single i 1) v

private lemma genN_mul_pow_genB_mem {R : Type*} [CommRing R] {d k : ℕ}
    (i : Fin (d + 1)) (r : ℕ) {x : SpdeAlg R d}
    (hx : ∀ m : Fin (d + 1) → ℕ, (genN m : SpdeAlg R d) * x ∈ homogSubmodule R d (k + 1)) :
    ∀ m : Fin (d + 1) → ℕ,
      (genN m : SpdeAlg R d) * (genB i ^ r * x) ∈ homogSubmodule R d (k + 1) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    intro m
    rw [pow_succ', mul_assoc (genB i), ← mul_assoc (genN m), genN_mul_genB, add_mul]
    refine add_mem (by rw [mul_assoc]; exact genB_mul_mem_homogSubmodule i (ih m)) ?_
    by_cases hmi : 0 < m i
    · simp only [hmi, ↓reduceIte]; exact ih (m - Pi.single i 1)
    · simp [hmi]

/-- Left multiplication by `genN m` maps `homogSubmodule R d k` into `homogSubmodule R d (k + 1)`.
-/
theorem genN_mul_mem_homogSubmodule {R : Type*} [CommRing R] {d k : ℕ} (m : Fin (d + 1) → ℕ)
    {x : SpdeAlg R d} (hx : x ∈ homogSubmodule R d k) :
    (genN m : SpdeAlg R d) * x ∈ homogSubmodule R d (k + 1) := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [mul_add]; exact add_mem ha hb) (fun r a _ ha ↦ by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨⟨u, v⟩, rfl, rfl⟩
  rw [canonElem_eq_noncommProd, prodB_eq_list_prod]
  have h0 : ∀ m' : Fin (d + 1) → ℕ,
      (genN m' : SpdeAlg R d) * prodN v ∈
        homogSubmodule R d (canonLength (d := d) (u, v) + 1) := by
    intro m'
    have hcomm : (genN m' : SpdeAlg R d) * prodN v = prodN v * genN m' :=
      (Finset.noncommProd_commute _ _ _ _ fun m'' _ ↦
        Commute.pow_right (genN_comm m' m'') (v m'')).eq
    have hce : (prodN (v + Finsupp.single m' 1) : SpdeAlg R d) =
        canonElem 0 (v + Finsupp.single m' 1) := by
      rw [canonElem_eq_noncommProd, prodB_zero, one_mul]
    have hm : canonLength (d := d) (0, v + Finsupp.single m' 1) =
        canonLength (d := d) (u, v) + 1 := canonLength_add_single_n u v m'
    rw [hcomm, ← prodN_add_single, hce]
    exact hm ▸ canonElem_mem_homogSubmodule (R := R) 0 (v + Finsupp.single m' 1)
  have hind : ∀ l : List (Fin (d + 1)), ∀ m' : Fin (d + 1) → ℕ,
      (genN m' : SpdeAlg R d) * ((l.map fun i ↦ (genB i : SpdeAlg R d) ^ u i).prod * prodN v) ∈
        homogSubmodule R d (canonLength (d := d) (u, v) + 1) := by
    intro l; induction l with
    | nil => simpa using h0
    | cons i is ih =>
      intro m'; simp only [List.map_cons, List.prod_cons, mul_assoc]
      exact genN_mul_pow_genB_mem i (u i) ih m'
  simpa only [mul_assoc] using hind (List.finRange (d + 1)) m

private lemma pow_genB_mul_mem {R : Type*} [CommRing R] {d k : ℕ}
    (i : Fin (d + 1)) (r : ℕ) {x : SpdeAlg R d} (hx : x ∈ homogSubmodule R d k) :
    (genB i : SpdeAlg R d) ^ r * x ∈ homogSubmodule R d k := by
  induction r with
  | zero => simpa using hx
  | succ r ih => rw [pow_succ', mul_assoc]; exact genB_mul_mem_homogSubmodule i ih

private lemma pow_genN_mul_mem {R : Type*} [CommRing R] {d k : ℕ}
    (m : Fin (d + 1) → ℕ) (r : ℕ) {x : SpdeAlg R d} (hx : x ∈ homogSubmodule R d k) :
    (genN m : SpdeAlg R d) ^ r * x ∈ homogSubmodule R d (r + k) := by
  induction r with
  | zero => simpa using hx
  | succ r ih => rw [pow_succ', mul_assoc, Nat.succ_add]; exact genN_mul_mem_homogSubmodule m ih

/-- Multiplication maps `homogSubmodule R d k₁ × homogSubmodule R d k₂` into
`homogSubmodule R d (k₁ + k₂)`. -/
theorem mul_mem_homogSubmodule {R : Type*} [CommRing R] {d k₁ k₂ : ℕ}
    {x y : SpdeAlg R d} (hx : x ∈ homogSubmodule R d k₁) (hy : y ∈ homogSubmodule R d k₂) :
    x * y ∈ homogSubmodule R d (k₁ + k₂) := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [add_mul]; exact add_mem ha hb) (fun r a _ ha ↦ by
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨⟨u, v⟩, rfl, rfl⟩
  rw [canonElem_eq_noncommProd, mul_assoc]
  have hprodN : (prodN v : SpdeAlg R d) * y ∈
      homogSubmodule R d (canonLength (d := d) (u, v) + k₂) := by
    rw [prodN]
    have hsum : ∀ s : Finset (Fin (d + 1) → ℕ),
        ∀ (hs : Set.Pairwise ↑s (Function.onFun Commute fun m ↦ (genN m : SpdeAlg R d) ^ v m)),
          s.noncommProd (fun m ↦ (genN m : SpdeAlg R d) ^ v m) hs * y ∈
            homogSubmodule R d ((∑ m ∈ s, v m) + k₂) := by
      intro s; induction s using Finset.cons_induction_on with
      | empty => intro _; simpa using hy
      | cons m s hm ih =>
        intro hs; rw [Finset.noncommProd_cons, Finset.sum_cons, mul_assoc, add_assoc]
        exact pow_genN_mul_mem m (v m) (ih _)
    simpa [canonLength, Finsupp.degree_apply] using hsum v.support _
  rw [prodB_eq_list_prod]
  induction (List.finRange (d + 1)) with
  | nil => simpa using hprodN
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]; exact pow_genB_mul_mem i (u i) ih

theorem canonLength_eq_of_mem_homogSubmodule {R : Type*} [CommRing R] {d k : ℕ}
    {x : SpdeAlg R d} (hx : x ∈ homogSubmodule R d k) {c : CanonWord d}
    (hc : c ∈ ((spdeBasis R d).repr x).support) : canonLength c = k := by
  refine Submodule.span_induction (p := fun y _ ↦
      ∀ c ∈ ((spdeBasis R d).repr y).support, canonLength c = k)
    (fun y hy c hc ↦ ?_) (fun c hc ↦ by simp at hc)
    (fun a b _ _ ha hb c hc ↦ ?_) (fun r a _ ha c hc ↦ ?_) hx c hc
  · rcases hy with ⟨⟨u₀, v₀⟩, hc₀, rfl⟩
    rw [← spdeBasis_apply, Module.Basis.repr_self] at hc
    obtain rfl : c = (u₀, v₀) := Finset.mem_singleton.mp (Finsupp.support_single_subset hc)
    exact hc₀
  · rw [map_add] at hc
    exact (Finset.mem_union.mp (Finsupp.support_add hc)).elim (ha c) (hb c)
  · rw [map_smul] at hc; exact ha c (Finsupp.support_smul hc)

theorem canonLength_of_mem_support_genB_mul {R : Type*} [CommRing R] {d : ℕ} (i : Fin (d + 1))
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) {c : CanonWord d}
    (hc : c ∈ ((spdeBasis R d).repr ((genB i : SpdeAlg R d) * canonElem u v)).support) :
    canonLength c = canonLength (d := d) (u, v) :=
  canonLength_eq_of_mem_homogSubmodule
    (genB_mul_mem_homogSubmodule i (canonElem_mem_homogSubmodule u v)) hc

theorem canonLength_of_mem_support_genN_mul {R : Type*} [CommRing R] {d : ℕ}
    (m : Fin (d + 1) → ℕ) (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) {c : CanonWord d}
    (hc : c ∈ ((spdeBasis R d).repr ((genN m : SpdeAlg R d) * canonElem u v)).support) :
    canonLength c = canonLength (d := d) (u, v) + 1 :=
  canonLength_eq_of_mem_homogSubmodule
    (genN_mul_mem_homogSubmodule m (canonElem_mem_homogSubmodule u v)) hc

/-- Canonical formal variables `z_{(\mathfrak{l}, w)}` for `l : L` and `w : SpdeAlg R d`,
defined `R`-linearly in `w` by sending `canonElem u v` to `MvPolynomial.X (l, (u, v))`. -/
noncomputable def spdeVar {L R : Type*} [CommRing R] {d : ℕ} (l : L) :
    SpdeAlg R d →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  (spdeBasis R d).constr R fun c ↦ (MvPolynomial.X (l, c) : MvPolynomial (L × CanonWord d) R)

@[simp, grind =] theorem spdeVar_basis {L R : Type*} [CommRing R] {d : ℕ} (l : L)
    (c : CanonWord d) : spdeVar l (spdeBasis R d c) = MvPolynomial.X (l, c) := by
  rw [spdeVar, Module.Basis.constr_basis]

@[simp, grind =] theorem spdeVar_canonElem {L R : Type*} [CommRing R] {d : ℕ} (l : L)
    (u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    spdeVar l (canonElem u v : SpdeAlg R d) = MvPolynomial.X (l, (u, v)) := by
  rw [← spdeBasis_apply, spdeVar_basis]

@[simp, grind =] theorem spdeVar_one {L R : Type*} [CommRing R] {d : ℕ} (l : L) :
    spdeVar l (1 : SpdeAlg R d) = MvPolynomial.X (l, (0 : CanonWord d)) := by
  rw [← canonElem_zero_zero, spdeVar_canonElem]; rfl

@[simp, grind =] theorem spdeVar_genB {L R : Type*} [CommRing R] {d : ℕ} (l : L)
    (i : Fin (d + 1)) : spdeVar l (genB i : SpdeAlg R d) =
      MvPolynomial.X (l, (Pi.single i 1, 0)) := by
  rw [← canonElem_single_b, spdeVar_canonElem]

@[simp, grind =] theorem spdeVar_genN {L R : Type*} [CommRing R] {d : ℕ} (l : L)
    (u : Fin (d + 1) → ℕ) : spdeVar l (genN u : SpdeAlg R d) =
      MvPolynomial.X (l, (0, Finsupp.single u 1)) := by
  rw [← canonElem_single_n, spdeVar_canonElem]

/-- Linearity of `z_{(\mathfrak{l}, w)}` in the word argument `w`. -/
theorem spdeVar_linear {L R : Type*} [CommRing R] {d : ℕ} (l : L) (c₁ c₂ : R)
    (w₁ w₂ : SpdeAlg R d) :
    spdeVar l (c₁ • w₁ + c₂ • w₂) = c₁ • spdeVar l w₁ + c₂ • spdeVar l w₂ := by
  rw [map_add, map_smul, map_smul]

theorem spdeVar_genB_mul_genB {L R : Type*} [CommRing R] {d : ℕ} (l : L) (i j : Fin (d + 1))
    (w : SpdeAlg R d) :
    spdeVar l ((genB i : SpdeAlg R d) * genB j * w) = spdeVar l (genB j * genB i * w) := by
  rw [genB_comm]

theorem spdeVar_genN_mul_genN {L R : Type*} [CommRing R] {d : ℕ} (l : L)
    (u v : Fin (d + 1) → ℕ) (w : SpdeAlg R d) :
    spdeVar l ((genN u : SpdeAlg R d) * genN v * w) = spdeVar l (genN v * genN u * w) := by
  rw [genN_comm]

theorem spdeVar_genN_mul_genB {L R : Type*} [CommRing R] {d : ℕ} (l : L)
    (u : Fin (d + 1) → ℕ) (i : Fin (d + 1)) (w : SpdeAlg R d) :
    spdeVar l ((genN u : SpdeAlg R d) * genB i * w) =
      spdeVar l (genB i * genN u * w) +
        if 0 < u i then spdeVar l (genN (u - Pi.single i 1) * w) else 0 := by
  rw [genN_mul_genB]; by_cases hui : 0 < u i <;> simp [hui, add_mul, map_add]

theorem coeff_spdeVar_single {L R : Type*} [CommRing R] {d : ℕ} (l : L) (w : SpdeAlg R d)
    (c : CanonWord d) :
    (spdeVar l w).coeff (Finsupp.single (l, c) 1) = (spdeBasis R d).repr w c := by
  classical
  conv_lhs => rw [← (spdeBasis R d).linearCombination_repr w, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, map_sum]
  simp only [map_smul, spdeVar_basis, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul]
  have hterm : ∀ c' : CanonWord d,
      (MvPolynomial.X (l, c') : MvPolynomial (L × CanonWord d) R).coeff
          (Finsupp.single (l, c) 1) = if c' = c then 1 else 0 := fun c' ↦ by
    rw [MvPolynomial.coeff_X]
    by_cases hc' : c' = c
    · subst hc'; simp
    · have hne : Finsupp.single (l, c') (1 : ℕ) ≠ Finsupp.single (l, c) 1 := fun h ↦ hc'
        (Prod.ext_iff.mp ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h)).2
      simp [hc', hne]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

theorem spdeVar_injective {L R : Type*} [CommRing R] {d : ℕ} (l : L) :
    Function.Injective (spdeVar (L := L) (R := R) (d := d) l) := fun w₁ w₂ hw ↦ by
  apply (spdeBasis R d).repr.injective; ext c
  rw [← coeff_spdeVar_single l w₁ c, ← coeff_spdeVar_single l w₂ c, hw]

end HomogeneityAndSpdeVar

/-! ### 5. Non-Vacuity and Commutator Witnesses -/

section Witnesses

/-- Over any nontrivial commutative ring `R`, `SpdeAlg R d` is nontrivial. -/
theorem nontrivial_spdeAlg (R : Type*) [CommRing R] [Nontrivial R] (d : ℕ) :
    Nontrivial (SpdeAlg R d) :=
  ⟨1, 0, by rw [← canonElem_zero_zero, ← spdeBasis_apply]; exact (spdeBasis R d).ne_zero (0, 0)⟩

/-- Distinct canonical words give distinct elements of `SpdeAlg R d` over `[Nontrivial R]`. -/
theorem canonElem_ne_of_ne {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    {c₁ c₂ : CanonWord d} (h : c₁ ≠ c₂) :
    (canonElem c₁.1 c₁.2 : SpdeAlg R d) ≠ canonElem c₂.1 c₂.2 := by
  intro heq; apply h
  have hrep := congr_arg (spdeBasis R d).repr heq
  simp only [← spdeBasis_apply, Module.Basis.repr_self] at hrep
  exact (Finsupp.single_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp hrep

/-- Over `[Nontrivial R]`, `n_u` and `b_i` fail to commute whenever `0 < u i`. -/
theorem genN_mul_genB_ne_genB_mul_genN {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    {u : Fin (d + 1) → ℕ} {i : Fin (d + 1)} (hi : 0 < u i) :
    (genN u : SpdeAlg R d) * genB i ≠ genB i * genN u := by
  intro hcomm
  have hdiff : (genN (u - Pi.single i 1) : SpdeAlg R d) = 0 := by
    have hrel := genN_mul_genB (R := R) u i
    simp only [hi, ↓reduceIte] at hrel; rwa [hcomm, left_eq_add] at hrel
  rw [← canonElem_single_n, ← spdeBasis_apply] at hdiff
  exact (spdeBasis R d).ne_zero (0, Finsupp.single (u - Pi.single i 1) 1) hdiff

/-- When `u i = 0`, `n_u` and `b_i` commute in `SpdeAlg R d`. -/
theorem genN_mul_genB_of_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {u : Fin (d + 1) → ℕ} {i : Fin (d + 1)} (hi : u i = 0) :
    (genN u : SpdeAlg R d) * genB i = genB i * genN u := by
  simp [genN_mul_genB, hi]

end Witnesses

end Papers.arxiv_2405_11314.Spde
