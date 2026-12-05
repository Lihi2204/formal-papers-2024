module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lundgaard and Andreas Bøgh Poulsen,
   "Gröbner bases and final polynomials", arXiv:2405.16217 (v1),
   https://arxiv.org/abs/2405.16217v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Groebner.BlockElimination
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2405_16217.FinalPolynomials
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import PaperLib.RingTheory.Groebner.MinimalBasis

/-!
# Counterexamples to Bernd's Conjecture on Final Polynomials in Gröbner Bases

This module formalizes Section 2 of Peter Lundgaard and Andreas Bøgh Poulsen,
*Gröbner bases and final polynomials* (`arXiv:2405.16217v1`), refuting Sturmfels's claim
("Bernd's conjecture") that for $F = \{f_1, \dots, f_k\} \subset K[x_1, \dots, x_n]$ with empty
common zero locus over an algebraically closed field $K$, every Gröbner basis of
$I = \langle y_1 - f_1, \dots, y_k - f_k \rangle$ for $x_1 > \dots > x_n > y_1 > \dots > y_k$
contains a final polynomial for $F$. Under Mathlib's antitone `MonomialOrder.lex` convention on
`Fin n`, `MonomialOrder.lex.sumLex MonomialOrder.lex` on `Fin n ⊕ Fin k` implements this order
and agrees with `MonomialOrder.lex` on `Fin n ⊕ₗ Fin k`.

## Main declarations

- **Lexicographic ordering**: `Papers.arxiv_2405_16217.single_lex_lt_single`,
  `Papers.arxiv_2405_16217.single_inl_lex_sumLex_lt`,
  `Papers.arxiv_2405_16217.single_inr_lex_sumLex_lt_inl`,
  `Papers.arxiv_2405_16217.single_inr_lex_sumLex_lt`,
  `Papers.arxiv_2405_16217.lex_sumLex_lt_iff_mapDomain_toLex`,
  `Papers.arxiv_2405_16217.lex_sumLex_le_iff_mapDomain_toLex`.
- **Bernd's conjecture**: `Papers.arxiv_2405_16217.BerndsConjectureFor`,
  `Papers.arxiv_2405_16217.BerndsConjecture`.
- **Lundgaard–Poulsen counterexample (`n = 3, k = 3`)**:
  `Papers.arxiv_2405_16217.lundgaardPoulsenSystem`,
  `Papers.arxiv_2405_16217.bezout_lundgaardPoulsenSystem`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenGraphBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_singleton_one_lundgaardPoulsenSystem`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenGraphBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenGraphBasis_complex`,
  `Papers.arxiv_2405_16217.image_finalZeroEval_lundgaardPoulsenGraphBasis`,
  `Papers.arxiv_2405_16217.not_isFinalPolynomial_of_mem_lundgaardPoulsenGraphBasis`,
  `Papers.arxiv_2405_16217.not_berndsConjecture`,
  `Papers.arxiv_2405_16217.not_berndsConjecture_complex`,
  `Papers.arxiv_2405_16217.exists_isReducedGroebnerBasis_not_isFinalPolynomial_complex`.
- **Non-reduced counterexample (`n = 2, k = 2`)**:
  `Papers.arxiv_2405_16217.simpleCounterexampleSystem`,
  `Papers.arxiv_2405_16217.simpleCounterexampleGraphBasis`,
  `Papers.arxiv_2405_16217.isGroebnerBasis_simpleCounterexampleGraphBasis`,
  `Papers.arxiv_2405_16217.not_isReducedGroebnerBasis_simpleCounterexampleGraphBasis`,
  `Papers.arxiv_2405_16217.not_berndsConjectureFor_two_two`.

## Source correspondence

Coverage of `kort.tex` (`arXiv:2405.16217v1`), Section 2
(`lines 156–176`):
- Variable order $x_1 > \dots > x_n > y_1 > \dots > y_k$ (`line 161`):
  `Papers.arxiv_2405_16217.single_inl_lex_sumLex_lt`,
  `Papers.arxiv_2405_16217.single_inr_lex_sumLex_lt_inl`,
  `Papers.arxiv_2405_16217.single_inr_lex_sumLex_lt`,
  `Papers.arxiv_2405_16217.lex_sumLex_lt_iff_mapDomain_toLex`.
- Claimed Theorem 2.1 (`lines 160–162`) and refutation:
  `Papers.arxiv_2405_16217.BerndsConjectureFor`, `Papers.arxiv_2405_16217.BerndsConjecture`,
  `Papers.arxiv_2405_16217.not_forall_isAlgClosed_berndsConjecture`,
  `Papers.arxiv_2405_16217.not_berndsConjecture`.
- Example 2.2 (`lines 166–173`):
  `Papers.arxiv_2405_16217.lundgaardPoulsenSystem`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenGraphBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenGraphBasis_complex`,
  `Papers.arxiv_2405_16217.exists_isReducedGroebnerBasis_not_isFinalPolynomial_complex`.
- Closing remark of Example 2.2 (`lines 173–174`):
  `Papers.arxiv_2405_16217.simpleCounterexampleSystem`,
  `Papers.arxiv_2405_16217.simpleCounterexampleGraphBasis`,
  `Papers.arxiv_2405_16217.not_isReducedGroebnerBasis_simpleCounterexampleGraphBasis`,
  `Papers.arxiv_2405_16217.not_berndsConjectureFor_two_two`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16217

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Block Lexicographic Variable Ordering -/

section LexOrder

variable {σ₁ σ₂ : Type*} [LinearOrder σ₁] [WellFoundedGT σ₁] [LinearOrder σ₂] [WellFoundedGT σ₂]

/-- Under `MonomialOrder.lex`, `i < j` implies `single j 1 ≺[lex] single i 1`. -/
theorem single_lex_lt_single {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] {i j : σ}
    (hij : i < j) : Finsupp.single j 1 ≺[MonomialOrder.lex] Finsupp.single i 1 := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨i, fun l hl ↦ ?_, ?_⟩ <;> simp only [ofLex_toLex]
  · rw [Finsupp.single_eq_of_ne (hl.trans hij).ne, Finsupp.single_eq_of_ne hl.ne]
  · rw [Finsupp.single_eq_of_ne hij.ne, Finsupp.single_eq_same]; exact Nat.zero_lt_one

/-- In `MonomialOrder.lex.sumLex MonomialOrder.lex`, `i < j` implies
`single (Sum.inl j) 1 ≺ single (Sum.inl i) 1`. -/
theorem single_inl_lex_sumLex_lt {i j : σ₁} (hij : i < j) :
    Finsupp.single (Sum.inl j : σ₁ ⊕ σ₂) 1 ≺[MonomialOrder.lex.sumLex MonomialOrder.lex]
      Finsupp.single (Sum.inl i) 1 := by
  rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_single,
    MonomialOrder.mapDomain_inl_sumLex_lt_iff]; exact single_lex_lt_single hij
/-- In `MonomialOrder.lex.sumLex MonomialOrder.lex`, every `Sum.inl` variable strictly dominates
every `Sum.inr` variable. -/
theorem single_inr_lex_sumLex_lt_inl (i : σ₁) (j : σ₂) :
    Finsupp.single (Sum.inr j : σ₁ ⊕ σ₂) 1 ≺[MonomialOrder.lex.sumLex MonomialOrder.lex]
      Finsupp.single (Sum.inl i) 1 := by
  rw [← Finsupp.mapDomain_single]
  refine MonomialOrder.mapDomain_inr_sumLex_lt_of_inl_ne_zero (Finsupp.single j 1) fun h0 ↦ ?_
  have hi : ((Finsupp.single (Sum.inl i : σ₁ ⊕ σ₂) 1).comapDomain Sum.inl
      Sum.inl_injective.injOn) i = 0 := by simp [h0]
  simp at hi
/-- In `MonomialOrder.lex.sumLex MonomialOrder.lex`, `i < j` implies
`single (Sum.inr j) 1 ≺ single (Sum.inr i) 1`. -/
theorem single_inr_lex_sumLex_lt {i j : σ₂} (hij : i < j) :
    Finsupp.single (Sum.inr j : σ₁ ⊕ σ₂) 1 ≺[MonomialOrder.lex.sumLex MonomialOrder.lex]
      Finsupp.single (Sum.inr i) 1 := by
  rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_single,
    MonomialOrder.mapDomain_inr_sumLex_lt_iff]; exact single_lex_lt_single hij

/-- Strict comparison in `MonomialOrder.lex.sumLex MonomialOrder.lex` on `σ₁ ⊕ σ₂` coincides with
strict comparison in `MonomialOrder.lex` on `σ₁ ⊕ₗ σ₂`. -/
theorem lex_sumLex_lt_iff_mapDomain_toLex [WellFoundedGT (σ₁ ⊕ₗ σ₂)] {a b : σ₁ ⊕ σ₂ →₀ ℕ} :
    a ≺[MonomialOrder.lex.sumLex MonomialOrder.lex] b ↔
      a.mapDomain toLex ≺[MonomialOrder.lex] b.mapDomain toLex := by
  rw [MonomialOrder.sumLex_lt_iff, MonomialOrder.lex_lt_iff, MonomialOrder.lex_lt_iff,
    MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  have hmap (c : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₁ ⊕ σ₂) :
      (c.mapDomain (toLex : σ₁ ⊕ σ₂ → σ₁ ⊕ₗ σ₂)) (toLex x) = c x :=
    Finsupp.mapDomain_apply_of_injective toLex.injective c x
  constructor
  · rintro (⟨i, hi, hlt⟩ | ⟨heq, j, hj, hlt⟩)
    · refine ⟨toLex (Sum.inl i), fun z hz ↦ ?_, by simpa [hmap] using hlt⟩
      obtain ⟨i' | j', rfl⟩ := toLex.surjective z
      · simpa [hmap] using hi i' (Sum.Lex.inl_lt_inl_iff.mp hz)
      · exact absurd hz (not_lt_of_gt (Sum.Lex.inl_lt_inr i j'))
    · refine ⟨toLex (Sum.inr j), fun z hz ↦ ?_, by simpa [hmap] using hlt⟩
      obtain ⟨i' | j', rfl⟩ := toLex.surjective z
      · simpa [hmap] using congrArg (fun d : σ₁ →₀ ℕ ↦ d i') heq
      · simpa [hmap] using hj j' (Sum.Lex.inr_lt_inr_iff.mp hz)
  · rintro ⟨z, hz, hlt⟩
    obtain ⟨i | j, rfl⟩ := toLex.surjective z
    · refine Or.inl ⟨i, fun i' hi' ↦ ?_, by simpa [hmap] using hlt⟩
      simpa [hmap] using hz (toLex (Sum.inl i')) (Sum.Lex.inl_lt_inl_iff.mpr hi')
    · refine Or.inr ⟨Finsupp.ext fun i' ↦ ?_, j, fun j' hj' ↦ ?_, by simpa [hmap] using hlt⟩
      · simpa [hmap] using hz (toLex (Sum.inl i')) (Sum.Lex.inl_lt_inr i' j)
      · simpa [hmap] using hz (toLex (Sum.inr j')) (Sum.Lex.inr_lt_inr_iff.mpr hj')
/-- Weak comparison in `MonomialOrder.lex.sumLex MonomialOrder.lex` on `σ₁ ⊕ σ₂` coincides with
weak comparison in `MonomialOrder.lex` on `σ₁ ⊕ₗ σ₂`. -/
theorem lex_sumLex_le_iff_mapDomain_toLex [WellFoundedGT (σ₁ ⊕ₗ σ₂)] {a b : σ₁ ⊕ σ₂ →₀ ℕ} :
    a ≼[MonomialOrder.lex.sumLex MonomialOrder.lex] b ↔
      a.mapDomain toLex ≼[MonomialOrder.lex] b.mapDomain toLex := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, lex_sumLex_lt_iff_mapDomain_toLex,
    EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq,
    (Finsupp.mapDomain_injective toLex.injective).eq_iff]

end LexOrder

/-! ### 2. Bernd's Conjecture -/

section BerndsConjecture

/-- **Bernd's conjecture** (Sturmfels's claim) at dimensions `(n, k)` over a field `K`: for every
`f : Fin k → MvPolynomial (Fin n) K` with empty common zero locus and every Gröbner basis `G` of
`finalGraphIdeal f` under `MonomialOrder.lex.sumLex MonomialOrder.lex`, `G` contains a final
polynomial for `f`. -/
def BerndsConjectureFor (K : Type*) [Field K] (n k : ℕ) : Prop :=
  ∀ (f : Fin k → MvPolynomial (Fin n) K) (G : Set (MvPolynomial (Fin n ⊕ Fin k) K)),
    (MonomialOrder.lex.sumLex MonomialOrder.lex).IsGroebnerBasis G (finalGraphIdeal f) →
    zeroLocus K (Ideal.span (Set.range f)) = ∅ → ∃ g ∈ G, IsFinalPolynomial f g
/-- Definitional expansion of `BerndsConjectureFor`. -/
theorem berndsConjectureFor_def (K : Type*) [Field K] (n k : ℕ) :
    BerndsConjectureFor K n k ↔
      ∀ (f : Fin k → MvPolynomial (Fin n) K) (G : Set (MvPolynomial (Fin n ⊕ Fin k) K)),
        (MonomialOrder.lex.sumLex MonomialOrder.lex).IsGroebnerBasis G (finalGraphIdeal f) →
        zeroLocus K (Ideal.span (Set.range f)) = ∅ → ∃ g ∈ G, IsFinalPolynomial f g := Iff.rfl
/-- Characterization of `BerndsConjectureFor` with implicit dimension parameters. -/
@[simp, grind =] theorem berndsConjectureFor_iff {K : Type*} [Field K] {n k : ℕ} :
    BerndsConjectureFor K n k ↔
      ∀ (f : Fin k → MvPolynomial (Fin n) K) (G : Set (MvPolynomial (Fin n ⊕ Fin k) K)),
        (MonomialOrder.lex.sumLex MonomialOrder.lex).IsGroebnerBasis G (finalGraphIdeal f) →
        zeroLocus K (Ideal.span (Set.range f)) = ∅ → ∃ g ∈ G, IsFinalPolynomial f g := Iff.rfl
/-- **Bernd's conjecture** over a field `K`, universally quantified over all dimensions `n, k`. -/
def BerndsConjecture (K : Type*) [Field K] : Prop := ∀ n k : ℕ, BerndsConjectureFor K n k
/-- Definitional expansion of `BerndsConjecture`. -/
theorem berndsConjecture_def (K : Type*) [Field K] :
    BerndsConjecture K ↔ ∀ n k : ℕ, BerndsConjectureFor K n k := Iff.rfl
/-- Characterization of `BerndsConjecture` with an implicit field parameter. -/
@[simp, grind =] theorem berndsConjecture_iff {K : Type*} [Field K] :
    BerndsConjecture K ↔ ∀ n k : ℕ, BerndsConjectureFor K n k := Iff.rfl

end BerndsConjecture

/-! ### 3. Shared Monomial-Order and Finite-Case Helpers -/

section Helpers

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i; fin_cases i <;> [exact h0; exact h1]
private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by intro i; fin_cases i <;> [exact h0; exact h1; exact h2]
private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by intro i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]
private lemma forall_lt_fin_four {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ i j, i < j → P i j := by
  intro i j hij; fin_cases i <;> fin_cases j
  all_goals first | exact absurd hij (by decide) | assumption
private lemma forall_ne_fin_four {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h10 : P 1 0) (h12 : P 1 2) (h13 : P 1 3)
    (h20 : P 2 0) (h21 : P 2 1) (h23 : P 2 3) (h30 : P 3 0) (h31 : P 3 1) (h32 : P 3 2) :
    ∀ i j, j ≠ i → P i j := by
  intro i j hij; fin_cases i <;> fin_cases j
  all_goals first | exact absurd (by decide) hij | assumption
private lemma forall_mem_image_univ {α : Type*} [DecidableEq α] {n : ℕ} {d : Fin n → α}
    {P : α → Prop} (h : ∀ r : Fin n, P (d r)) : ∀ c ∈ Finset.univ.image d, P c := by
  intro c hc; obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc; exact h r

private lemma strictAnti_fin_of_succ_lt {α : Type*} [Preorder α] {k : ℕ} {f : Fin (k + 1) → α}
    (h : ∀ i : Fin k, f i.succ < f i.castSucc) : StrictAnti f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact h ⟨a, Nat.lt_of_succ_lt_succ hb⟩
    · exact (h ⟨b, Nat.lt_of_succ_lt_succ hb⟩).trans (ih (Nat.lt_of_succ_lt hb) hlt)

private def HasLexSumLexSpec {n m' k : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n ⊕ Fin m') R) (d : Fin (k + 1) → (Fin n ⊕ Fin m' →₀ ℕ)) : Prop :=
  p.support = Finset.univ.image d ∧
    (MonomialOrder.lex.sumLex MonomialOrder.lex).degree p = d 0 ∧
    (MonomialOrder.lex.sumLex MonomialOrder.lex).Monic p

private lemma hasLexSumLexSpec_of_monomial_sum {n m' k : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin n ⊕ Fin m') R} (d : Fin (k + 1) → (Fin n ⊕ Fin m' →₀ ℕ))
    (c : Fin (k + 1) → R) (hp : p = ∑ i : Fin (k + 1), monomial (d i) (c i)) (hc0 : c 0 = 1)
    (hc : ∀ i, c i ≠ 0)
    (hlt : ∀ i : Fin k, d i.succ ≺[MonomialOrder.lex.sumLex MonomialOrder.lex] d i.castSucc) :
    HasLexSumLexSpec p d := by
  let m : MonomialOrder (Fin n ⊕ Fin m') := MonomialOrder.lex.sumLex MonomialOrder.lex
  have hanti : StrictAnti (m.toSyn ∘ d) := strictAnti_fin_of_succ_lt hlt
  have hinj : Function.Injective d := fun i j hij ↦ hanti.injective (congrArg m.toSyn hij)
  have hcoeff (i : Fin (k + 1)) : p.coeff (d i) = c i := by
    rw [hp, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsupp : p.support = Finset.univ.image d := by
    ext e; simp only [mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun he ↦ by_contra fun hne ↦ he ?_, fun ⟨i, hi⟩ ↦ hi ▸ hcoeff i ▸ hc i⟩
    rw [hp, coeff_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [coeff_monomial, show d i ≠ e from fun h ↦ hne ⟨i, h⟩]
  have hdeg : m.degree p = d 0 := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr fun e he ↦ ?_)
      (m.le_degree (hsupp ▸ Finset.mem_image_of_mem d (Finset.mem_univ 0))))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsupp ▸ he)
    exact (eq_or_ne i 0).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hanti (Fin.pos_iff_ne_zero.mpr h)).le
  exact ⟨hsupp, hdeg, by rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff 0, hc0]⟩

private lemma lex_sumLex_lt_of_inl {σ₁ σ₂ : Type*} [LinearOrder σ₁] [WellFoundedGT σ₁]
    [LinearOrder σ₂] [WellFoundedGT σ₂] {a b : σ₁ ⊕ σ₂ →₀ ℕ} (i₀ : σ₁)
    (heq : ∀ i < i₀, a (Sum.inl i) = b (Sum.inl i)) (hlt : a (Sum.inl i₀) < b (Sum.inl i₀)) :
    a ≺[MonomialOrder.lex.sumLex MonomialOrder.lex] b :=
  MonomialOrder.sumLex_lt_iff.mpr <| Or.inl <|
    MonomialOrder.lex_lt_iff.mpr <| Finsupp.Lex.lt_iff.mpr ⟨i₀, heq, hlt⟩
private lemma lex_sumLex_lt_of_inr {σ₁ σ₂ : Type*} [LinearOrder σ₁] [WellFoundedGT σ₁]
    [LinearOrder σ₂] [WellFoundedGT σ₂] {a b : σ₁ ⊕ σ₂ →₀ ℕ} (j₀ : σ₂)
    (hinl : ∀ i, a (Sum.inl i) = b (Sum.inl i)) (heq : ∀ j < j₀, a (Sum.inr j) = b (Sum.inr j))
    (hlt : a (Sum.inr j₀) < b (Sum.inr j₀)) :
    a ≺[MonomialOrder.lex.sumLex MonomialOrder.lex] b :=
  MonomialOrder.sumLex_lt_iff.mpr <| Or.inr
    ⟨Finsupp.ext hinl, MonomialOrder.lex_lt_iff.mpr <| Finsupp.Lex.lt_iff.mpr ⟨j₀, heq, hlt⟩⟩
private lemma support_single_of_ne_zero {σ : Type*} (u : σ) {n : ℕ} (hn : n ≠ 0) :
    (Finsupp.single u n).support = {u} := by
  classical ext x; by_cases hx : x = u <;> simp [hx, hn]
private lemma support_single_add_single {σ : Type*} [DecidableEq σ] {u v : σ} (huv : u ≠ v) :
    (Finsupp.single u 1 + Finsupp.single v 1).support = {u, v} := by
  ext x
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  · by_cases hxv : x = v <;> simp [hxu, hxv]
private lemma not_le_of_lt_apply {σ : Type*} {d₁ d₂ : σ →₀ ℕ} (v : σ) (h : d₂ v < d₁ v) :
    ¬ d₁ ≤ d₂ := fun hle ↦ (hle v).not_gt h
private lemma not_degree_le_of_spec {n m' k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    {p q : MvPolynomial (Fin n ⊕ Fin m') R} {d₁ : Fin (k₁ + 1) → (Fin n ⊕ Fin m' →₀ ℕ)}
    {d₂ : Fin (k₂ + 1) → (Fin n ⊕ Fin m' →₀ ℕ)} (hp : HasLexSumLexSpec p d₁)
    (hq : HasLexSumLexSpec q d₂) (v : Fin n ⊕ Fin m') (h : ∀ r, d₁ r v < d₂ 0 v) :
    ∀ c ∈ p.support, ¬ (MonomialOrder.lex.sumLex MonomialOrder.lex).degree q ≤ c := by
  rw [hp.1, hq.2.1]; exact forall_mem_image_univ fun r ↦ not_le_of_lt_apply v (h r)
private lemma sPolynomial_of_monic_single_sub {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {f g : MvPolynomial σ R} (hf : m.Monic f) (hg : m.Monic g) {u v : σ}
    (hgf : m.degree g - m.degree f = Finsupp.single u 1)
    (hfg : m.degree f - m.degree g = Finsupp.single v 1) :
    m.sPolynomial f g = X u * f - X v * g := by
  rw [MonomialOrder.sPolynomial, hgf, hfg, hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one]; rfl
private lemma span_range_eq_finalGraphIdeal {σ ι κ R : Type*} [CommRing R]
    {f : ι → MvPolynomial σ R} {g : κ → MvPolynomial (σ ⊕ ι) R}
    (heval : ∀ i, finalEval f (g i) = 0)
    (hgen : ∀ j, X (Sum.inr j) - rename Sum.inl (f j) ∈ Ideal.span (Set.range g)) :
    Ideal.span (Set.range g) = finalGraphIdeal f := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact mem_finalGraphIdeal_iff.mpr (heval i)
  · rw [finalGraphIdeal_def, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hgen j
private lemma isReducedGroebnerBasis_singleton_one_of_eq_top {σ R : Type*} [CommSemiring R]
    [Nontrivial R] (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ R)} (hI : I = ⊤) :
    m.IsReducedGroebnerBasis {(1 : MvPolynomial σ R)} I := by
  refine ⟨MonomialOrder.IsGroebnerBasis.mk (by simp [hI]) ?_, by simp, by simp, ?_⟩
  · rw [hI, Set.image_singleton, m.leadingTerm_one, Ideal.span_singleton_one]
    exact (Ideal.eq_top_iff_one _).mpr
      (Ideal.subset_span ⟨1, Submodule.mem_top, m.leadingTerm_one⟩)
  · rintro _ rfl _ _ _ rfl hne; exact absurd rfl hne
private lemma ne_C_of_aeval_ne {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (u v : σ → R) (h : aeval u p ≠ aeval v p) (c : R) : p ≠ C c := by
  rintro rfl; exact h (by simp)

end Helpers

/-! ### 4. Lundgaard–Poulsen Counterexample (`n = 3, k = 3`) -/

section LundgaardPoulsenSystem

/-- The three-polynomial system `f_0 = X 1 + X 2`, `f_1 = X 1 * X 2`, `f_2 = X 0 * X 2 + 1` in
`MvPolynomial (Fin 3) R` from Lundgaard and Poulsen's counterexample to Bernd's conjecture. -/
noncomputable def lundgaardPoulsenSystem (R : Type*) [CommSemiring R] :
    Fin 3 → MvPolynomial (Fin 3) R := ![X 1 + X 2, X 1 * X 2, X 0 * X 2 + 1]

/-- Definitional expansion of `lundgaardPoulsenSystem`. -/
theorem lundgaardPoulsenSystem_def (R : Type*) [CommSemiring R] :
    lundgaardPoulsenSystem R = ![X 1 + X 2, X 1 * X 2, X 0 * X 2 + 1] := rfl
/-- First polynomial `X 1 + X 2` of `lundgaardPoulsenSystem R`. -/
@[simp, grind =] theorem lundgaardPoulsenSystem_zero (R : Type*) [CommSemiring R] :
    lundgaardPoulsenSystem R 0 = X 1 + X 2 := rfl
/-- Second polynomial `X 1 * X 2` of `lundgaardPoulsenSystem R`. -/
@[simp, grind =] theorem lundgaardPoulsenSystem_one (R : Type*) [CommSemiring R] :
    lundgaardPoulsenSystem R 1 = X 1 * X 2 := rfl
/-- Third polynomial `X 0 * X 2 + 1` of `lundgaardPoulsenSystem R`. -/
@[simp, grind =] theorem lundgaardPoulsenSystem_two (R : Type*) [CommSemiring R] :
    lundgaardPoulsenSystem R 2 = X 0 * X 2 + 1 := rfl

/-- Explicit Bézout identity `(-X 0) * f 0 - X 0 ^ 2 * f 1 + (1 + X 0 * X 1) * f 2 = 1`. -/
theorem bezout_lundgaardPoulsenSystem (R : Type*) [CommRing R] :
    (-X 0) * lundgaardPoulsenSystem R 0 - X 0 ^ 2 * lundgaardPoulsenSystem R 1 +
      (1 + X 0 * X 1) * lundgaardPoulsenSystem R 2 = 1 := by
  simp only [lundgaardPoulsenSystem_zero, lundgaardPoulsenSystem_one, lundgaardPoulsenSystem_two]
  ring
/-- Over any commutative ring `R`, `1 ∈ Ideal.span (Set.range (lundgaardPoulsenSystem R))`. -/
theorem one_mem_span_lundgaardPoulsenSystem (R : Type*) [CommRing R] :
    (1 : MvPolynomial (Fin 3) R) ∈ Ideal.span (Set.range (lundgaardPoulsenSystem R)) := by
  rw [← bezout_lundgaardPoulsenSystem R]
  exact add_mem
    (sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 0)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 1))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 2)))
/-- Over any commutative ring `R`, `lundgaardPoulsenSystem R` generates the unit ideal `⊤`. -/
@[simp] theorem span_lundgaardPoulsenSystem_eq_top (R : Type*) [CommRing R] :
    Ideal.span (Set.range (lundgaardPoulsenSystem R)) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (one_mem_span_lundgaardPoulsenSystem R)
/-- Over any nontrivial commutative ring `R`, `{1}` is the reduced Gröbner basis of
`Ideal.span (Set.range (lundgaardPoulsenSystem R))` under `MonomialOrder.lex`. -/
theorem isReducedGroebnerBasis_singleton_one_lundgaardPoulsenSystem (R : Type*) [CommRing R]
    [Nontrivial R] :
    (MonomialOrder.lex (σ := Fin 3)).IsReducedGroebnerBasis {(1 : MvPolynomial (Fin 3) R)}
      (Ideal.span (Set.range (lundgaardPoulsenSystem R))) :=
  isReducedGroebnerBasis_singleton_one_of_eq_top MonomialOrder.lex
    (span_lundgaardPoulsenSystem_eq_top R)
/-- Over any field `K`, the common zero locus of `lundgaardPoulsenSystem K` is empty. -/
theorem zeroLocus_lundgaardPoulsenSystem_eq_empty (K : Type*) [Field K] :
    zeroLocus K (Ideal.span (Set.range (lundgaardPoulsenSystem K))) = ∅ := by
  simp [span_lundgaardPoulsenSystem_eq_top]
/-- Over `ℂ`, the common zero locus of `lundgaardPoulsenSystem ℂ` is empty. -/
theorem zeroLocus_lundgaardPoulsenSystem_complex_eq_empty :
    zeroLocus ℂ (Ideal.span (Set.range (lundgaardPoulsenSystem ℂ))) = ∅ :=
  zeroLocus_lundgaardPoulsenSystem_eq_empty ℂ

end LundgaardPoulsenSystem

section LundgaardPoulsenGraphBasis

/-- The four-element family in `MvPolynomial (Fin 3 ⊕ Fin 3) R` forming the reduced Gröbner basis
of `finalGraphIdeal (lundgaardPoulsenSystem R)` under `MonomialOrder.lex.sumLex MonomialOrder.lex`:
`g 0 = x_1 y_2 + x_3 y_3 - x_3 - y_1 y_3 + y_1`, `g 1 = x_3^2 - x_3 y_1 + y_2`,
`g 2 = x_2 + x_3 - y_1`, `g 3 = x_1 x_3 - y_3 + 1`. -/
noncomputable def lundgaardPoulsenGraphBasis (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) R :=
  ![X (.inl 0) * X (.inr 1) + X (.inl 2) * X (.inr 2) - X (.inl 2) -
      X (.inr 0) * X (.inr 2) + X (.inr 0),
    X (.inl 2) ^ 2 - X (.inl 2) * X (.inr 0) + X (.inr 1),
    X (.inl 1) + X (.inl 2) - X (.inr 0),
    X (.inl 0) * X (.inl 2) - X (.inr 2) + 1]

/-- Definitional expansion of `lundgaardPoulsenGraphBasis`. -/
theorem lundgaardPoulsenGraphBasis_def (R : Type*) [CommRing R] :
    lundgaardPoulsenGraphBasis R =
      ![X (.inl 0) * X (.inr 1) + X (.inl 2) * X (.inr 2) - X (.inl 2) -
          X (.inr 0) * X (.inr 2) + X (.inr 0),
        X (.inl 2) ^ 2 - X (.inl 2) * X (.inr 0) + X (.inr 1),
        X (.inl 1) + X (.inl 2) - X (.inr 0),
        X (.inl 0) * X (.inl 2) - X (.inr 2) + 1] := rfl
/-- First basis element `x_1 y_2 + x_3 y_3 - x_3 - y_1 y_3 + y_1` of
`lundgaardPoulsenGraphBasis R`. -/
@[simp, grind =] theorem lundgaardPoulsenGraphBasis_zero (R : Type*) [CommRing R] :
    lundgaardPoulsenGraphBasis R 0 = X (.inl 0) * X (.inr 1) + X (.inl 2) * X (.inr 2) -
      X (.inl 2) - X (.inr 0) * X (.inr 2) + X (.inr 0) := rfl
/-- Second basis element `x_3^2 - x_3 y_1 + y_2` of `lundgaardPoulsenGraphBasis R`. -/
@[simp, grind =] theorem lundgaardPoulsenGraphBasis_one (R : Type*) [CommRing R] :
    lundgaardPoulsenGraphBasis R 1 = X (.inl 2) ^ 2 - X (.inl 2) * X (.inr 0) + X (.inr 1) := rfl
/-- Third basis element `x_2 + x_3 - y_1` of `lundgaardPoulsenGraphBasis R`. -/
@[simp, grind =] theorem lundgaardPoulsenGraphBasis_two (R : Type*) [CommRing R] :
    lundgaardPoulsenGraphBasis R 2 = X (.inl 1) + X (.inl 2) - X (.inr 0) := rfl
/-- Fourth basis element `x_1 x_3 - y_3 + 1` of `lundgaardPoulsenGraphBasis R`. -/
@[simp, grind =] theorem lundgaardPoulsenGraphBasis_three (R : Type*) [CommRing R] :
    lundgaardPoulsenGraphBasis R 3 = X (.inl 0) * X (.inl 2) - X (.inr 2) + 1 := rfl

/-- Over any commutative ring `R`, `lundgaardPoulsenGraphBasis R` spans
`finalGraphIdeal (lundgaardPoulsenSystem R)`. -/
theorem span_lundgaardPoulsenGraphBasis_eq_finalGraphIdeal (R : Type*) [CommRing R] :
    Ideal.span (Set.range (lundgaardPoulsenGraphBasis R)) =
      finalGraphIdeal (lundgaardPoulsenSystem R) := by
  have hg (k : Fin 4) : lundgaardPoulsenGraphBasis R k ∈
      Ideal.span (Set.range (lundgaardPoulsenGraphBasis R)) :=
    Ideal.subset_span (Set.mem_range_self k)
  refine span_range_eq_finalGraphIdeal ?_ (forall_fin_three ?_ ?_ ?_)
  · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      · simp only [lundgaardPoulsenGraphBasis_zero, lundgaardPoulsenGraphBasis_one,
          lundgaardPoulsenGraphBasis_two, lundgaardPoulsenGraphBasis_three, map_add, map_sub,
          map_mul, map_pow, map_one, finalEval_X_inl, finalEval_X_inr,
          lundgaardPoulsenSystem_zero, lundgaardPoulsenSystem_one, lundgaardPoulsenSystem_two]; ring
  · rw [show X (Sum.inr (0 : Fin 3)) - rename Sum.inl (lundgaardPoulsenSystem R 0) =
        -lundgaardPoulsenGraphBasis R 2 by
      simp only [lundgaardPoulsenSystem_zero, lundgaardPoulsenGraphBasis_two, map_add, rename_X]
      ring]; exact neg_mem (hg 2)
  · rw [show X (Sum.inr (1 : Fin 3)) - rename Sum.inl (lundgaardPoulsenSystem R 1) =
        lundgaardPoulsenGraphBasis R 1 - X (Sum.inl 2) * lundgaardPoulsenGraphBasis R 2 by
      simp only [lundgaardPoulsenSystem_one, lundgaardPoulsenGraphBasis_one,
        lundgaardPoulsenGraphBasis_two, map_mul, rename_X]; ring]
    exact sub_mem (hg 1) (Ideal.mul_mem_left _ _ (hg 2))
  · rw [show X (Sum.inr (2 : Fin 3)) - rename Sum.inl (lundgaardPoulsenSystem R 2) =
        -lundgaardPoulsenGraphBasis R 3 by
      simp only [lundgaardPoulsenSystem_two, lundgaardPoulsenGraphBasis_three, map_add, map_mul,
        map_one, rename_X]; ring]; exact neg_mem (hg 3)

private noncomputable def lpExp0 : Fin 5 → (Fin 3 ⊕ Fin 3 →₀ ℕ) :=
  ![Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 1) 1,
    Finsupp.single (.inl 2) 1 + Finsupp.single (.inr 2) 1, Finsupp.single (.inl 2) 1,
    Finsupp.single (.inr 0) 1 + Finsupp.single (.inr 2) 1, Finsupp.single (.inr 0) 1]
private noncomputable def lpExp1 : Fin 3 → (Fin 3 ⊕ Fin 3 →₀ ℕ) :=
  ![Finsupp.single (.inl 2) 2, Finsupp.single (.inl 2) 1 + Finsupp.single (.inr 0) 1,
    Finsupp.single (.inr 1) 1]
private noncomputable def lpExp2 : Fin 3 → (Fin 3 ⊕ Fin 3 →₀ ℕ) :=
  ![Finsupp.single (.inl 1) 1, Finsupp.single (.inl 2) 1, Finsupp.single (.inr 0) 1]
private noncomputable def lpExp3 : Fin 3 → (Fin 3 ⊕ Fin 3 →₀ ℕ) :=
  ![Finsupp.single (.inl 0) 1 + Finsupp.single (.inl 2) 1, Finsupp.single (.inr 2) 1, 0]

private lemma lundgaardPoulsenGraphBasis_zero_spec {R : Type*} [CommRing R] [Nontrivial R] :
    HasLexSumLexSpec (lundgaardPoulsenGraphBasis R 0) lpExp0 := by
  refine hasLexSumLexSpec_of_monomial_sum lpExp0 ![1, 1, -1, -1, 1] ?_ rfl
    (fun i ↦ by fin_cases i <;> simp [one_ne_zero]) (forall_fin_four ?_ ?_ ?_ ?_)
  · simp only [lundgaardPoulsenGraphBasis_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, lpExp0,
      Matrix.cons_val_zero, Matrix.cons_val_succ, X, monomial_mul_monomial, mul_one, map_neg]; ring
  · exact lex_sumLex_lt_of_inl 0 (by simp) (by simp [lpExp0])
  · exact lex_sumLex_lt_of_inr 2 (fun k ↦ by fin_cases k <;> simp [lpExp0])
      (fun k hk ↦ by fin_cases k <;> simp [lpExp0] at hk ⊢) (by simp [lpExp0])
  · exact lex_sumLex_lt_of_inl 2
      (fun k hk ↦ by fin_cases k <;> simp [lpExp0] at hk ⊢) (by simp [lpExp0])
  · exact lex_sumLex_lt_of_inr 2 (fun k ↦ by fin_cases k <;> simp [lpExp0])
      (fun k hk ↦ by fin_cases k <;> simp [lpExp0] at hk ⊢) (by simp [lpExp0])
private lemma lundgaardPoulsenGraphBasis_one_spec {R : Type*} [CommRing R] [Nontrivial R] :
    HasLexSumLexSpec (lundgaardPoulsenGraphBasis R 1) lpExp1 := by
  refine hasLexSumLexSpec_of_monomial_sum lpExp1 ![1, -1, 1] ?_ rfl
    (fun i ↦ by fin_cases i <;> simp [one_ne_zero]) (forall_fin_two ?_ ?_)
  · simp only [lundgaardPoulsenGraphBasis_one, Fin.sum_univ_succ, Fin.sum_univ_zero, lpExp1,
      Matrix.cons_val_zero, Matrix.cons_val_succ, sq, X, monomial_mul_monomial, mul_one, map_neg]
    rw [← Finsupp.single_add]; ring
  · exact lex_sumLex_lt_of_inl 2
      (fun k hk ↦ by fin_cases k <;> simp [lpExp1] at hk ⊢) (by simp [lpExp1])
  · exact lex_sumLex_lt_of_inl 2
      (fun k hk ↦ by fin_cases k <;> simp [lpExp1] at hk ⊢) (by simp [lpExp1])
private lemma lundgaardPoulsenGraphBasis_two_spec {R : Type*} [CommRing R] [Nontrivial R] :
    HasLexSumLexSpec (lundgaardPoulsenGraphBasis R 2) lpExp2 := by
  refine hasLexSumLexSpec_of_monomial_sum lpExp2 ![1, 1, -1] ?_ rfl
    (fun i ↦ by fin_cases i <;> simp [one_ne_zero]) (forall_fin_two ?_ ?_)
  · simp only [lundgaardPoulsenGraphBasis_two, Fin.sum_univ_succ, Fin.sum_univ_zero, lpExp2,
      Matrix.cons_val_zero, Matrix.cons_val_succ, X, map_neg]; ring
  · exact lex_sumLex_lt_of_inl 1
      (fun k hk ↦ by fin_cases k <;> simp [lpExp2] at hk ⊢) (by simp [lpExp2])
  · exact lex_sumLex_lt_of_inl 2
      (fun k hk ↦ by fin_cases k <;> simp [lpExp2] at hk ⊢) (by simp [lpExp2])
private lemma lundgaardPoulsenGraphBasis_three_spec {R : Type*} [CommRing R] [Nontrivial R] :
    HasLexSumLexSpec (lundgaardPoulsenGraphBasis R 3) lpExp3 := by
  refine hasLexSumLexSpec_of_monomial_sum lpExp3 ![1, -1, 1] ?_ rfl
    (fun i ↦ by fin_cases i <;> simp [one_ne_zero]) (forall_fin_two ?_ ?_)
  · simp only [lundgaardPoulsenGraphBasis_three, Fin.sum_univ_succ, Fin.sum_univ_zero, lpExp3,
      Matrix.cons_val_zero, Matrix.cons_val_succ, X, monomial_mul_monomial, mul_one, map_neg,
      MvPolynomial.one_def]; ring
  · exact lex_sumLex_lt_of_inl 0 (by simp) (by simp [lpExp3])
  · exact lex_sumLex_lt_of_inr 2 (fun k ↦ by fin_cases k <;> simp [lpExp3])
      (fun k hk ↦ by fin_cases k <;> simp [lpExp3] at hk ⊢) (by simp [lpExp3])

/-- Leading exponent `x_1 y_2` of `lundgaardPoulsenGraphBasis R 0`. -/
theorem degree_lundgaardPoulsenGraphBasis_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).degree (lundgaardPoulsenGraphBasis R 0) =
      Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 1) 1 :=
  lundgaardPoulsenGraphBasis_zero_spec.2.1
/-- Leading exponent `x_3^2` of `lundgaardPoulsenGraphBasis R 1`. -/
theorem degree_lundgaardPoulsenGraphBasis_one {R : Type*} [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).degree (lundgaardPoulsenGraphBasis R 1) =
      Finsupp.single (.inl 2) 2 := lundgaardPoulsenGraphBasis_one_spec.2.1
/-- Leading exponent `x_2` of `lundgaardPoulsenGraphBasis R 2`. -/
theorem degree_lundgaardPoulsenGraphBasis_two {R : Type*} [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).degree (lundgaardPoulsenGraphBasis R 2) =
      Finsupp.single (.inl 1) 1 := lundgaardPoulsenGraphBasis_two_spec.2.1
/-- Leading exponent `x_1 x_3` of `lundgaardPoulsenGraphBasis R 3`. -/
theorem degree_lundgaardPoulsenGraphBasis_three {R : Type*} [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).degree (lundgaardPoulsenGraphBasis R 3) =
      Finsupp.single (.inl 0) 1 + Finsupp.single (.inl 2) 1 :=
  lundgaardPoulsenGraphBasis_three_spec.2.1

/-- Every element of `lundgaardPoulsenGraphBasis R` is monic under
`MonomialOrder.lex.sumLex MonomialOrder.lex`. -/
theorem monic_lundgaardPoulsenGraphBasis {R : Type*} [CommRing R] (i : Fin 4) :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).Monic (lundgaardPoulsenGraphBasis R i) := by
  nontriviality R
  exact forall_fin_four (P := fun i ↦ (MonomialOrder.lex.sumLex MonomialOrder.lex).Monic
    (lundgaardPoulsenGraphBasis R i)) lundgaardPoulsenGraphBasis_zero_spec.2.2
    lundgaardPoulsenGraphBasis_one_spec.2.2 lundgaardPoulsenGraphBasis_two_spec.2.2
    lundgaardPoulsenGraphBasis_three_spec.2.2 i

/-- Support of `lundgaardPoulsenGraphBasis R 0`. -/
theorem support_lundgaardPoulsenGraphBasis_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenGraphBasis R 0).support =
      {Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 1) 1,
       Finsupp.single (.inl 2) 1 + Finsupp.single (.inr 2) 1, Finsupp.single (.inl 2) 1,
       Finsupp.single (.inr 0) 1 + Finsupp.single (.inr 2) 1, Finsupp.single (.inr 0) 1} := by
  rw [lundgaardPoulsenGraphBasis_zero_spec.1]; ext x; simp [lpExp0, Fin.exists_fin_succ, eq_comm]
/-- Support of `lundgaardPoulsenGraphBasis R 1`. -/
theorem support_lundgaardPoulsenGraphBasis_one {R : Type*} [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenGraphBasis R 1).support =
      {Finsupp.single (.inl 2) 2, Finsupp.single (.inl 2) 1 + Finsupp.single (.inr 0) 1,
       Finsupp.single (.inr 1) 1} := by
  rw [lundgaardPoulsenGraphBasis_one_spec.1]; ext x; simp [lpExp1, Fin.exists_fin_succ, eq_comm]
/-- Support of `lundgaardPoulsenGraphBasis R 2`. -/
theorem support_lundgaardPoulsenGraphBasis_two {R : Type*} [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenGraphBasis R 2).support =
      {Finsupp.single (.inl 1) 1, Finsupp.single (.inl 2) 1, Finsupp.single (.inr 0) 1} := by
  rw [lundgaardPoulsenGraphBasis_two_spec.1]; ext x; simp [lpExp2, Fin.exists_fin_succ, eq_comm]
/-- Support of `lundgaardPoulsenGraphBasis R 3`. -/
theorem support_lundgaardPoulsenGraphBasis_three {R : Type*} [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenGraphBasis R 3).support =
      {Finsupp.single (.inl 0) 1 + Finsupp.single (.inl 2) 1, Finsupp.single (.inr 2) 1, 0} := by
  rw [lundgaardPoulsenGraphBasis_three_spec.1]; ext x; simp [lpExp3, Fin.exists_fin_succ, eq_comm]

/-- Explicit S-polynomial identity `S(g 0, g 3) = (X (Sum.inr 2) - 1) * g 1`. -/
theorem sPolynomial_lundgaardPoulsenGraphBasis_zero_three {R : Type*} [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).sPolynomial
        (lundgaardPoulsenGraphBasis R 0) (lundgaardPoulsenGraphBasis R 3) =
      (X (.inr 2) - 1) * lundgaardPoulsenGraphBasis R 1 := by
  rw [sPolynomial_of_monic_single_sub (u := .inl 2) (v := .inr 1)
    (monic_lundgaardPoulsenGraphBasis 0) (monic_lundgaardPoulsenGraphBasis 3)
    (by rw [degree_lundgaardPoulsenGraphBasis_three, degree_lundgaardPoulsenGraphBasis_zero]
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp)
    (by rw [degree_lundgaardPoulsenGraphBasis_zero, degree_lundgaardPoulsenGraphBasis_three]
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp)]
  simp only [lundgaardPoulsenGraphBasis_zero, lundgaardPoulsenGraphBasis_one,
    lundgaardPoulsenGraphBasis_three]; ring

/-- Explicit S-polynomial identity `S(g 1, g 3) = 1 * g 0 + (-X (Sum.inr 0)) * g 3`. -/
theorem sPolynomial_lundgaardPoulsenGraphBasis_one_three {R : Type*} [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).sPolynomial
        (lundgaardPoulsenGraphBasis R 1) (lundgaardPoulsenGraphBasis R 3) =
      1 * lundgaardPoulsenGraphBasis R 0 + (-X (.inr 0)) * lundgaardPoulsenGraphBasis R 3 := by
  rw [sPolynomial_of_monic_single_sub (u := .inl 0) (v := .inl 2)
    (monic_lundgaardPoulsenGraphBasis 1) (monic_lundgaardPoulsenGraphBasis 3)
    (by rw [degree_lundgaardPoulsenGraphBasis_three, degree_lundgaardPoulsenGraphBasis_one]
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp)
    (by rw [degree_lundgaardPoulsenGraphBasis_one, degree_lundgaardPoulsenGraphBasis_three]
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp)]
  simp only [lundgaardPoulsenGraphBasis_zero, lundgaardPoulsenGraphBasis_one,
    lundgaardPoulsenGraphBasis_three]; ring

/-- Over any nontrivial commutative ring `R`, `Set.range (lundgaardPoulsenGraphBasis R)` is a
Gröbner basis of `finalGraphIdeal (lundgaardPoulsenSystem R)`. -/
theorem isGroebnerBasis_lundgaardPoulsenGraphBasis (R : Type*) [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).IsGroebnerBasis
      (Set.range (lundgaardPoulsenGraphBasis R)) (finalGraphIdeal (lundgaardPoulsenSystem R)) := by
  set m : MonomialOrder (Fin 3 ⊕ Fin 3) := MonomialOrder.lex.sumLex MonomialOrder.lex
  rw [← span_lundgaardPoulsenGraphBasis_eq_finalGraphIdeal R]
  have hunit (i : Fin 4) (_ : lundgaardPoulsenGraphBasis R i ≠ 0) :
      IsUnit (m.leadingCoeff (lundgaardPoulsenGraphBasis R i)) := by
    rw [(monic_lundgaardPoulsenGraphBasis i).leadingCoeff_eq_one]; exact isUnit_one
  have hs0 : (m.degree (lundgaardPoulsenGraphBasis R 0)).support = {.inl 0, .inr 1} := by
    rw [degree_lundgaardPoulsenGraphBasis_zero]; exact support_single_add_single (by decide)
  have hs1 : (m.degree (lundgaardPoulsenGraphBasis R 1)).support = {.inl 2} := by
    rw [degree_lundgaardPoulsenGraphBasis_one]
    exact support_single_of_ne_zero (Sum.inl 2 : Fin 3 ⊕ Fin 3) two_ne_zero
  have hs2 : (m.degree (lundgaardPoulsenGraphBasis R 2)).support = {.inl 1} := by
    rw [degree_lundgaardPoulsenGraphBasis_two]
    exact support_single_of_ne_zero (Sum.inl 1 : Fin 3 ⊕ Fin 3) one_ne_zero
  have hs3 : (m.degree (lundgaardPoulsenGraphBasis R 3)).support = {.inl 0, .inl 2} := by
    rw [degree_lundgaardPoulsenGraphBasis_three]; exact support_single_add_single (by decide)
  refine MonomialOrder.isGroebnerBasis_span_range_of_lt (lundgaardPoulsenGraphBasis R) hunit
    (forall_lt_fin_four (fun h ↦ absurd (by rw [hs0, hs1]; decide) h)
      (fun h ↦ absurd (by rw [hs0, hs2]; decide) h) ?_
      (fun h ↦ absurd (by rw [hs1, hs2]; decide) h) ?_
      (fun h ↦ absurd (by rw [hs2, hs3]; decide) h))
  · intro _
    rw [show m.sPolynomial (lundgaardPoulsenGraphBasis R 0) (lundgaardPoulsenGraphBasis R 3) =
        (X (.inr 2) - 1) * lundgaardPoulsenGraphBasis R 1 from
      sPolynomial_lundgaardPoulsenGraphBasis_zero_three]
    exact MonomialOrder.IsRemainder.zero_of_mul_mem (Set.mem_range_self 1) (hunit 1) _
  · intro _; set q : MvPolynomial (Fin 3 ⊕ Fin 3) R := -X (.inr 0)
    have hsp : m.sPolynomial (lundgaardPoulsenGraphBasis R 1) (lundgaardPoulsenGraphBasis R 3) =
        1 * lundgaardPoulsenGraphBasis R 0 + q * lundgaardPoulsenGraphBasis R 3 :=
      sPolynomial_lundgaardPoulsenGraphBasis_one_three
    refine MonomialOrder.IsRemainder.zero_of_sub_mul_of_isUnit (q := q)
      (Set.mem_range_self 3) (hunit 3) ?_ ?_
    · rw [show m.sPolynomial (lundgaardPoulsenGraphBasis R 1) (lundgaardPoulsenGraphBasis R 3) -
          q * lundgaardPoulsenGraphBasis R 3 = lundgaardPoulsenGraphBasis R 0 by rw [hsp]; ring]
      exact MonomialOrder.IsRemainder.zero_of_mem (Set.mem_range_self 0)
    · have hqg3_deg : m.degree (q * lundgaardPoulsenGraphBasis R 3) =
          Finsupp.single (.inr 0) 1 + (Finsupp.single (.inl 0) 1 + Finsupp.single (.inl 2) 1) := by
        rw [show q * lundgaardPoulsenGraphBasis R 3 = -(X (.inr 0) * lundgaardPoulsenGraphBasis R 3)
          from neg_mul _ _, m.degree_neg, m.degree_mul_of_mul_leadingCoeff_ne_zero
          (by rw [m.leadingCoeff_X, (monic_lundgaardPoulsenGraphBasis 3).leadingCoeff_eq_one,
                mul_one]; exact one_ne_zero), m.degree_X, degree_lundgaardPoulsenGraphBasis_three]
      have hlt : m.withBotDegree (lundgaardPoulsenGraphBasis R 0) ≺'[m]
          m.withBotDegree (q * lundgaardPoulsenGraphBasis R 3) := by
        rw [m.withBotDegree_lt_withBotDegree_iff_of_ne_zero (q * lundgaardPoulsenGraphBasis R 3)
          (monic_lundgaardPoulsenGraphBasis 0).ne_zero, degree_lundgaardPoulsenGraphBasis_zero,
          hqg3_deg]
        exact lex_sumLex_lt_of_inl 2 (fun k hk ↦ by fin_cases k <;> simp at hk ⊢) (by simp)
      rw [show m.sPolynomial (lundgaardPoulsenGraphBasis R 1) (lundgaardPoulsenGraphBasis R 3) =
          q * lundgaardPoulsenGraphBasis R 3 + lundgaardPoulsenGraphBasis R 0 by rw [hsp]; ring,
        m.withBotDegree_add_of_lt hlt]
/-- Over any nontrivial commutative ring `R`, `Set.range (lundgaardPoulsenGraphBasis R)` is the
reduced Gröbner basis of `finalGraphIdeal (lundgaardPoulsenSystem R)`. -/
theorem isReducedGroebnerBasis_lundgaardPoulsenGraphBasis (R : Type*) [CommRing R]
    [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).IsReducedGroebnerBasis
      (Set.range (lundgaardPoulsenGraphBasis R)) (finalGraphIdeal (lundgaardPoulsenSystem R)) := by
  have hs0 := lundgaardPoulsenGraphBasis_zero_spec (R := R)
  have hs1 := lundgaardPoulsenGraphBasis_one_spec (R := R)
  have hs2 := lundgaardPoulsenGraphBasis_two_spec (R := R)
  have hs3 := lundgaardPoulsenGraphBasis_three_spec (R := R)
  refine ⟨isGroebnerBasis_lundgaardPoulsenGraphBasis R,
    fun _ ⟨i, h⟩ ↦ h ▸ (monic_lundgaardPoulsenGraphBasis i).ne_zero,
    fun _ ⟨i, h⟩ ↦ h ▸ monic_lundgaardPoulsenGraphBasis i, fun _ ⟨i, hgi⟩ c hc _ ⟨j, hgj⟩ hne ↦ ?_⟩
  subst hgi hgj; revert c
  refine forall_ne_fin_four
    (P := fun i j ↦ ∀ c ∈ (lundgaardPoulsenGraphBasis R i).support,
      ¬ (MonomialOrder.lex.sumLex MonomialOrder.lex).degree (lundgaardPoulsenGraphBasis R j) ≤ c)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j fun h ↦ hne (congrArg (lundgaardPoulsenGraphBasis R) h)
  · exact not_degree_le_of_spec hs0 hs1 (.inl 2) fun r ↦ by fin_cases r <;> simp [lpExp0, lpExp1]
  · exact not_degree_le_of_spec hs0 hs2 (.inl 1) fun r ↦ by fin_cases r <;> simp [lpExp0, lpExp2]
  · rw [hs0.1, hs3.2.1]; refine forall_mem_image_univ fun r ↦ ?_; fin_cases r
    · exact not_le_of_lt_apply (.inl 2) (by simp [lpExp0, lpExp3])
    all_goals exact not_le_of_lt_apply (.inl 0) (by simp [lpExp0, lpExp3])
  · exact not_degree_le_of_spec hs1 hs0 (.inl 0) fun r ↦ by fin_cases r <;> simp [lpExp1, lpExp0]
  · exact not_degree_le_of_spec hs1 hs2 (.inl 1) fun r ↦ by fin_cases r <;> simp [lpExp1, lpExp2]
  · exact not_degree_le_of_spec hs1 hs3 (.inl 0) fun r ↦ by fin_cases r <;> simp [lpExp1, lpExp3]
  · exact not_degree_le_of_spec hs2 hs0 (.inl 0) fun r ↦ by fin_cases r <;> simp [lpExp2, lpExp0]
  · exact not_degree_le_of_spec hs2 hs1 (.inl 2) fun r ↦ by fin_cases r <;> simp [lpExp2, lpExp1]
  · exact not_degree_le_of_spec hs2 hs3 (.inl 0) fun r ↦ by fin_cases r <;> simp [lpExp2, lpExp3]
  · exact not_degree_le_of_spec hs3 hs0 (.inr 1) fun r ↦ by fin_cases r <;> simp [lpExp3, lpExp0]
  · exact not_degree_le_of_spec hs3 hs1 (.inl 2) fun r ↦ by fin_cases r <;> simp [lpExp3, lpExp1]
  · exact not_degree_le_of_spec hs3 hs2 (.inl 1) fun r ↦ by fin_cases r <;> simp [lpExp3, lpExp2]

/-- Over `ℂ`, `Set.range (lundgaardPoulsenGraphBasis ℂ)` is the reduced Gröbner basis of
`finalGraphIdeal (lundgaardPoulsenSystem ℂ)` under `MonomialOrder.lex.sumLex MonomialOrder.lex`. -/
theorem isReducedGroebnerBasis_lundgaardPoulsenGraphBasis_complex :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).IsReducedGroebnerBasis
      (Set.range (lundgaardPoulsenGraphBasis ℂ)) (finalGraphIdeal (lundgaardPoulsenSystem ℂ)) :=
  isReducedGroebnerBasis_lundgaardPoulsenGraphBasis ℂ

/-- Specializing `y_1 = y_2 = y_3 = 0` sends `Set.range (lundgaardPoulsenGraphBasis R)` to
`{-X 2, X 2 ^ 2, X 1 + X 2, X 0 * X 2 + 1}`. -/
theorem image_finalZeroEval_lundgaardPoulsenGraphBasis (R : Type*) [CommRing R] :
    finalZeroEval '' Set.range (lundgaardPoulsenGraphBasis R) =
      {-X 2, X 2 ^ 2, X 1 + X 2, X 0 * X 2 + 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact forall_fin_four (P := fun i ↦ finalZeroEval (lundgaardPoulsenGraphBasis R i) ∈ _)
      (by simp) (by simp) (by simp) (by simp) i
  · rintro p (rfl | rfl | rfl | rfl) <;>
      [exact ⟨_, Set.mem_range_self 0, by simp⟩; exact ⟨_, Set.mem_range_self 1, by simp⟩;
       exact ⟨_, Set.mem_range_self 2, by simp⟩; exact ⟨_, Set.mem_range_self 3, by simp⟩]

/-- Over any nontrivial commutative ring `R`, none of the `y = 0` specializations of
`lundgaardPoulsenGraphBasis R` is a scalar constant `C c`. -/
theorem finalZeroEval_lundgaardPoulsenGraphBasis_ne_C {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin 4) (c : R) : finalZeroEval (lundgaardPoulsenGraphBasis R i) ≠ C c :=
  forall_fin_four (P := fun i ↦ finalZeroEval (lundgaardPoulsenGraphBasis R i) ≠ C c)
    (by rw [show finalZeroEval (lundgaardPoulsenGraphBasis R 0) = -X 2 by simp]
        exact ne_C_of_aeval_ne 0 ![0, 0, 1] (by simp) c)
    (by rw [show finalZeroEval (lundgaardPoulsenGraphBasis R 1) = X 2 ^ 2 by simp]
        exact ne_C_of_aeval_ne 0 ![0, 0, 1] (by simp) c)
    (by rw [show finalZeroEval (lundgaardPoulsenGraphBasis R 2) = X 1 + X 2 by simp]
        exact ne_C_of_aeval_ne 0 ![0, 1, 0] (by simp) c)
    (by rw [show finalZeroEval (lundgaardPoulsenGraphBasis R 3) = X 0 * X 2 + 1 by simp]
        exact ne_C_of_aeval_ne 0 ![1, 0, 1] (by simp) c) i

/-- No member of `Set.range (lundgaardPoulsenGraphBasis R)` is a final polynomial for
`lundgaardPoulsenSystem R` over a nontrivial commutative ring `R`. -/
theorem not_isFinalPolynomial_of_mem_lundgaardPoulsenGraphBasis {R : Type*} [CommRing R]
    [Nontrivial R] {g : MvPolynomial (Fin 3 ⊕ Fin 3) R}
    (hg : g ∈ Set.range (lundgaardPoulsenGraphBasis R)) :
    ¬ IsFinalPolynomial (lundgaardPoulsenSystem R) g := by
  obtain ⟨i, rfl⟩ := hg; intro hfin; obtain ⟨c, -, hc⟩ := hfin.exists_finalZeroEval_eq_C
  exact finalZeroEval_lundgaardPoulsenGraphBasis_ne_C i c hc

end LundgaardPoulsenGraphBasis

/-! ### 5. Refutation of Bernd's Conjecture -/

section Refutation

/-- Over any field `K`, Bernd's conjecture fails at dimensions `n = 3, k = 3`. -/
theorem not_berndsConjectureFor_three_three (K : Type*) [Field K] :
    ¬ BerndsConjectureFor K 3 3 := fun h ↦ by
  obtain ⟨g, hg, hfin⟩ := h (lundgaardPoulsenSystem K) (Set.range (lundgaardPoulsenGraphBasis K))
    (isGroebnerBasis_lundgaardPoulsenGraphBasis K) (zeroLocus_lundgaardPoulsenSystem_eq_empty K)
  exact not_isFinalPolynomial_of_mem_lundgaardPoulsenGraphBasis hg hfin
/-- Over any field `K`, Bernd's conjecture is false. -/
theorem not_berndsConjecture (K : Type*) [Field K] : ¬ BerndsConjecture K :=
  fun h ↦ not_berndsConjectureFor_three_three K (h 3 3)
/-- Bernd's conjecture does not hold over all algebraically closed fields `K`. -/
theorem not_forall_isAlgClosed_berndsConjecture :
    ¬ ∀ (K : Type) [Field K] [IsAlgClosed K], BerndsConjecture K :=
  fun h ↦ not_berndsConjecture ℂ (h ℂ)
/-- Bernd's conjecture is false over `ℂ`. -/
theorem not_berndsConjecture_complex : ¬ BerndsConjecture ℂ := not_berndsConjecture ℂ
/-- Direct refutation over any field `K`: there exist a three-polynomial system `f` with empty
zero locus and the reduced Gröbner basis `G` of `finalGraphIdeal f` containing no final
polynomial for `f`. -/
theorem exists_isReducedGroebnerBasis_not_isFinalPolynomial (K : Type*) [Field K] :
    ∃ (f : Fin 3 → MvPolynomial (Fin 3) K) (G : Set (MvPolynomial (Fin 3 ⊕ Fin 3) K)),
      (MonomialOrder.lex.sumLex MonomialOrder.lex).IsReducedGroebnerBasis G (finalGraphIdeal f) ∧
      zeroLocus K (Ideal.span (Set.range f)) = ∅ ∧ ∀ g ∈ G, ¬ IsFinalPolynomial f g :=
  ⟨lundgaardPoulsenSystem K, Set.range (lundgaardPoulsenGraphBasis K),
    isReducedGroebnerBasis_lundgaardPoulsenGraphBasis K,
    zeroLocus_lundgaardPoulsenSystem_eq_empty K,
    fun _ hg ↦ not_isFinalPolynomial_of_mem_lundgaardPoulsenGraphBasis hg⟩
/-- Direct refutation over `ℂ`: there exist `f : Fin 3 → MvPolynomial (Fin 3) ℂ` and the reduced
Gröbner basis `G` of `finalGraphIdeal f` with empty zero locus and no final polynomial. -/
theorem exists_isReducedGroebnerBasis_not_isFinalPolynomial_complex :
    ∃ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (G : Set (MvPolynomial (Fin 3 ⊕ Fin 3) ℂ)),
      (MonomialOrder.lex.sumLex MonomialOrder.lex).IsReducedGroebnerBasis G (finalGraphIdeal f) ∧
      zeroLocus ℂ (Ideal.span (Set.range f)) = ∅ ∧ ∀ g ∈ G, ¬ IsFinalPolynomial f g :=
  exists_isReducedGroebnerBasis_not_isFinalPolynomial ℂ

end Refutation

/-! ### 6. Two-Variable Non-Reduced Gröbner Basis Counterexample (`n = 2, k = 2`) -/

section SimpleNonReducedCounterexample

/-- Two-polynomial system `f_0 = X 0 * X 1 + 1`, `f_1 = X 1` in `MvPolynomial (Fin 2) R` giving a
two-element non-reduced Gröbner basis counterexample to Bernd's conjecture at `n = 2, k = 2`. -/
noncomputable def simpleCounterexampleSystem (R : Type*) [CommSemiring R] :
    Fin 2 → MvPolynomial (Fin 2) R := ![X 0 * X 1 + 1, X 1]
/-- Definitional expansion of `simpleCounterexampleSystem`. -/
theorem simpleCounterexampleSystem_def (R : Type*) [CommSemiring R] :
    simpleCounterexampleSystem R = ![X 0 * X 1 + 1, X 1] := rfl
/-- First polynomial `X 0 * X 1 + 1` of `simpleCounterexampleSystem R`. -/
@[simp, grind =] theorem simpleCounterexampleSystem_zero (R : Type*) [CommSemiring R] :
    simpleCounterexampleSystem R 0 = X 0 * X 1 + 1 := rfl
/-- Second polynomial `X 1` of `simpleCounterexampleSystem R`. -/
@[simp, grind =] theorem simpleCounterexampleSystem_one (R : Type*) [CommSemiring R] :
    simpleCounterexampleSystem R 1 = X 1 := rfl
/-- Over any commutative ring `R`, `simpleCounterexampleSystem R` generates the unit ideal `⊤`. -/
@[simp] theorem span_simpleCounterexampleSystem_eq_top (R : Type*) [CommRing R] :
    Ideal.span (Set.range (simpleCounterexampleSystem R)) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  have h : 1 * simpleCounterexampleSystem R 0 - X 0 * simpleCounterexampleSystem R 1 = 1 := by
    simp only [simpleCounterexampleSystem_zero, simpleCounterexampleSystem_one]; ring
  rw [← h]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 0)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 1)))
/-- Over any field `K`, the common zero locus of `simpleCounterexampleSystem K` is empty. -/
theorem zeroLocus_simpleCounterexampleSystem_eq_empty (K : Type*) [Field K] :
    zeroLocus K (Ideal.span (Set.range (simpleCounterexampleSystem K))) = ∅ := by
  simp [span_simpleCounterexampleSystem_eq_top]
/-- Two-element family `h_0 = x_1 y_2 + x_2 - y_1 - y_2 + 1`, `h_1 = x_2 - y_2` in
`MvPolynomial (Fin 2 ⊕ Fin 2) R` forming a non-reduced Gröbner basis of
`finalGraphIdeal (simpleCounterexampleSystem R)` with coprime leading monomials. -/
noncomputable def simpleCounterexampleGraphBasis (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) R :=
  ![X (.inl 0) * X (.inr 1) + X (.inl 1) - X (.inr 0) - X (.inr 1) + 1, X (.inl 1) - X (.inr 1)]
/-- Definitional expansion of `simpleCounterexampleGraphBasis`. -/
theorem simpleCounterexampleGraphBasis_def (R : Type*) [CommRing R] :
    simpleCounterexampleGraphBasis R =
      ![X (.inl 0) * X (.inr 1) + X (.inl 1) - X (.inr 0) - X (.inr 1) + 1,
        X (.inl 1) - X (.inr 1)] := rfl
/-- First basis element `x_1 y_2 + x_2 - y_1 - y_2 + 1` of `simpleCounterexampleGraphBasis R`. -/
@[simp, grind =] theorem simpleCounterexampleGraphBasis_zero (R : Type*) [CommRing R] :
    simpleCounterexampleGraphBasis R 0 =
      X (.inl 0) * X (.inr 1) + X (.inl 1) - X (.inr 0) - X (.inr 1) + 1 := rfl
/-- Second basis element `x_2 - y_2` of `simpleCounterexampleGraphBasis R`. -/
@[simp, grind =] theorem simpleCounterexampleGraphBasis_one (R : Type*) [CommRing R] :
    simpleCounterexampleGraphBasis R 1 = X (.inl 1) - X (.inr 1) := rfl

/-- Over any commutative ring `R`, `simpleCounterexampleGraphBasis R` spans
`finalGraphIdeal (simpleCounterexampleSystem R)`. -/
theorem span_simpleCounterexampleGraphBasis_eq_finalGraphIdeal (R : Type*) [CommRing R] :
    Ideal.span (Set.range (simpleCounterexampleGraphBasis R)) =
      finalGraphIdeal (simpleCounterexampleSystem R) := by
  have hh (k : Fin 2) : simpleCounterexampleGraphBasis R k ∈
      Ideal.span (Set.range (simpleCounterexampleGraphBasis R)) :=
    Ideal.subset_span (Set.mem_range_self k)
  refine span_range_eq_finalGraphIdeal ?_ (forall_fin_two ?_ ?_)
  · refine forall_fin_two ?_ ?_ <;>
      · simp only [simpleCounterexampleGraphBasis_zero, simpleCounterexampleGraphBasis_one,
          map_add, map_sub, map_mul, map_one, finalEval_X_inl, finalEval_X_inr,
          simpleCounterexampleSystem_zero, simpleCounterexampleSystem_one]; ring
  · rw [show X (Sum.inr (0 : Fin 2)) - rename Sum.inl (simpleCounterexampleSystem R 0) =
        -simpleCounterexampleGraphBasis R 0 -
          (X (Sum.inl 0) - 1) * simpleCounterexampleGraphBasis R 1 by
      simp only [simpleCounterexampleSystem_zero, simpleCounterexampleGraphBasis_zero,
        simpleCounterexampleGraphBasis_one, map_add, map_mul, map_one, rename_X]; ring]
    exact sub_mem (neg_mem (hh 0)) (Ideal.mul_mem_left _ _ (hh 1))
  · rw [show X (Sum.inr (1 : Fin 2)) - rename Sum.inl (simpleCounterexampleSystem R 1) =
        -simpleCounterexampleGraphBasis R 1 by
      simp only [simpleCounterexampleSystem_one, simpleCounterexampleGraphBasis_one, rename_X]
      ring]; exact neg_mem (hh 1)

private noncomputable def scExp0 : Fin 5 → (Fin 2 ⊕ Fin 2 →₀ ℕ) :=
  ![Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 1) 1,
    Finsupp.single (.inl 1) 1, Finsupp.single (.inr 0) 1, Finsupp.single (.inr 1) 1, 0]
private noncomputable def scExp1 : Fin 2 → (Fin 2 ⊕ Fin 2 →₀ ℕ) :=
  ![Finsupp.single (.inl 1) 1, Finsupp.single (.inr 1) 1]

private lemma simpleCounterexampleGraphBasis_zero_spec {R : Type*} [CommRing R] [Nontrivial R] :
    HasLexSumLexSpec (simpleCounterexampleGraphBasis R 0) scExp0 := by
  refine hasLexSumLexSpec_of_monomial_sum scExp0 ![1, 1, -1, -1, 1] ?_ rfl
    (fun i ↦ by fin_cases i <;> simp [one_ne_zero]) (forall_fin_four ?_ ?_ ?_ ?_)
  · simp only [simpleCounterexampleGraphBasis_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, scExp0,
      Matrix.cons_val_zero, Matrix.cons_val_succ, X, monomial_mul_monomial, mul_one, map_neg,
      MvPolynomial.one_def]; ring
  · exact lex_sumLex_lt_of_inl 0 (by simp) (by simp [scExp0])
  · exact lex_sumLex_lt_of_inl 1 (fun k hk ↦ by fin_cases k <;> simp [scExp0] at hk ⊢)
      (by simp [scExp0])
  · exact lex_sumLex_lt_of_inr 0 (fun k ↦ by fin_cases k <;> simp [scExp0]) (by simp)
      (by simp [scExp0])
  · exact lex_sumLex_lt_of_inr 1 (fun k ↦ by fin_cases k <;> simp [scExp0])
      (fun k hk ↦ by fin_cases k <;> simp [scExp0] at hk ⊢) (by simp [scExp0])
private lemma simpleCounterexampleGraphBasis_one_spec {R : Type*} [CommRing R] [Nontrivial R] :
    HasLexSumLexSpec (simpleCounterexampleGraphBasis R 1) scExp1 := by
  refine hasLexSumLexSpec_of_monomial_sum scExp1 ![1, -1] ?_ rfl
    (fun i ↦ by fin_cases i <;> simp [one_ne_zero]) fun i ↦ ?_
  · simp only [simpleCounterexampleGraphBasis_one, Fin.sum_univ_succ, Fin.sum_univ_zero, scExp1,
      Matrix.cons_val_zero, Matrix.cons_val_succ, X, map_neg]; ring
  · fin_cases i; exact lex_sumLex_lt_of_inl 1
      (fun k hk ↦ by fin_cases k <;> simp [scExp1] at hk ⊢) (by simp [scExp1])

/-- Over any nontrivial commutative ring `R`, `Set.range (simpleCounterexampleGraphBasis R)` is a
Gröbner basis of `finalGraphIdeal (simpleCounterexampleSystem R)` by Buchberger's first criterion
(coprime leading monomials `x_1 y_2` and `x_2`). -/
theorem isGroebnerBasis_simpleCounterexampleGraphBasis (R : Type*) [CommRing R] [Nontrivial R] :
    (MonomialOrder.lex.sumLex MonomialOrder.lex).IsGroebnerBasis
      (Set.range (simpleCounterexampleGraphBasis R))
      (finalGraphIdeal (simpleCounterexampleSystem R)) := by
  set m : MonomialOrder (Fin 2 ⊕ Fin 2) := MonomialOrder.lex.sumLex MonomialOrder.lex
  rw [← span_simpleCounterexampleGraphBasis_eq_finalGraphIdeal R]
  refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support ?_ ?_
  · rintro _ ⟨i, rfl⟩ _
    have hmon := forall_fin_two (P := fun i ↦ m.Monic (simpleCounterexampleGraphBasis R i))
      simpleCounterexampleGraphBasis_zero_spec.2.2 simpleCounterexampleGraphBasis_one_spec.2.2 i
    rw [hmon.leadingCoeff_eq_one]; exact isUnit_one
  · have hsupp0 : (m.degree (simpleCounterexampleGraphBasis R 0)).support = {.inl 0, .inr 1} := by
      rw [simpleCounterexampleGraphBasis_zero_spec.2.1]; exact support_single_add_single (by decide)
    have hsupp1 : (m.degree (simpleCounterexampleGraphBasis R 1)).support = {.inl 1} := by
      rw [simpleCounterexampleGraphBasis_one_spec.2.1]
      exact support_single_of_ne_zero (Sum.inl 1 : Fin 2 ⊕ Fin 2) one_ne_zero
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg (simpleCounterexampleGraphBasis R) h)
    revert hij hne
    refine forall_fin_two (P := fun i ↦ ∀ j : Fin 2,
      simpleCounterexampleGraphBasis R i ≠ simpleCounterexampleGraphBasis R j → i ≠ j →
        Disjoint (m.degree (simpleCounterexampleGraphBasis R i)).support
          (m.degree (simpleCounterexampleGraphBasis R j)).support)
      (forall_fin_two (fun _ h ↦ absurd rfl h) (fun _ _ ↦ by rw [hsupp0, hsupp1]; decide))
      (forall_fin_two (fun _ _ ↦ by rw [hsupp1, hsupp0]; decide) (fun _ h ↦ absurd rfl h)) i j

/-- `Set.range (simpleCounterexampleGraphBasis R)` is not a reduced Gröbner basis because the tail
monomial `x_2` of `simpleCounterexampleGraphBasis R 0` is divisible by the leading monomial `x_2`
of `simpleCounterexampleGraphBasis R 1`. -/
theorem not_isReducedGroebnerBasis_simpleCounterexampleGraphBasis (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ (MonomialOrder.lex.sumLex MonomialOrder.lex).IsReducedGroebnerBasis
      (Set.range (simpleCounterexampleGraphBasis R))
      (finalGraphIdeal (simpleCounterexampleSystem R)) := by
  intro hred
  have hc : Finsupp.single (Sum.inl (1 : Fin 2)) 1 ∈
      (simpleCounterexampleGraphBasis R 0).support := by
    rw [simpleCounterexampleGraphBasis_zero_spec.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  have hne : simpleCounterexampleGraphBasis R 1 ≠ simpleCounterexampleGraphBasis R 0 := fun heq ↦ by
    have hd := congrArg
      (fun p ↦ ((MonomialOrder.lex.sumLex MonomialOrder.lex).degree p) (.inl 0)) heq
    rw [simpleCounterexampleGraphBasis_one_spec.2.1,
      simpleCounterexampleGraphBasis_zero_spec.2.1] at hd
    simp [scExp0, scExp1] at hd
  exact hred.not_degree_le (simpleCounterexampleGraphBasis R 0) (Set.mem_range_self 0)
    (Finsupp.single (.inl 1) 1) hc (simpleCounterexampleGraphBasis R 1) (Set.mem_range_self 1) hne
    (by rw [simpleCounterexampleGraphBasis_one_spec.2.1]; rfl)

/-- Specializing `y_1 = y_2 = 0` sends `Set.range (simpleCounterexampleGraphBasis R)` to
`{X 1 + 1, X 1}`. -/
theorem image_finalZeroEval_simpleCounterexampleGraphBasis (R : Type*) [CommRing R] :
    finalZeroEval '' Set.range (simpleCounterexampleGraphBasis R) = {X 1 + 1, X 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact forall_fin_two (P := fun i ↦ finalZeroEval (simpleCounterexampleGraphBasis R i) ∈ _)
      (by simp) (by simp) i
  · rintro p (rfl | rfl) <;>
      [exact ⟨_, Set.mem_range_self 0, by simp⟩; exact ⟨_, Set.mem_range_self 1, by simp⟩]

/-- No member of `Set.range (simpleCounterexampleGraphBasis R)` is a final polynomial for
`simpleCounterexampleSystem R` over a nontrivial commutative ring `R`. -/
theorem not_isFinalPolynomial_of_mem_simpleCounterexampleGraphBasis {R : Type*} [CommRing R]
    [Nontrivial R] {g : MvPolynomial (Fin 2 ⊕ Fin 2) R}
    (hg : g ∈ Set.range (simpleCounterexampleGraphBasis R)) :
    ¬ IsFinalPolynomial (simpleCounterexampleSystem R) g := by
  obtain ⟨i, rfl⟩ := hg; intro hfin; obtain ⟨c, -, hc⟩ := hfin.exists_finalZeroEval_eq_C
  revert hc
  exact forall_fin_two
    (P := fun i ↦ finalZeroEval (simpleCounterexampleGraphBasis R i) = C c → False)
    (by rw [show finalZeroEval (simpleCounterexampleGraphBasis R 0) = X 1 + 1 by simp]
        exact ne_C_of_aeval_ne 0 ![0, 1] (by simp) c)
    (by rw [show finalZeroEval (simpleCounterexampleGraphBasis R 1) = X 1 by simp]
        exact ne_C_of_aeval_ne 0 ![0, 1] (by simp) c) i

/-- Over any field `K`, Bernd's conjecture fails at dimensions `n = 2, k = 2` via a two-element
non-reduced Gröbner basis. -/
theorem not_berndsConjectureFor_two_two (K : Type*) [Field K] :
    ¬ BerndsConjectureFor K 2 2 := fun h ↦ by
  obtain ⟨g, hg, hfin⟩ := h (simpleCounterexampleSystem K)
    (Set.range (simpleCounterexampleGraphBasis K))
    (isGroebnerBasis_simpleCounterexampleGraphBasis K)
    (zeroLocus_simpleCounterexampleSystem_eq_empty K)
  exact not_isFinalPolynomial_of_mem_simpleCounterexampleGraphBasis hg hfin
/-- Over `ℂ`, Bernd's conjecture fails at dimensions `n = 2, k = 2`. -/
theorem not_berndsConjectureFor_two_two_complex : ¬ BerndsConjectureFor ℂ 2 2 :=
  not_berndsConjectureFor_two_two ℂ

end SimpleNonReducedCounterexample

end Papers.arxiv_2405_16217
