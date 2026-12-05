module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2412_11319.Defs

/-!
# Section 7 Open Problems and the Cantor-Set Accumulation Conjecture

This module formalizes the open questions and accumulation-point conjecture from Section 7 of
Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`): Questions 7.1–7.2 on bounded reset gaps and
fixed-parameter ratio finiteness, asymptotic density `1` on `ℤ²`, and Conjecture 7.4 on Cantor-set
accumulation in `OnePoint ℝ`.

## Main declarations

* `MetaFibBoundedGapsQuestion`: open question whether finiteness of `ratFuncRatioSet u ⊆ ℚ(a, b)`
  forces `resetSet u` to have bounded gaps.
* `MetaFibFiniteRatioQuestionFor`, `HasFullAsymptoticDensityIntPair`,
  `MetaFibFiniteRatioDensityQuestion`: fixed-parameter ratio-finiteness question and full
  asymptotic density on `ℤ²`.
* `MetaFibCantorAccumulationConjecture`,
  `infinite_accPtSetOnePoint_of_metaFibCantorAccumulationConjecture`: Cantor-set accumulation
  conjecture in `OnePoint ℝ` and its conditional infinitude consequence.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 7
  `\label{sec:comments}`, Questions 7.1–7.2 and Conjecture 7.4 (lines 621–652).
-/

public section

open scoped OnePoint

namespace Papers.arxiv_2412_11319

/-! ### 1. Open questions and the Cantor-set accumulation conjecture -/

/-- Open question whether finiteness of `ratFuncRatioSet u ⊆ ℚ(a, b)` forces `resetSet u` to have
bounded gaps. -/
def MetaFibBoundedGapsQuestion : Prop :=
  ∀ u : ℕ → Fin 2, (ratFuncRatioSet u).Finite → ∃ c : ℕ, 0 < c ∧ HasBoundedGaps (resetSet u) c

/-- Definitional unfolding of `MetaFibBoundedGapsQuestion`. -/
theorem metaFibBoundedGapsQuestion_def : MetaFibBoundedGapsQuestion =
    (∀ u : ℕ → Fin 2, (ratFuncRatioSet u).Finite →
      ∃ c : ℕ, 0 < c ∧ HasBoundedGaps (resetSet u) c) := by
  unfold MetaFibBoundedGapsQuestion; rfl

/-- Fixed-parameter open question at `(a, b) ∈ ℤ²`: whether finiteness of
`seqRatioSet (metaFib a b u)` together with infinitely many nonzero terms implies that `u` is
eventually periodic or `resetSet u` has bounded gaps. -/
def MetaFibFiniteRatioQuestionFor (a b : ℤ) : Prop :=
  ∀ u : ℕ → Fin 2,
    (seqRatioSet (metaFib a b u)).Finite →
    {n : ℕ | metaFib a b u n ≠ 0}.Infinite →
    (∃ m l : ℕ, 0 < l ∧ ∀ n ≥ m, u (n + l) = u n) ∨
      ∃ c : ℕ, 0 < c ∧ HasBoundedGaps (resetSet u) c

/-- Definitional unfolding of `MetaFibFiniteRatioQuestionFor`. -/
theorem metaFibFiniteRatioQuestionFor_def (a b : ℤ) : MetaFibFiniteRatioQuestionFor a b =
    (∀ u : ℕ → Fin 2, (seqRatioSet (metaFib a b u)).Finite →
      {n : ℕ | metaFib a b u n ≠ 0}.Infinite →
      (∃ m l : ℕ, 0 < l ∧ ∀ n ≥ m, u (n + l) = u n) ∨
        ∃ c : ℕ, 0 < c ∧ HasBoundedGaps (resetSet u) c) := by
  unfold MetaFibFiniteRatioQuestionFor; rfl

/-- Full asymptotic density (`= 1`) of `P : ℤ × ℤ → Prop` on expanding squares `[-B, B]²`. -/
def HasFullAsymptoticDensityIntPair (P : ℤ × ℤ → Prop) : Prop :=
  Filter.Tendsto
    (fun B : ℕ ↦
      ((((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) :
          Set (ℤ × ℤ)) ∩ {p | P p}).ncard : ℝ) / ((2 * (B : ℝ) + 1) ^ 2))
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `HasFullAsymptoticDensityIntPair`. -/
theorem hasFullAsymptoticDensityIntPair_def (P : ℤ × ℤ → Prop) :
    HasFullAsymptoticDensityIntPair P =
      Filter.Tendsto
        (fun B : ℕ ↦
          ((((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) :
              Set (ℤ × ℤ)) ∩ {p | P p}).ncard : ℝ) / ((2 * (B : ℝ) + 1) ^ 2))
        Filter.atTop (nhds 1) := by
  unfold HasFullAsymptoticDensityIntPair; rfl

/-- Equivalence of `HasFullAsymptoticDensityIntPair P` with `Finset.filter` cardinality. -/
theorem hasFullAsymptoticDensityIntPair_iff_filter (P : ℤ × ℤ → Prop) [DecidablePred P] :
    HasFullAsymptoticDensityIntPair P ↔
      Filter.Tendsto
        (fun B : ℕ ↦
          (((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).filter P).card : ℝ) /
            ((2 * (B : ℝ) + 1) ^ 2))
        Filter.atTop (nhds 1) := by
  rw [hasFullAsymptoticDensityIntPair_def]; congr! 3 with B
  rw [← Set.ncard_coe_finset]; congr 2; ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Set.mem_ofPred_eq]

private lemma card_box_intPair (B : ℕ) :
    ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).card : ℝ) = (2 * (B : ℝ) + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc, show (B : ℤ) + 1 - -(B : ℤ) = ↑(2 * B + 1) by omega,
    Int.toNat_natCast]
  push_cast; ring

/-- The identically true predicate on `ℤ × ℤ` has full asymptotic density. -/
theorem hasFullAsymptoticDensityIntPair_true :
    HasFullAsymptoticDensityIntPair (fun _ ↦ True) := by
  rw [hasFullAsymptoticDensityIntPair_iff_filter]
  simp only [Finset.filter_true, card_box_intPair]
  exact Filter.Tendsto.congr (fun B ↦ (div_self (by positivity)).symm) tendsto_const_nhds

/-- Monotonicity of `HasFullAsymptoticDensityIntPair` under pointwise implication. -/
theorem HasFullAsymptoticDensityIntPair.mono {P Q : ℤ × ℤ → Prop}
    (hP : HasFullAsymptoticDensityIntPair P) (himp : ∀ p, P p → Q p) :
    HasFullAsymptoticDensityIntPair Q := by
  rw [hasFullAsymptoticDensityIntPair_def] at hP ⊢
  let box : ℕ → Set (ℤ × ℤ) := fun B ↦
    ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hP tendsto_const_nhds (fun B ↦ ?_) (fun B ↦ ?_)
  · have hfin : (box B ∩ {p | Q p}).Finite := (Finset.finite_toSet _).subset Set.inter_subset_left
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (fun p hp ↦ ⟨hp.1, himp p hp.2⟩) hfin)) (by positivity)
  · have hle : ((box B ∩ {p | Q p}).ncard : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 2 :=
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left (Finset.finite_toSet _))).trans_eq
        (by rw [Set.ncard_coe_finset, card_box_intPair])
    exact (div_le_one (by positivity)).mpr hle

/-- Asymptotic-density version of `MetaFibFiniteRatioQuestionFor` on `ℤ × ℤ`. -/
def MetaFibFiniteRatioDensityQuestion : Prop :=
  HasFullAsymptoticDensityIntPair (fun p ↦ MetaFibFiniteRatioQuestionFor p.1 p.2)

/-- Definitional unfolding of `MetaFibFiniteRatioDensityQuestion`. -/
theorem metaFibFiniteRatioDensityQuestion_def : MetaFibFiniteRatioDensityQuestion =
    HasFullAsymptoticDensityIntPair (fun p ↦ MetaFibFiniteRatioQuestionFor p.1 p.2) := by
  unfold MetaFibFiniteRatioDensityQuestion; rfl

/-- Conjecture on the projective accumulation set of `realSeqRatioSet (metaFib a b u)` when `u` is
not eventually periodic, `resetSet u` is finite, and `(0, 1, 1, 1)` occurs infinitely often: for
almost all `(a, b) ∈ ℤ²`, the accumulation set in `OnePoint ℝ` is homeomorphic to `cantorSet ∪ F`
for some finite `F ⊆ ℝ`, or equals `Set.univ`. -/
def MetaFibCantorAccumulationConjecture : Prop :=
  ∀ u : ℕ → Fin 2,
    ¬ (∃ m l : ℕ, 0 < l ∧ ∀ n ≥ m, u (n + l) = u n) →
    (resetSet u).Finite →
    {n : ℕ | u n = 0 ∧ u (n + 1) = 1 ∧ u (n + 2) = 1 ∧ u (n + 3) = 1}.Infinite →
    HasFullAsymptoticDensityIntPair fun p ↦
      (∃ F : Set ℝ, F.Finite ∧
        Nonempty (↥(accPtSetOnePoint (realSeqRatioSet (metaFib p.1 p.2 u))) ≃ₜ
          ↥(cantorSet ∪ F))) ∨
      accPtSetOnePoint (realSeqRatioSet (metaFib p.1 p.2 u)) = Set.univ

/-- Definitional unfolding of `MetaFibCantorAccumulationConjecture`. -/
theorem metaFibCantorAccumulationConjecture_def : MetaFibCantorAccumulationConjecture =
    (∀ u : ℕ → Fin 2, ¬ (∃ m l : ℕ, 0 < l ∧ ∀ n ≥ m, u (n + l) = u n) →
      (resetSet u).Finite →
      {n : ℕ | u n = 0 ∧ u (n + 1) = 1 ∧ u (n + 2) = 1 ∧ u (n + 3) = 1}.Infinite →
      HasFullAsymptoticDensityIntPair fun p ↦
        (∃ F : Set ℝ, F.Finite ∧
          Nonempty (↥(accPtSetOnePoint (realSeqRatioSet (metaFib p.1 p.2 u))) ≃ₜ
            ↥(cantorSet ∪ F))) ∨
        accPtSetOnePoint (realSeqRatioSet (metaFib p.1 p.2 u)) = Set.univ) := by
  unfold MetaFibCantorAccumulationConjecture; rfl

private lemma infinite_cantorSet : cantorSet.Infinite := by
  have hmem : ∀ n : ℕ, (1 / 4 : ℝ) / (3 : ℝ) ^ n ∈ cantorSet := fun n ↦ by
    induction n with
    | zero => simpa using quarter_mem_cantorSet
    | succ m ih => rw [cantorSet_eq_union_halves]; exact Or.inl ⟨_, ih, by ring⟩
  have hanti : StrictAnti (fun n : ℕ ↦ (1 / 4 : ℝ) / (3 : ℝ) ^ n) :=
    strictAnti_nat_of_succ_lt fun n ↦
      (by ring : (1 / 4 : ℝ) / (3 : ℝ) ^ (n + 1) = ((1 / 4 : ℝ) / (3 : ℝ) ^ n) / 3).trans_lt
        (div_lt_self (by positivity) (by norm_num))
  exact Set.infinite_of_injective_forall_mem hanti.injective hmem

/-- Conditional consequence of `MetaFibCantorAccumulationConjecture`: under its hypotheses on `u`,
almost all `(a, b) ∈ ℤ²` yield infinitely many projective accumulation points in `OnePoint ℝ`. -/
theorem infinite_accPtSetOnePoint_of_metaFibCantorAccumulationConjecture
    (hconj : MetaFibCantorAccumulationConjecture) {u : ℕ → Fin 2}
    (hper : ¬ ∃ m l : ℕ, 0 < l ∧ ∀ n ≥ m, u (n + l) = u n)
    (hfin : (resetSet u).Finite)
    (h0111 : {n : ℕ | u n = 0 ∧ u (n + 1) = 1 ∧ u (n + 2) = 1 ∧ u (n + 3) = 1}.Infinite) :
    HasFullAsymptoticDensityIntPair fun p ↦
      (accPtSetOnePoint (realSeqRatioSet (metaFib p.1 p.2 u))).Infinite := by
  refine (hconj u hper hfin h0111).mono fun p hp ↦ ?_
  rcases hp with ⟨F, _, ⟨e⟩⟩ | huniv
  · have : Infinite ↥(cantorSet ∪ F) := (infinite_cantorSet.mono Set.subset_union_left).to_subtype
    exact Set.infinite_coe_iff.mp (Infinite.of_injective e.symm e.symm.injective)
  · rw [huniv]
    exact Set.infinite_univ_iff.mpr
      (Infinite.of_injective ((↑) : ℝ → OnePoint ℝ) OnePoint.coe_injective)

end Papers.arxiv_2412_11319
