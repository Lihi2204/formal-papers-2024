module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08247.RandomnessHierarchy
public import TauCeti.Computability.RecursiveIn

import Mathlib.Topology.Algebra.InfiniteSum.Real
import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import TauCeti.Computability.SingleOracle.Code

/-!
# Leftmost Paths in Effective Closed Sets and Left-C.E. $1$-Random Sequences

Generic construction of the leftmost path avoiding a monotone effective sequence of finite
binary cylinder covers `L : ℕ → List (List Bool)` of measure `< 1`, establishing left-c.e. and
limit-computable approximations relative to an oracle `O`, together with Chaitin's left-c.e.
$1$-random witness (`exists_isMartinLofRandom_and_isLeftCESeq`) for Ang Li, *Introenumerability,
Autoreducibility, and Randomness* (`arXiv:2402.08247v1`).

## Main declarations

- `diagStageList`, `diagStageList_def`, `diagStageList_mono`, `biUnion_diagStageList`,
  `computable_diagStageList`, `computableIn_diagStageList`: diagonal stage flattening of
  two-parameter finite cylinder covers.
- `exists_not_mem_iUnion_and_isLeftCEIn`: leftmost path avoiding an `O`-computable monotone
  open cover of fair-coin measure `< 1`.
- `not_eventually_true_of_isMartinLofRandom`: Martin-Löf random sequences are not eventually `true`.
- `exists_isMartinLofRandom_and_isLeftCESeq`: existence of a left-c.e. $1$-random sequence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`), Section 3,
Theorem 3.2 (lines 237–246).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable TauCeti.Oracle.Single
open PiNat (wordCylinder isOpen_wordCylinder mem_wordCylinder_iff)
open MeasureTheory (measure_mono)

/-! ### Helper combinators -/
section Helpers
variable {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
private abbrev pGetD : Primrec₂ (Option.getD : Option α → α → α) := Primrec.option_getD
private abbrev cFst : Computable (Prod.fst : α × β → α) := Computable.fst
private abbrev cSnd : Computable (Prod.snd : α × β → β) := Computable.snd
private abbrev cUnp : Computable Nat.unpair := Primrec.unpair.to_comp
private abbrev cAdd : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
private abbrev cSucc : Computable Nat.succ := Primrec.succ.to_comp
private abbrev cEq [DecidableEq α] : Computable₂ (fun a b : α ↦ decide (a = b)) :=
  Primrec.eq.decide.to_comp
private abbrev ciFst : ComputableIn O (Prod.fst : α × β → α) := ComputableIn.fst
private abbrev ciSnd : ComputableIn O (Prod.snd : α × β → β) := ComputableIn.snd
end Helpers

private lemma computableIn_of_eq {O : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : ComputableIn O f) (h : ∀ a, f a = g a) : ComputableIn O g :=
  hf.of_eq fun a ↦ congrArg Part.some (h a)

private lemma computableIn_range_flatMap {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {g : α × ℕ → List β} (hg : ComputableIn O g) :
    ComputableIn O (fun q : α × ℕ ↦ (List.range q.2).flatMap fun k ↦ g (q.1, k)) := by
  refine computableIn_of_eq (Primrec.list_flatten.to_comp.computableIn.comp
    (ComputableIn₂.list_range_map (f := fun a k ↦ g (a, k)) hg)) fun q ↦ ?_
  generalize q.2 = n; induction n with | zero => simp | succ n ih =>
    simp [List.range_succ, List.flatMap_append, ih]

private lemma computable_range_flatMap {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α × ℕ → List β} (hg : Computable g) :
    Computable (fun q : α × ℕ ↦ (List.range q.2).flatMap fun k ↦ g (q.1, k)) :=
  (computableIn_range_flatMap (O := {fun _ : ℕ ↦ (Part.none : Part ℕ)})
    hg.computableIn).partrec_of_const

private lemma summable_cantorRealVal (X : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if X i then (1 / 2 : ℝ) ^ (i + 1) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> norm_num)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1))

/-! ### Leftmost path in a $\Pi^0_1(O)$ tree -/

section LeftmostPath

private def leftmostWord (M : List (List Bool)) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let τ := leftmostWord M k
    if cylinderDiffList (τ ++ [false]) M = [] then τ ++ [true] else τ ++ [false]

private lemma length_leftmostWord (M : List (List Bool)) (k : ℕ) :
    (leftmostWord M k).length = k := by
  induction k with | zero => rfl | succ k ih => simp only [leftmostWord]; split_ifs <;> simp [ih]

private lemma take_leftmostWord (M : List (List Bool)) {k n : ℕ} (hkn : k ≤ n) :
    (leftmostWord M n).take k = leftmostWord M k := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  induction d with | zero => simp [length_leftmostWord] | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 by omega]; simp only [leftmostWord]; split_ifs <;>
      rw [List.take_append_of_le_length (by rw [length_leftmostWord]; omega), ih (by omega)]

private lemma computable_leftmostWord : Computable₂ leftmostWord := by
  have hcur : Computable (fun q : (List (List Bool) × ℕ) × (ℕ × List Bool) ↦ q.2.2) :=
    cSnd.comp cSnd
  have hp0 := Primrec.list_append.to_comp.comp hcur (Computable.const [false])
  have hp1 := Primrec.list_append.to_comp.comp hcur (Computable.const [true])
  refine (Computable.nat_rec cSnd (Computable.const ([] : List Bool))
    (Computable.cond (cEq.comp ((Primrec.to_comp primrec_cylinderDiffList).comp
      (hp0.pair (cFst.comp cFst))) (Computable.const ([] : List (List Bool))))
      hp1 hp0).to₂).of_eq fun ⟨M, k⟩ ↦ ?_
  induction k with | zero => simp only [Nat.rec_zero, leftmostWord] | succ k ih =>
    simp only [leftmostWord, Bool.cond_eq_ite, decide_eq_true_eq] at ih ⊢; rw [ih]

private lemma cylinderDiffList_eq_nil_iff {τ : List Bool} {M : List (List Bool)} :
    cylinderDiffList τ M = [] ↔ wordCylinder τ ⊆ ⋃ σ ∈ M, wordCylinder σ := by
  refine ⟨fun hnil X hX ↦ by_contra fun hnotM ↦ ?_, fun hsub ↦ by_contra fun hne ↦ ?_⟩
  · have hd : X ∈ wordCylinder τ \ (⋃ σ ∈ M, wordCylinder σ) := ⟨hX, hnotM⟩
    rw [wordCylinder_diff_biUnion_eq_cylinderDiffList, hnil] at hd; simp at hd
  · obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil _ hne
    have hd : (fun i ↦ ρ[i]?.getD false) ∈ ⋃ σ ∈ cylinderDiffList τ M, wordCylinder σ :=
      Set.mem_iUnion₂.mpr
        ⟨ρ, hρ, mem_wordCylinder_iff.mpr fun i hi ↦ by simp [List.getElem?_eq_getElem hi]⟩
    rw [← wordCylinder_diff_biUnion_eq_cylinderDiffList] at hd; exact hd.2 (hsub hd.1)

private lemma leftmostWord_mono_lex {M₁ M₂ : List (List Bool)}
    (hsub : (⋃ σ ∈ M₁, wordCylinder σ) ⊆ ⋃ σ ∈ M₂, wordCylinder σ)
    (hne : ¬ (Set.univ ⊆ ⋃ σ ∈ M₂, wordCylinder σ)) (s : ℕ) :
    leftmostWord M₁ s = leftmostWord M₂ s ∨
      ∃ i < s, (leftmostWord M₁ s).take i = (leftmostWord M₂ s).take i ∧
        (leftmostWord M₁ s)[i]? = some false ∧ (leftmostWord M₂ s)[i]? = some true := by
  have hnotcov : ∀ M : List (List Bool), ¬ (Set.univ ⊆ ⋃ σ ∈ M, wordCylinder σ) →
      ∀ k : ℕ, ¬ (wordCylinder (leftmostWord M k) ⊆ ⋃ σ ∈ M, wordCylinder σ) := fun M hM k ↦ by
    induction k with | zero => simpa [leftmostWord] using hM | succ k ih =>
      simp only [leftmostWord]; split_ifs with h0
      · exact fun h1 ↦ ih (wordCylinder_eq_union_children _ ▸
          Set.union_subset (cylinderDiffList_eq_nil_iff.mp h0) h1)
      · exact fun h0' ↦ h0 (cylinderDiffList_eq_nil_iff.mpr h0')
  have hne₁ : ¬ (Set.univ ⊆ ⋃ σ ∈ M₁, wordCylinder σ) := fun h ↦ hne (h.trans hsub)
  induction s with | zero => exact Or.inl rfl | succ s ih =>
    rcases ih with heq | ⟨i, his, htake, hbi1, hbi2⟩
    · simp only [leftmostWord, heq]
      by_cases h0 : cylinderDiffList (leftmostWord M₂ s ++ [false]) M₁ = []
      · simp [h0, cylinderDiffList_eq_nil_iff.mpr ((cylinderDiffList_eq_nil_iff.mp h0).trans hsub)]
      · by_cases h0' : cylinderDiffList (leftmostWord M₂ s ++ [false]) M₂ = []
        · exact Or.inr ⟨s, Nat.lt_succ_self s,
            by simp [h0, h0', List.take_left', length_leftmostWord],
            by simp [h0, length_leftmostWord], by simp [h0', length_leftmostWord]⟩
        · simp [h0, h0']
    · refine Or.inr ⟨i, Nat.lt_succ_of_lt his, ?_, ?_, ?_⟩
      · simp only [leftmostWord]; split_ifs <;>
          rw [List.take_append_of_le_length (by rw [length_leftmostWord]; omega),
            List.take_append_of_le_length (by rw [length_leftmostWord]; omega), htake]
      · simp only [leftmostWord]; split_ifs <;>
          rw [List.getElem?_append_left (by rw [length_leftmostWord]; omega), hbi1]
      · simp only [leftmostWord]; split_ifs <;>
          rw [List.getElem?_append_left (by rw [length_leftmostWord]; omega), hbi2]

private def prefixRatVal (σ : List Bool) : ℚ :=
  ∑ i ∈ Finset.range σ.length, if σ[i]?.getD false then (1 / 2 : ℚ) ^ (i + 1) else 0

private lemma sum_Ico_bit_le (σ : List Bool) (k d : ℕ) :
    (∑ i ∈ Finset.Ico k (k + d), if σ[i]?.getD false then (1 / 2 : ℚ) ^ (i + 1) else 0) ≤
      (1 / 2 : ℚ) ^ k - (1 / 2 : ℚ) ^ (k + d) := by
  induction d with | zero => simp | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hh : (1 / 2 : ℚ) ^ (k + d + 1) + (1 / 2 : ℚ) ^ (k + d + 1) = (1 / 2 : ℚ) ^ (k + d) := by
      rw [pow_succ]; ring
    cases σ[k + d]?.getD false <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linarith [show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k + d + 1) by positivity]

private lemma prefixRatVal_take_eq (σ : List Bool) {k : ℕ} (hk : k ≤ σ.length) :
    prefixRatVal σ = prefixRatVal (σ.take k) +
      ∑ i ∈ Finset.Ico k σ.length, if σ[i]?.getD false then (1 / 2 : ℚ) ^ (i + 1) else 0 := by
  rw [prefixRatVal, prefixRatVal, List.length_take_of_le hk, ← Finset.sum_range_add_sum_Ico _ hk]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
    rw [List.getElem?_take_of_lt (Finset.mem_range.mp hi)]

private lemma prefixRatVal_take_le (σ : List Bool) {k : ℕ} (hk : k ≤ σ.length) :
    prefixRatVal (σ.take k) ≤ prefixRatVal σ :=
  (prefixRatVal_take_eq σ hk).symm ▸
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

private lemma prefixRatVal_le_take_add (σ : List Bool) {k : ℕ} (hk : k ≤ σ.length) :
    (prefixRatVal σ : ℝ) ≤ (prefixRatVal (σ.take k) : ℝ) + (1 / 2 : ℝ) ^ k := by
  have htail := sum_Ico_bit_le σ k (σ.length - k); rw [Nat.add_sub_of_le hk] at htail
  have hq : prefixRatVal σ ≤ prefixRatVal (σ.take k) + (1 / 2 : ℚ) ^ k := by
    rw [prefixRatVal_take_eq σ hk]; linarith [show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ σ.length by positivity]
  exact (Rat.cast_le (K := ℝ).mpr hq).trans (by push_cast; rfl)

private lemma prefixRatVal_le_of_lex {σ τ : List Bool} (hlen : σ.length = τ.length)
    (hlex : σ = τ ∨ ∃ i < σ.length, σ.take i = τ.take i ∧ σ[i]? = some false ∧ τ[i]? = some true) :
    prefixRatVal σ ≤ prefixRatVal τ := by
  rcases hlex with rfl | ⟨i, hi, htake, hbi1, hbi2⟩
  · exact le_rfl
  · rw [prefixRatVal, prefixRatVal, ← hlen]
    have hsplit : ∀ w : List Bool, (∑ x ∈ Finset.range σ.length,
        if w[x]?.getD false then (1 / 2 : ℚ) ^ (x + 1) else 0) =
        (∑ x ∈ Finset.range i, if w[x]?.getD false then (1 / 2 : ℚ) ^ (x + 1) else 0) +
          (if w[i]?.getD false then (1 / 2 : ℚ) ^ (i + 1) else 0) +
          ∑ x ∈ Finset.Ico (i + 1) σ.length,
            if w[x]?.getD false then (1 / 2 : ℚ) ^ (x + 1) else 0 := fun w ↦ by
      rw [← Finset.sum_range_add_sum_Ico _ hi.le, Finset.sum_eq_sum_Ico_succ_bot hi]; ring
    rw [hsplit σ, hsplit τ]
    have hpre : (∑ x ∈ Finset.range i, if σ[x]?.getD false then (1 / 2 : ℚ) ^ (x + 1) else 0) =
        ∑ x ∈ Finset.range i, if τ[x]?.getD false then (1 / 2 : ℚ) ^ (x + 1) else 0 :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx
        conv_lhs => rw [← List.getElem?_take_of_lt hx', htake]; rw [List.getElem?_take_of_lt hx']
    have htail1 := sum_Ico_bit_le σ (i + 1) (σ.length - (i + 1))
    rw [Nat.add_sub_of_le (by omega)] at htail1
    have htail2 : 0 ≤ ∑ x ∈ Finset.Ico (i + 1) σ.length,
        if τ[x]?.getD false then (1 / 2 : ℚ) ^ (x + 1) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    simp only [hbi1, hbi2, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
    linarith [show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ σ.length by positivity]

private noncomputable def leftmostPath (U : Set (ℕ → Bool)) : ℕ → Bool
  | n => by classical exact decide (wordCylinder
      (List.ofFn (fun i : Fin n ↦ leftmostPath U i) ++ [false]) ⊆ U)

private lemma prefixWord_leftmostPath (U : Set (ℕ → Bool)) (n : ℕ) :
    prefixWord (leftmostPath U) n = List.ofFn (fun i : Fin n ↦ leftmostPath U i) :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [getElem_prefixWord]

private lemma leftmostPath_succ_step (U : Set (ℕ → Bool)) (n : ℕ) :
    leftmostPath U n = by classical
      exact decide (wordCylinder (prefixWord (leftmostPath U) n ++ [false]) ⊆ U) := by
  rw [prefixWord_leftmostPath]; conv_lhs => rw [leftmostPath]

/-- Leftmost path avoiding a monotone `O`-computable sequence of finite cylinder covers `L s`
whose union has fair-coin measure strictly less than `1` (provided no avoiding path is eventually
all `true`), yielding both `IsLeftCEIn O X` and an `O`-computable limit approximation. -/
theorem exists_not_mem_iUnion_and_isLeftCEIn {O : ℕ →. ℕ}
    {L : ℕ → List (List Bool)} (hLcomp : ComputableIn {O} L)
    (hLmono : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → ∀ σ ∈ L s₁, σ ∈ L s₂)
    (hUmeas : fairCoinMeasure (⋃ s : ℕ, ⋃ σ ∈ L s, wordCylinder σ) < 1)
    (hnotall1 : ∀ X : ℕ → Bool,
      X ∉ (⋃ s : ℕ, ⋃ σ ∈ L s, wordCylinder σ) → ∀ k : ℕ, ∃ m ≥ k, X m = false) :
    ∃ X : ℕ → Bool, X ∉ (⋃ s : ℕ, ⋃ σ ∈ L s, wordCylinder σ) ∧ IsLeftCEIn O X ∧
      (∃ f : ℕ → ℕ → Bool, ComputableIn₂ {O} f ∧ ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n) := by
  classical
  let U : Set (ℕ → Bool) := ⋃ s : ℕ, ⋃ σ ∈ L s, wordCylinder σ; let X : ℕ → Bool := leftmostPath U
  have hUopen : IsOpen U :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder σ
  have hnotcov : ¬ (Set.univ ⊆ U) := fun h ↦
    not_lt_of_ge (fairCoinMeasure_univ ▸ measure_mono (μ := fairCoinMeasure) h) hUmeas
  have hinv : ∀ n : ℕ, ¬ (wordCylinder (prefixWord X n) ⊆ U) := fun n ↦ by
    induction n with | zero => simpa [prefixWord_zero] using hnotcov | succ n ih =>
      rw [prefixWord_succ]
      change ¬ (wordCylinder (prefixWord (leftmostPath U) n ++ [leftmostPath U n]) ⊆ U)
      rw [leftmostPath_succ_step]
      by_cases h0 : wordCylinder (prefixWord (leftmostPath U) n ++ [false]) ⊆ U
      · simp only [h0, decide_true]
        exact fun h1 ↦ ih (wordCylinder_eq_union_children _ ▸ Set.union_subset h0 h1)
      · simp only [h0, decide_false, not_false_eq_true]
  have hXU : X ∉ U := fun hmem ↦ let ⟨n, hn⟩ := exists_prefixWord_wordCylinder_subset hUopen hmem
    hinv n hn
  let b : ℕ → ℕ → Bool := fun s i ↦ (leftmostWord (L s) s)[i]?.getD false
  have hbcomp : ComputableIn₂ {O} b := pGetD.to_comp.computableIn.comp
    ((Primrec.list_getElem?.to_comp.computableIn.comp
      ((computable_leftmostWord.computableIn.comp ((hLcomp.comp ciFst).pair ciFst)).pair
        ciSnd)).pair
      (ComputableIn.const false))
  have hrat_eq : ∀ s : ℕ, dyadicRatApprox b s = prefixRatVal (leftmostWord (L s) s) := fun s ↦ by
    simp [dyadicRatApprox_def, prefixRatVal, b, length_leftmostWord]
  have hsub_stage : ∀ s : ℕ, (⋃ σ ∈ L s, wordCylinder σ) ⊆ U :=
    fun s _ h ↦ Set.mem_iUnion.mpr ⟨s, h⟩
  have hmono_b : Monotone (dyadicRatApprox b) := fun s₁ s₂ hle ↦ by
    rw [hrat_eq s₁, hrat_eq s₂, ← take_leftmostWord (L s₁) hle]
    have hlex : leftmostWord (L s₁) s₂ = leftmostWord (L s₂) s₂ ∨
        ∃ i < (leftmostWord (L s₁) s₂).length,
          (leftmostWord (L s₁) s₂).take i = (leftmostWord (L s₂) s₂).take i ∧
          (leftmostWord (L s₁) s₂)[i]? = some false ∧
          (leftmostWord (L s₂) s₂)[i]? = some true :=
      (leftmostWord_mono_lex
        (Set.iUnion₂_mono' fun σ hσ ↦ ⟨σ, hLmono s₁ s₂ hle σ hσ, subset_rfl⟩)
        (fun h ↦ hnotcov (h.trans (hsub_stage s₂))) s₂).imp_right
        fun ⟨i, hi, rest⟩ ↦ ⟨i, by rw [length_leftmostWord]; exact hi, rest⟩
    exact (prefixRatVal_take_le _ (by rw [length_leftmostWord]; exact hle)).trans
      (prefixRatVal_le_of_lex
        ((length_leftmostWord (L s₁) s₂).trans (length_leftmostWord (L s₂) s₂).symm) hlex)
  have hstab : ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, leftmostWord (L s) n = prefixWord (leftmostPath U) n :=
    fun n ↦ by induction n with
    | zero => exact ⟨0, fun _ _ ↦ by simp [leftmostWord, prefixWord_zero]⟩
    | succ n ih =>
      obtain ⟨s₁, hs₁⟩ := ih; rw [prefixWord_succ, leftmostPath_succ_step]
      by_cases h0 : wordCylinder (prefixWord (leftmostPath U) n ++ [false]) ⊆ U
      · simp only [h0, decide_true]
        obtain ⟨t, ht⟩ := (isCompact_wordCylinder _).elim_finite_subcover
          (fun s : ℕ ↦ ⋃ σ ∈ L s, wordCylinder σ)
          (fun _ ↦ isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder σ) h0
        refine ⟨max s₁ (t.sup id), fun s hs ↦ ?_⟩
        have hsub_s : wordCylinder (prefixWord (leftmostPath U) n ++ [false]) ⊆
            ⋃ σ ∈ L s, wordCylinder σ := fun Y hY ↦ by
          rcases Set.mem_iUnion₂.mp (ht hY) with ⟨k, hkt, hYk⟩
          rcases Set.mem_iUnion₂.mp hYk with ⟨σ, hσk, hYσ⟩
          exact Set.mem_iUnion₂.mpr ⟨σ, hLmono k s (le_trans (Finset.le_sup (f := id) hkt)
            (le_trans (le_max_right _ _) hs)) σ hσk, hYσ⟩
        simp only [leftmostWord, hs₁ s (le_trans (le_max_left _ _) hs),
          cylinderDiffList_eq_nil_iff.mpr hsub_s, ↓reduceIte]
      · simp only [h0, decide_false]; refine ⟨s₁, fun s hs ↦ ?_⟩
        have hnot_s : ¬ (wordCylinder (prefixWord (leftmostPath U) n ++ [false]) ⊆
            ⋃ σ ∈ L s, wordCylinder σ) := fun h ↦ h0 (h.trans (hsub_stage s))
        simp only [leftmostWord, hs₁ s hs, cylinderDiffList_eq_nil_iff.not.mpr hnot_s, ↓reduceIte]
  have htake_stab : ∀ N : ℕ, ∃ s₀ ≥ N, ∀ s ≥ s₀, (leftmostWord (L s) s).take N = prefixWord X N :=
    fun N ↦ let ⟨s₀, hs₀⟩ := hstab N; ⟨max N s₀, le_max_left _ _, fun s hs ↦
      (take_leftmostWord (L s) (le_trans (le_max_left _ _) hs)).trans
        (hs₀ s (le_trans (le_max_right _ _) hs))⟩
  have hpre_real : ∀ N : ℕ, (prefixRatVal (prefixWord X N) : ℝ) =
      ∑ i ∈ Finset.range N, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := fun N ↦ by
    simp only [prefixRatVal, length_prefixWord, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [List.getElem?_eq_getElem (by simp [Finset.mem_range.mp hi]), getElem_prefixWord,
      Option.getD_some]; cases X i <;> norm_num
  have hble : ∀ s : ℕ, (dyadicRatApprox b s : ℝ) ≤ cantorRealVal X := fun s ↦ by
    have hlim_ub : Filter.Tendsto
        (fun N : ℕ ↦ (prefixRatVal (prefixWord X N) : ℝ) + (1 / 2 : ℝ) ^ N)
        Filter.atTop (nhds (cantorRealVal X)) := by
      simpa [hpre_real, cantorRealVal_def] using
        (summable_cantorRealVal X).tendsto_sum_tsum_nat.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    refine ge_of_tendsto' hlim_ub fun N ↦ ?_
    let M := max s N; obtain ⟨u, huM, htu⟩ := htake_stab M
    have h1 : (dyadicRatApprox b s : ℝ) ≤ (dyadicRatApprox b u : ℝ) :=
      Rat.cast_le.mpr (hmono_b ((le_max_left s N).trans huM))
    have hsplit := prefixRatVal_le_take_add (leftmostWord (L u) u) (k := M)
      (by rw [length_leftmostWord]; exact huM)
    rw [← hrat_eq u, htu u le_rfl] at hsplit
    have htakeN : (prefixWord X M).take N = prefixWord X N :=
      List.ext_getElem (by simp [M]) fun i hi _ ↦ by
        simp [getElem_prefixWord, List.getElem_take]
    have hMNq : prefixRatVal (prefixWord X M) + (1 / 2 : ℚ) ^ M ≤
        prefixRatVal (prefixWord X N) + (1 / 2 : ℚ) ^ N := by
      have hsp := prefixRatVal_take_eq (prefixWord X M) (k := N)
        (by rw [length_prefixWord]; exact le_max_right s N)
      rw [htakeN, length_prefixWord] at hsp
      have hIco := sum_Ico_bit_le (prefixWord X M) N (M - N)
      rw [Nat.add_sub_of_le (le_max_right s N)] at hIco
      linarith
    have hMN : (prefixRatVal (prefixWord X M) : ℝ) + (1 / 2 : ℝ) ^ M ≤
        (prefixRatVal (prefixWord X N) : ℝ) + (1 / 2 : ℝ) ^ N := by
      simpa using Rat.cast_le (K := ℝ).mpr hMNq
    exact h1.trans (hsplit.trans hMN)
  have ht : Filter.Tendsto (fun s : ℕ ↦ (dyadicRatApprox b s : ℝ)) Filter.atTop
      (nhds (cantorRealVal X)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := ((summable_cantorRealVal X).tendsto_sum_tsum_nat.eventually
      (lt_mem_nhds (sub_lt_self _ hε))).exists
    obtain ⟨s₀, hs₀N, hts₀⟩ := htake_stab N; refine ⟨s₀, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hble s)), neg_sub]
    have h1 : (prefixRatVal (prefixWord X N) : ℝ) ≤ (dyadicRatApprox b s : ℝ) := by
      rw [hrat_eq s, ← hts₀ s hs]
      exact Rat.cast_le.mpr (prefixRatVal_take_le _ (by rw [length_leftmostWord]; omega))
    rw [hpre_real] at h1; rw [cantorRealVal_def]; exact sub_lt_comm.mp (lt_of_lt_of_le hN h1)
  have hb_lim : ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, b s n = X n := fun n ↦ by
    obtain ⟨s₀, _, hts₀⟩ := htake_stab (n + 1); refine ⟨s₀, fun s hs ↦ ?_⟩
    dsimp only [b]; rw [← List.getElem?_take_of_lt (Nat.lt_succ_self n), hts₀ s hs,
      List.getElem?_eq_getElem (by simp : n < (prefixWord X (n + 1)).length),
      getElem_prefixWord, Option.getD_some]
  exact ⟨X, hXU, ⟨hnotall1 X hXU, b, hbcomp, hmono_b, hble, ht⟩, b, hbcomp, hb_lim⟩

/-- Every Martin-Löf random sequence has infinitely many `false` coordinates. -/
theorem not_eventually_true_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) (k : ℕ) : ∃ m ≥ k, X m = false := by
  by_contra hnot; push Not at hnot
  have h1 : ∀ m ≥ k, X m = true := fun m hm ↦ by cases h : X m <;> simp_all
  let l : List Bool := (List.range k).map X; have hXeq : X = fun m ↦ l[m]?.getD true := by
    ext m; by_cases hm : m < k
    · simp [l, hm]
    · rw [List.getElem?_eq_none (by simp [l]; omega), Option.getD_none, h1 m (by omega)]
  exact not_isMartinLofRandom_of_computable (hXeq ▸ (pGetD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp (Computable.const l) Computable.id)
    (Computable.const true))) hX

/-- Diagonal flattening of a two-parameter finite stage family `f : ℕ → ℕ → List (List Bool)`. -/
@[expose] def diagStageList (f : ℕ → ℕ → List (List Bool)) (s : ℕ) : List (List Bool) :=
  (List.range (s + 1)).flatMap fun p ↦ f (Nat.unpair p).1 (Nat.unpair p).2

/-- Definitional unfolding of `diagStageList`. -/
theorem diagStageList_def (f : ℕ → ℕ → List (List Bool)) (s : ℕ) :
    diagStageList f s = (List.range (s + 1)).flatMap fun p ↦ f (Nat.unpair p).1 (Nat.unpair p).2 :=
  rfl

/-- `diagStageList f` is monotone in stage `s`. -/
theorem diagStageList_mono (f : ℕ → ℕ → List (List Bool)) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    ∀ σ ∈ diagStageList f s₁, σ ∈ diagStageList f s₂ := fun σ hσ ↦ by
  simp only [diagStageList, List.mem_flatMap, List.mem_range] at hσ ⊢
  rcases hσ with ⟨p, hp, hσp⟩; exact ⟨p, by omega, hσp⟩

/-- The union of cylinder covers over `diagStageList f` equals the double union over `f`. -/
theorem biUnion_diagStageList (f : ℕ → ℕ → List (List Bool)) :
    (⋃ s : ℕ, ⋃ σ ∈ diagStageList f s, wordCylinder σ) =
      ⋃ e : ℕ, ⋃ M : ℕ, ⋃ σ ∈ f e M, wordCylinder σ := by
  ext X; simp only [diagStageList, List.mem_flatMap, List.mem_range, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨s, σ, ⟨p, _, hσ⟩, hXσ⟩ ↦ ⟨(Nat.unpair p).1, (Nat.unpair p).2, σ, hσ, hXσ⟩,
    fun ⟨e, M, σ, hσ, hXσ⟩ ↦ ⟨Nat.pair e M, σ, ⟨Nat.pair e M, Nat.lt_succ_self _, by simpa⟩, hXσ⟩⟩

/-- `diagStageList f` is `O`-computable whenever `f` is `O`-computable. -/
theorem computableIn_diagStageList {O : ℕ →. ℕ} {f : ℕ → ℕ → List (List Bool)}
    (hf : ComputableIn {O} (fun q : ℕ × ℕ ↦ f q.1 q.2)) :
    ComputableIn {O} (diagStageList f) := by
  have hflat := computableIn_range_flatMap (hf.comp
    (((cFst (α := ℕ) (β := ℕ)).computableIn.comp
      (cUnp.computableIn.comp (ciSnd (α := Unit) (β := ℕ)))).pair
      ((cSnd (α := ℕ) (β := ℕ)).computableIn.comp
        (cUnp.computableIn.comp (ciSnd (α := Unit) (β := ℕ))))))
  exact computableIn_of_eq (hflat.comp
    ((Computable.const (α := ℕ) ()).computableIn.pair (cSucc.computableIn.comp ComputableIn.id)))
    fun _ ↦ rfl

/-- `diagStageList f` is computable whenever `f` is computable. -/
theorem computable_diagStageList {f : ℕ → ℕ → List (List Bool)}
    (hf : Computable (fun q : ℕ × ℕ ↦ f q.1 q.2)) : Computable (diagStageList f) :=
  (computableIn_diagStageList (O := fun _ : ℕ ↦ (Part.none : Part ℕ))
    hf.computableIn).partrec_of_const

/-- **Existence of a left-c.e. $1$-random sequence** (Chaitin's $\Omega$, Theorem 3.2): there exists
a Martin-Löf random sequence `X : ℕ → Bool` that is left-c.e. (`IsLeftCESeq X`). -/
theorem exists_isMartinLofRandom_and_isLeftCESeq :
    ∃ X : ℕ → Bool, IsMartinLofRandom X ∧ IsLeftCESeq X := by
  let f : ℕ → ℕ → List (List Bool) := fun e t ↦ trimmedStageList e (e + 2) t
  have hcomp : Computable (diagStageList f) :=
    computable_diagStageList (primrec_trimmedStageList.to_comp.comp
      ((cFst.pair (cAdd.comp cFst (Computable.const 2))).pair cSnd))
  have hUeq : (⋃ s : ℕ, ⋃ σ ∈ diagStageList f s, wordCylinder σ) = universalMLTest 1 := by
    rw [biUnion_diagStageList]; ext X
    simp only [f, universalMLTest_def, trimmedOpenSet_def, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨e, t, σ, hσ, hXσ⟩ ↦ ⟨e, t, σ, by rwa [show 1 + e + 1 = e + 2 by omega], hXσ⟩,
      fun ⟨e, t, σ, hσ, hXσ⟩ ↦ ⟨e, t, σ, by rwa [show e + 2 = 1 + e + 1 by omega], hXσ⟩⟩
  obtain ⟨X, hnotU, hleft, _⟩ := exists_not_mem_iUnion_and_isLeftCEIn
    (O := (∅ : Set ℕ).oracle) hcomp.computableIn (fun _ _ ↦ diagStageList_mono f)
    (hUeq ▸ lt_of_le_of_lt (isMartinLofTest_universalMLTest.measure_le 1) (by norm_num))
    (fun Y hY k ↦ not_eventually_true_of_isMartinLofRandom
      (isMartinLofRandom_iff_not_mem_universalMLTest.mpr fun hmem ↦
        hY (hUeq ▸ Set.mem_iInter.mp hmem 1)) k)
  exact ⟨X, isMartinLofRandom_iff_not_mem_universalMLTest.mpr fun hmem ↦
    hnotU (hUeq ▸ Set.mem_iInter.mp hmem 1), hleft⟩

end LeftmostPath

end Papers.arxiv_2402_08247
