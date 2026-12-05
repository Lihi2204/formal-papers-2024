module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "Specht
   property for the graded identities of the pair $(M_2(D), sl_2(D))$", arXiv:2402.13982,
   https://arxiv.org/abs/2402.13982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.WellQuasiOrder.Higman
public import Mathlib.Order.UpperLower.Closure

/-!
# Partially Well Ordered Sets and Higman's Theorem

This module formalizes the preliminaries on partially well-ordered sets (PWOS) and Higman's
theorems on finite words and direct products:

1. **Upper closures and closed subsets**: For a subset `B` of a preorder `A`, the upward closure
   `cl(B)` is `(upperClosure B : Set A)` (`mem_upperClosure`), and `B = cl(B)` is equivalent to
   `IsUpperSet B` (`upperClosure_eq`). Because `UpperSet A` carries the reverse inclusion order in
   Mathlib (`U ≤ V ↔ (V : Set A) ⊆ (U : Set A)`), ascending chains of closed subsets are
   formulated directly on sequences `S : ℕ → Set A` satisfying `∀ n, IsUpperSet (S n)` and
   `∀ ⦃m n⦄, m ≤ n → S m ⊆ S n`.
2. **PWOS characterizations**: `Order.higman_pwos_tfae` and the named equivalences
   `Order.wellQuasiOrderedLE_iff_forall_monotone_subseq`,
   `Order.wellQuasiOrderedLE_iff_ascending_upperSet_stabilizes`,
   `Order.wellQuasiOrderedLE_iff_upperSet_eq_closure_finset`,
   `Order.wellQuasiOrderedLE_iff_no_strictAnti_no_infinite_antichain`, and
   `Order.wellQuasiOrderedLE_iff_minimal_nonempty_and_finite` establish the equivalence of the six
   standard PWOS characterizations (with the sharp repair of condition (6)) by reusing
   `Order.IsGoodSeq`, `wellQuasiOrdered_iff_exists_monotone_subseq`, and `wellQuasiOrderedLE_iff`.
3. **Erratum disproof on `ℤ`**: `Order.int_minimal_finite`, `Order.not_wellQuasiOrderedLE_int`,
   and `Order.exists_minimal_finite_not_wellQuasiOrderedLE` prove that requiring every nonempty
   subset to have only finitely many minimal elements holds on `ℤ`, even though `ℤ` is not PWOS.
4. **Higman's theorems for words and products**: `Order.higman_pwos_dominatedSubword` provides the
   unbundled partial-order and well-quasi-order result for `Order.DominatedSubword (· ≤ ·)` on
   `List A` without registering a global `PartialOrder (List A)` instance, while `Order.SubwordWord`
   provides a dedicated order type alias with its `PartialOrder` and `WellQuasiOrderedLE`
   instances. `Order.prod_wellQuasiOrderedLE_of_wellQuasiOrderedLE` and
   `Order.pi_wellQuasiOrderedLE_of_wellQuasiOrderedLE` state PWOS closure for binary and finite
   direct products, followed by concrete positive and negative witnesses on `ℕ`,
   `Order.SubwordWord ℕ`, `Order.SubwordWord (ℕ × ℕ)`, and `Order.SubwordWord ℤ`.

## Main declarations

- `Order.wellQuasiOrderedLE_iff_forall_monotone_subseq`,
  `Order.wellQuasiOrderedLE_iff_upperSet_eq_closure_finset`,
  `Order.wellQuasiOrderedLE_iff_ascending_upperSet_stabilizes`,
  `Order.wellQuasiOrderedLE_iff_no_strictAnti_no_infinite_antichain`,
  `Order.wellQuasiOrderedLE_iff_minimal_nonempty_and_finite`,
  `Order.higman_pwos_tfae`: PWOS equivalence theorems.
- `Order.int_minimal_finite`, `Order.not_wellQuasiOrderedLE_int`,
  `Order.exists_minimal_finite_not_wellQuasiOrderedLE`: counterexample to the unrepaired
  minimal-element characterization on `ℤ`.
- `Order.higman_pwos_dominatedSubword`: unbundled Higman lemma on `List A`.
- `Order.SubwordWord`, `Order.toSubwordWord`, `Order.ofSubwordWord`, `Order.toSubwordWord_def`,
  `Order.ofSubwordWord_def`, `Order.toSubwordWord_symm_eq`, `Order.ofSubwordWord_symm_eq`,
  `Order.toSubwordWord_ofSubwordWord`, `Order.ofSubwordWord_toSubwordWord`,
  `Order.toSubwordWord_inj`, `Order.ofSubwordWord_inj`, `Order.SubwordWord.ext`,
  `Order.SubwordWord.rec`, `Order.SubwordWord.forall`, `Order.SubwordWord.exists`,
  `Order.SubwordWord.instInhabited`, `Order.SubwordWord.instDecidableEq`,
  `Order.SubwordWord.instLE`, `Order.SubwordWord.le_def`, `Order.SubwordWord.le_iff`,
  `Order.toSubwordWord_le_toSubwordWord`, `Order.SubwordWord.instPreorder`,
  `Order.SubwordWord.lt_iff`, `Order.SubwordWord.instPartialOrder`,
  `Order.SubwordWord.instWellQuasiOrderedLE`: order type alias for dominated subwords.
- `Order.prod_wellQuasiOrderedLE_of_wellQuasiOrderedLE`,
  `Order.pi_wellQuasiOrderedLE_of_wellQuasiOrderedLE`: product PWOS theorems.
- `Order.subwordWord_nat_le_witness`, `Order.subwordWord_nat_lt_witness`,
  `Order.not_subwordWord_nat_le_witness`, `Order.subwordWord_nat_wellQuasiOrderedLE`,
  `Order.subwordWord_prod_nat_wellQuasiOrderedLE`,
  `Order.not_wellQuasiOrderedLE_subwordWord_int`: concrete positive and negative witnesses.

## Source correspondence

- Lines 91–92 (`main.tex`): upward closure `cl(B)` corresponds to
  `(upperClosure B : Set A)` via `mem_upperClosure` and closedness `B = cl(B)` to `IsUpperSet B`
  via `upperClosure_eq`.
- `\label{higman}` (`main.tex`, lines 93–110):
  `Order.higman_pwos_tfae`, `Order.wellQuasiOrderedLE_iff_forall_monotone_subseq`,
  `Order.wellQuasiOrderedLE_iff_ascending_upperSet_stabilizes`,
  `Order.wellQuasiOrderedLE_iff_upperSet_eq_closure_finset`,
  `Order.wellQuasiOrderedLE_iff_no_strictAnti_no_infinite_antichain`,
  `Order.wellQuasiOrderedLE_iff_minimal_nonempty_and_finite`.
- `\label{higman_pwos}` (`main.tex`, lines 115–123):
  `Order.higman_pwos_dominatedSubword`, `Order.SubwordWord`, `Order.SubwordWord.le_iff`,
  `Order.SubwordWord.instPartialOrder`, `Order.SubwordWord.instWellQuasiOrderedLE`,
  `Order.prod_wellQuasiOrderedLE_of_wellQuasiOrderedLE`,
  `Order.pi_wellQuasiOrderedLE_of_wellQuasiOrderedLE`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13982

namespace Order

open _root_.Order

section PWOSCharacterizations

/-- A preordered type `A` is well-quasi-ordered (`WellQuasiOrderedLE A`) if and only if every
infinite sequence `a : ℕ → A` admits a monotone subsequence along an order embedding
`φ : ℕ ↪o ℕ`. -/
theorem wellQuasiOrderedLE_iff_forall_monotone_subseq {A : Type*} [Preorder A] :
    WellQuasiOrderedLE A ↔ ∀ a : ℕ → A, ∃ φ : ℕ ↪o ℕ, Monotone (a ∘ φ) := by
  rw [wellQuasiOrderedLE_def, wellQuasiOrdered_iff_exists_monotone_subseq]
  exact ⟨fun h a ↦ let ⟨φ, hφ⟩ := h a; ⟨φ, fun _ _ hmn ↦ hφ _ _ hmn⟩,
    fun h a ↦ let ⟨φ, hφ⟩ := h a; ⟨φ, fun _ _ hmn ↦ hφ hmn⟩⟩

private lemma upperSet_eq_closure_finset_of_wellQuasiOrderedLE {A : Type*} [Preorder A]
    (hwqo : WellQuasiOrderedLE A) :
    ∀ S : Set A, S.Nonempty → IsUpperSet S →
      ∃ F : Finset A, (upperClosure (F : Set A) : Set A) = S := by
  classical
  intro S hS_ne hS_up
  by_contra! hno
  let nextElem (L : List A) : A :=
    if h : (S \ (upperClosure {x | x ∈ L} : Set A)).Nonempty then
      Classical.choose h
    else
      Classical.choose hS_ne
  let seqList : ℕ → List A := Nat.rec [] fun _ L ↦ nextElem L :: L
  have hmem_list (n : ℕ) :
      (∀ x ∈ seqList n, x ∈ S) ∧
        (S \ (upperClosure {x | x ∈ seqList n} : Set A)).Nonempty := by
    induction n with
    | zero =>
      refine ⟨fun _ h ↦ (by cases h), ?_⟩
      have h0 : (upperClosure {x | x ∈ seqList 0} : Set A) = ∅ := by
        ext x
        simp [seqList]
      rw [h0, Set.sdiff_empty]
      exact hS_ne
    | succ n ih =>
      have hne := ih.2
      have hnext_spec := Classical.choose_spec hne
      have hnext_def : nextElem (seqList n) = Classical.choose hne := dite_eq_left hne
      have hsub : ∀ x ∈ seqList (n + 1), x ∈ S := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_tail
        · exact hnext_def ▸ hnext_spec.1
        · exact ih.1 x hx_tail
      refine ⟨hsub, ?_⟩
      let F : Finset A := (List.finite_toSet (seqList (n + 1))).toFinset
      have hF_eq : (F : Set A) = {x | x ∈ seqList (n + 1)} := by
        ext x
        simp [F]
      have hclosure_sub :
          (upperClosure {x | x ∈ seqList (n + 1)} : Set A) ⊆ S :=
        upperClosure_min hsub hS_up
      have hclosure_ne : (upperClosure {x | x ∈ seqList (n + 1)} : Set A) ≠ S := by
        simpa only [hF_eq] using hno F
      exact Set.nonempty_iff_ne_empty.mpr fun heq ↦
        hclosure_ne (Set.Subset.antisymm hclosure_sub (Set.sdiff_eq_empty.mp heq))
  let a : ℕ → A := fun n ↦ nextElem (seqList n)
  have ha_mem {i j : ℕ} (hij : i < j) : a i ∈ seqList j := by
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  obtain ⟨i, j, hij, hle⟩ := hwqo.wqo a
  have hne := (hmem_list j).2
  have hnot_mem : a j ∉ (upperClosure {x | x ∈ seqList j} : Set A) := by
    have hspec := (Classical.choose_spec hne).2
    simpa only [a, nextElem, dite_eq_left hne] using hspec
  exact hnot_mem (mem_upperClosure.mpr ⟨a i, ha_mem hij, hle⟩)

private lemma ascending_upperSet_stabilizes_of_upperSet_eq_closure_finset {A : Type*} [Preorder A]
    (h4 : ∀ S : Set A, S.Nonempty → IsUpperSet S →
      ∃ F : Finset A, (upperClosure (F : Set A) : Set A) = S) :
    ∀ S : ℕ → Set A, (∀ n, IsUpperSet (S n)) → (∀ ⦃m n⦄, m ≤ n → S m ⊆ S n) →
      ∃ N : ℕ, ∀ n ≥ N, S n = S N := by
  classical
  intro S hS_up hS_mono
  let U : Set A := ⋃ n, S n
  by_cases hU_empty : U = ∅
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hn : S n = ∅ := Set.eq_empty_of_subset (Set.subset_iUnion S n |>.trans hU_empty.le) rfl
    have h0 : S 0 = ∅ := Set.eq_empty_of_subset (Set.subset_iUnion S 0 |>.trans hU_empty.le) rfl
    rw [hn, h0]
  · have hU_ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU_empty
    obtain ⟨F, hF⟩ := h4 U hU_ne (isUpperSet_iUnion hS_up)
    let idx (x : A) : ℕ := if h : ∃ n, x ∈ S n then Classical.choose h else 0
    let N : ℕ := F.sup idx
    have hF_sub : (F : Set A) ⊆ S N := by
      intro x hx
      have hxU : x ∈ U := hF ▸ subset_upperClosure hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxU
      have hex : ∃ k, x ∈ S k := ⟨n, hn⟩
      have hx_idx : x ∈ S (idx x) := by
        simpa only [idx, dite_eq_left hex] using Classical.choose_spec hex
      exact hS_mono (Finset.le_sup (f := idx) hx) hx_idx
    have hU_sub : U ⊆ S N := by
      simpa only [hF] using upperClosure_min hF_sub (hS_up N)
    refine ⟨N, fun n hn ↦ Set.Subset.antisymm ?_ (hS_mono hn)⟩
    exact (Set.subset_iUnion S n).trans hU_sub

private lemma wellQuasiOrderedLE_of_ascending_upperSet_stabilizes {A : Type*} [Preorder A]
    (h3 : ∀ S : ℕ → Set A, (∀ n, IsUpperSet (S n)) → (∀ ⦃m n⦄, m ≤ n → S m ⊆ S n) →
      ∃ N : ℕ, ∀ n ≥ N, S n = S N) :
    WellQuasiOrderedLE A := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  intro a
  let S (n : ℕ) : Set A := {x : A | ∃ k ≤ n, a k ≤ x}
  have hS_up (n : ℕ) : IsUpperSet (S n) := by
    rintro x y hxy ⟨k, hk, hkx⟩
    exact ⟨k, hk, hkx.trans hxy⟩
  have hS_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → S m ⊆ S n := by
    intro m n hmn x ⟨k, hk, hkx⟩
    exact ⟨k, hk.trans hmn, hkx⟩
  obtain ⟨N, hN⟩ := h3 S hS_up hS_mono
  have ha_mem : a (N + 1) ∈ S (N + 1) := ⟨N + 1, le_rfl, le_rfl⟩
  rw [hN (N + 1) (Nat.le_succ N)] at ha_mem
  obtain ⟨i, hi, hle⟩ := ha_mem
  rw [isGoodSeq_iff]
  exact ⟨i, N + 1, Nat.lt_succ_of_le hi, hle⟩

/-- A preordered type `A` satisfies `WellQuasiOrderedLE A` if and only if every nonempty upper set
in `A` is the upward closure of a finite subset. -/
theorem wellQuasiOrderedLE_iff_upperSet_eq_closure_finset {A : Type*} [Preorder A] :
    WellQuasiOrderedLE A ↔
      ∀ S : Set A, S.Nonempty → IsUpperSet S →
        ∃ F : Finset A, (upperClosure (F : Set A) : Set A) = S :=
  ⟨upperSet_eq_closure_finset_of_wellQuasiOrderedLE, fun h4 ↦
    wellQuasiOrderedLE_of_ascending_upperSet_stabilizes
      (ascending_upperSet_stabilizes_of_upperSet_eq_closure_finset h4)⟩

/-- A preordered type `A` satisfies `WellQuasiOrderedLE A` if and only if every ascending chain of
upper sets stabilizes. -/
theorem wellQuasiOrderedLE_iff_ascending_upperSet_stabilizes {A : Type*} [Preorder A] :
    WellQuasiOrderedLE A ↔
      ∀ S : ℕ → Set A, (∀ n, IsUpperSet (S n)) → (∀ ⦃m n⦄, m ≤ n → S m ⊆ S n) →
        ∃ N : ℕ, ∀ n ≥ N, S n = S N :=
  ⟨fun hwqo ↦ ascending_upperSet_stabilizes_of_upperSet_eq_closure_finset
    (upperSet_eq_closure_finset_of_wellQuasiOrderedLE hwqo),
    wellQuasiOrderedLE_of_ascending_upperSet_stabilizes⟩

/-- A preordered type `A` satisfies `WellQuasiOrderedLE A` if and only if it admits neither an
infinite strictly decreasing sequence nor an infinite sequence of pairwise incomparable elements. -/
theorem wellQuasiOrderedLE_iff_no_strictAnti_no_infinite_antichain {A : Type*} [Preorder A] :
    WellQuasiOrderedLE A ↔
      (¬ ∃ a : ℕ → A, StrictAnti a) ∧ (¬ ∃ a : ℕ → A, Pairwise fun i j ↦ ¬ a i ≤ a j) := by
  rw [wellQuasiOrderedLE_iff]
  constructor
  · rintro ⟨hwf, hanti⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      exact (RelEmbedding.natGT a fun n ↦ ha (Nat.lt_succ_self n)).not_wellFounded wellFounded_lt
    · rintro ⟨a, ha⟩
      have ha_inj : Function.Injective a := by
        intro i j hij
        by_contra hne
        exact ha hne (le_of_eq hij)
      have ha_anti : IsAntichain (· ≤ ·) (Set.range a) := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact ha (fun hij ↦ hne (congrArg a hij))
      exact Set.infinite_range_of_injective ha_inj (hanti _ ha_anti)
  · rintro ⟨hno_dec, hno_anti⟩
    refine ⟨?_, ?_⟩
    · rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
      refine ⟨fun f ↦ hno_dec ⟨f, fun _ _ hlt ↦ f.map_rel_iff.mpr hlt⟩⟩
    · intro s hs
      by_contra hinf
      have hs_inf : s.Infinite := hinf
      let e := hs_inf.natEmbedding s
      refine hno_anti ⟨fun n ↦ (e n).1, fun i j hij ↦ ?_⟩
      have hne : (e i).1 ≠ (e j).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hij)
      exact hs (e i).2 (e j).2 hne

/-- A partially ordered type `A` satisfies `WellQuasiOrderedLE A` if and only if every nonempty
subset `S : Set A` has a nonempty finite set of minimal elements. -/
theorem wellQuasiOrderedLE_iff_minimal_nonempty_and_finite {A : Type*} [PartialOrder A] :
    WellQuasiOrderedLE A ↔
      ∀ S : Set A, S.Nonempty →
        {x : A | Minimal (· ∈ S) x}.Nonempty ∧ {x : A | Minimal (· ∈ S) x}.Finite := by
  constructor
  · intro hwqo S hS_ne
    have hwf : WellFoundedLT A := hwqo.to_wellFoundedLT
    refine ⟨exists_minimal_of_wellFoundedLT (· ∈ S) hS_ne, ?_⟩
    refine hwqo.finite_of_isAntichain ?_
    intro x hx y hy hne hle
    exact hne (hy.eq_of_ge hx.prop hle).symm
  · intro h6
    rw [wellQuasiOrderedLE_iff_no_strictAnti_no_infinite_antichain]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, hx⟩ := (h6 (Set.range a) ⟨a 0, 0, rfl⟩).1
      obtain ⟨n, rfl⟩ := hx.prop
      exact hx.not_lt ⟨n + 1, rfl⟩ (ha (Nat.lt_succ_self n))
    · rintro ⟨a, ha⟩
      have ha_inj : Function.Injective a := by
        intro i j hij
        by_contra hne
        exact ha hne (le_of_eq hij)
      have hrange_sub : Set.range a ⊆ {x : A | Minimal (· ∈ Set.range a) x} := by
        rintro _ ⟨n, rfl⟩
        refine ⟨⟨n, rfl⟩, ?_⟩
        rintro _ ⟨m, rfl⟩ hle
        by_cases hmn : m = n
        · subst hmn
          exact le_rfl
        · exact absurd hle (ha hmn)
      exact Set.infinite_range_of_injective ha_inj
        ((h6 (Set.range a) ⟨a 0, 0, rfl⟩).2.subset hrange_sub)

/-- Equivalence of the six standard characterizations of partially well-ordered sets (with the sharp
repair of the minimal-element condition requiring nonemptiness as well as finiteness). -/
theorem higman_pwos_tfae (A : Type*) [PartialOrder A] :
    List.TFAE
      [ ∀ a : ℕ → A, ∃ φ : ℕ ↪o ℕ, Monotone (a ∘ φ)
      , WellQuasiOrderedLE A
      , ∀ S : ℕ → Set A, (∀ n, IsUpperSet (S n)) → (∀ ⦃m n⦄, m ≤ n → S m ⊆ S n) →
          ∃ N : ℕ, ∀ n ≥ N, S n = S N
      , ∀ S : Set A, S.Nonempty → IsUpperSet S →
          ∃ F : Finset A, (upperClosure (F : Set A) : Set A) = S
      , (¬ ∃ a : ℕ → A, StrictAnti a) ∧ (¬ ∃ a : ℕ → A, Pairwise fun i j ↦ ¬ a i ≤ a j)
      , ∀ S : Set A, S.Nonempty →
          {x : A | Minimal (· ∈ S) x}.Nonempty ∧ {x : A | Minimal (· ∈ S) x}.Finite ] := by
  refine List.tfae_of_forall (b := WellQuasiOrderedLE A) ?_
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact wellQuasiOrderedLE_iff_forall_monotone_subseq.symm
  · exact Iff.rfl
  · exact wellQuasiOrderedLE_iff_ascending_upperSet_stabilizes.symm
  · exact wellQuasiOrderedLE_iff_upperSet_eq_closure_finset.symm
  · exact wellQuasiOrderedLE_iff_no_strictAnti_no_infinite_antichain.symm
  · exact wellQuasiOrderedLE_iff_minimal_nonempty_and_finite.symm
  · cases h

end PWOSCharacterizations

section ErratumDisproof

/-- Every nonempty subset `S : Set ℤ` has finitely many minimal elements (at most one, since `ℤ` is
linearly ordered). -/
theorem int_minimal_finite :
    ∀ S : Set ℤ, S.Nonempty → {x : ℤ | Minimal (· ∈ S) x}.Finite := by
  intro S _
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  exact le_antisymm (hx.le hy.prop) (hy.le hx.prop)

/-- The integers `(ℤ, ≤)` do not satisfy `WellQuasiOrderedLE ℤ`, as witnessed by the strictly
decreasing sequence `fun n : ℕ ↦ -(n : ℤ)`. -/
theorem not_wellQuasiOrderedLE_int : ¬ WellQuasiOrderedLE ℤ := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  intro h
  have hgood := h (fun n : ℕ ↦ -(n : ℤ))
  rw [isGoodSeq_iff] at hgood
  obtain ⟨i, j, hij, hle⟩ := hgood
  omega

/-- Witness showing that having finitely many minimal elements in every nonempty subset does not
imply `WellQuasiOrderedLE` for partial orders. -/
theorem exists_minimal_finite_not_wellQuasiOrderedLE :
    ∃ (A : Type) (_ : PartialOrder A),
      (∀ S : Set A, S.Nonempty → {x : A | Minimal (· ∈ S) x}.Finite) ∧
        ¬ WellQuasiOrderedLE A :=
  ⟨ℤ, inferInstance, int_minimal_finite, not_wellQuasiOrderedLE_int⟩

end ErratumDisproof

section HigmanWordsAndProducts

/-- Unbundled form of Higman's lemma on finite words over a partially well-ordered set:
`Order.DominatedSubword (· ≤ ·)` is a partial order relation on `List A` and is well-quasi-ordered
whenever `A` is `WellQuasiOrderedLE`. -/
theorem higman_pwos_dominatedSubword {A : Type*} [PartialOrder A] [WellQuasiOrderedLE A] :
    IsPartialOrder (List A) (DominatedSubword (· ≤ ·)) ∧
      WellQuasiOrdered (DominatedSubword (· ≤ · : A → A → Prop)) :=
  ⟨inferInstance, wellQuasiOrdered_dominatedSubword_le⟩

/-- Order type alias for `List A` equipping finite words with the dominated-subword partial order
`Order.DominatedSubword (· ≤ ·)` instead of Mathlib's lexicographic order. -/
def SubwordWord (A : Type*) : Type _ :=
  List A

/-- Canonical equivalence from `List A` to `Order.SubwordWord A`. -/
def toSubwordWord {A : Type*} : List A ≃ SubwordWord A :=
  Equiv.refl _

/-- Canonical equivalence from `Order.SubwordWord A` back to `List A`. -/
def ofSubwordWord {A : Type*} : SubwordWord A ≃ List A :=
  Equiv.refl _

/-- Definitional characterization of `Order.toSubwordWord`. -/
theorem toSubwordWord_def {A : Type*} :
    (toSubwordWord : List A ≃ SubwordWord A) = Equiv.refl _ :=
  rfl

/-- Definitional characterization of `Order.ofSubwordWord`. -/
theorem ofSubwordWord_def {A : Type*} :
    (ofSubwordWord : SubwordWord A ≃ List A) = Equiv.refl _ :=
  rfl

@[simp, grind =]
theorem toSubwordWord_symm_eq {A : Type*} :
    (@toSubwordWord A).symm = ofSubwordWord :=
  rfl

@[simp, grind =]
theorem ofSubwordWord_symm_eq {A : Type*} :
    (@ofSubwordWord A).symm = toSubwordWord :=
  rfl

@[simp, grind =]
theorem toSubwordWord_ofSubwordWord {A : Type*} (u : SubwordWord A) :
    toSubwordWord (ofSubwordWord u) = u :=
  rfl

@[simp, grind =]
theorem ofSubwordWord_toSubwordWord {A : Type*} (u : List A) :
    ofSubwordWord (toSubwordWord u) = u :=
  rfl

/-- Injectivity of `Order.toSubwordWord`. -/
theorem toSubwordWord_inj {A : Type*} {u v : List A} :
    toSubwordWord u = toSubwordWord v ↔ u = v :=
  toSubwordWord.injective.eq_iff

/-- Injectivity of `Order.ofSubwordWord`. -/
theorem ofSubwordWord_inj {A : Type*} {u v : SubwordWord A} :
    ofSubwordWord u = ofSubwordWord v ↔ u = v :=
  ofSubwordWord.injective.eq_iff

namespace SubwordWord

/-- Extensionality for `Order.SubwordWord`. -/
@[ext]
theorem ext {A : Type*} {u v : SubwordWord A} (h : ofSubwordWord u = ofSubwordWord v) :
    u = v :=
  h

/-- Recursor for `Order.SubwordWord`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {A : Type*} {motive : SubwordWord A → Sort*}
    (toSubwordWord : ∀ u : List A, motive (toSubwordWord u)) :
    ∀ u : SubwordWord A, motive u :=
  toSubwordWord

@[simp]
protected theorem «forall» {A : Type*} {p : SubwordWord A → Prop} :
    (∀ u, p u) ↔ ∀ u : List A, p (toSubwordWord u) :=
  Iff.rfl

@[simp]
protected theorem «exists» {A : Type*} {p : SubwordWord A → Prop} :
    (∃ u, p u) ↔ ∃ u : List A, p (toSubwordWord u) :=
  Iff.rfl

/-- `Order.SubwordWord A` inherits `Inhabited` from `List A`. -/
instance instInhabited {A : Type*} : Inhabited (SubwordWord A) :=
  inferInstanceAs (Inhabited (List A))

/-- `Order.SubwordWord A` inherits `DecidableEq` from `List A`. -/
instance instDecidableEq {A : Type*} [DecidableEq A] : DecidableEq (SubwordWord A) :=
  inferInstanceAs (DecidableEq (List A))

/-- The dominated-subword relation `Order.DominatedSubword (· ≤ ·)` gives `≤` on
`Order.SubwordWord A`. -/
instance instLE {A : Type*} [LE A] : LE (SubwordWord A) where
  le u v := DominatedSubword (· ≤ ·) (ofSubwordWord u) (ofSubwordWord v)

/-- Definitional characterization of `≤` on `Order.SubwordWord A`. -/
theorem le_def {A : Type*} [LE A] (u v : SubwordWord A) :
    (u ≤ v) = DominatedSubword (· ≤ ·) (ofSubwordWord u) (ofSubwordWord v) :=
  rfl

/-- Characterization of `≤` on `Order.SubwordWord A` via `Order.DominatedSubword`. -/
@[simp, grind =]
theorem le_iff {A : Type*} [LE A] {u v : SubwordWord A} :
    u ≤ v ↔ DominatedSubword (· ≤ ·) (ofSubwordWord u) (ofSubwordWord v) :=
  Iff.rfl

/-- `Order.SubwordWord A` forms a preorder under dominated subwords whenever `A` is a preorder. -/
instance instPreorder {A : Type*} [Preorder A] : Preorder (SubwordWord A) where
  le_refl u := DominatedSubword.refl (ofSubwordWord u)
  le_trans _ _ _ huv hvw := DominatedSubword.trans huv hvw

/-- Characterization of `<` on `Order.SubwordWord A` via `Order.DominatedSubword`. -/
theorem lt_iff {A : Type*} [Preorder A] {u v : SubwordWord A} :
    u < v ↔
      DominatedSubword (· ≤ ·) (ofSubwordWord u) (ofSubwordWord v) ∧
        ¬ DominatedSubword (· ≤ ·) (ofSubwordWord v) (ofSubwordWord u) :=
  lt_iff_le_not_ge

/-- `Order.SubwordWord A` forms a partial order under dominated subwords whenever `A` is a partial
order. -/
instance instPartialOrder {A : Type*} [PartialOrder A] : PartialOrder (SubwordWord A) where
  le_antisymm _ _ hab hba := ext (DominatedSubword.antisymm hab hba)

/-- Higman's lemma for `Order.SubwordWord A`: if `A` is well-quasi-ordered, then so is
`Order.SubwordWord A`. -/
instance instWellQuasiOrderedLE {A : Type*} [LE A] [WellQuasiOrderedLE A] :
    WellQuasiOrderedLE (SubwordWord A) where
  wqo f := by
    obtain ⟨i, j, hij, hsub⟩ := wellQuasiOrdered_dominatedSubword_le (ofSubwordWord ∘ f)
    exact ⟨i, j, hij, le_iff.mpr hsub⟩

end SubwordWord

/-- Characterization of `≤` on `Order.toSubwordWord` images in terms of `Order.DominatedSubword`. -/
theorem toSubwordWord_le_toSubwordWord {A : Type*} [LE A] {u v : List A} :
    toSubwordWord u ≤ toSubwordWord v ↔ DominatedSubword (· ≤ ·) u v :=
  Iff.rfl

/-- The direct product `A₁ × A₂` of two partially well-ordered sets (with the componentwise partial
order) is partially well-ordered. -/
theorem prod_wellQuasiOrderedLE_of_wellQuasiOrderedLE {A₁ A₂ : Type*}
    [PartialOrder A₁] [PartialOrder A₂] [WellQuasiOrderedLE A₁] [WellQuasiOrderedLE A₂] :
    WellQuasiOrderedLE (A₁ × A₂) :=
  inferInstance

/-- Any finite direct product `∀ i : ι, A i` of partially well-ordered sets (with the componentwise
partial order) is partially well-ordered. -/
theorem pi_wellQuasiOrderedLE_of_wellQuasiOrderedLE {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, PartialOrder (A i)] [∀ i, WellQuasiOrderedLE (A i)] :
    WellQuasiOrderedLE (∀ i, A i) :=
  Pi.wellQuasiOrderedLE

end HigmanWordsAndProducts

section Witnesses

/-- Concrete positive witness: in `Order.SubwordWord ℕ`, `toSubwordWord [1, 3]` is strictly below
`toSubwordWord [0, 2, 5]`. -/
theorem subwordWord_nat_le_witness :
    toSubwordWord [1, 3] ≤ toSubwordWord [0, 2, 5] ∧
      (toSubwordWord [1, 3] : SubwordWord ℕ) ≠ toSubwordWord [0, 2, 5] :=
  ⟨toSubwordWord_le_toSubwordWord.mpr dominatedSubword_le_nat_witness,
    mt toSubwordWord_inj.mp (by decide)⟩

/-- Concrete positive witness: in `Order.SubwordWord ℕ`, `toSubwordWord [1, 3]` is strictly less
than `toSubwordWord [0, 2, 5]`. -/
theorem subwordWord_nat_lt_witness :
    toSubwordWord [1, 3] < toSubwordWord [0, 2, 5] := by
  rw [SubwordWord.lt_iff, ofSubwordWord_toSubwordWord, ofSubwordWord_toSubwordWord]
  refine ⟨dominatedSubword_le_nat_witness, fun h ↦ ?_⟩
  have hlen := h.length_le
  simp at hlen

/-- Concrete negative witness: in `Order.SubwordWord ℕ`, `toSubwordWord [4, 1]` is not below
`toSubwordWord [2, 5]`. -/
theorem not_subwordWord_nat_le_witness :
    ¬ toSubwordWord [4, 1] ≤ toSubwordWord [2, 5] :=
  fun h ↦ not_dominatedSubword_le_nat_witness (toSubwordWord_le_toSubwordWord.mp h)

/-- Concrete positive witness: `Order.SubwordWord ℕ` is a partially well-ordered set. -/
theorem subwordWord_nat_wellQuasiOrderedLE : WellQuasiOrderedLE (SubwordWord ℕ) :=
  inferInstance

/-- Joint positive witness combining product and subword PWOS closure: `Order.SubwordWord (ℕ × ℕ)`
is a partially well-ordered set. -/
theorem subwordWord_prod_nat_wellQuasiOrderedLE : WellQuasiOrderedLE (SubwordWord (ℕ × ℕ)) :=
  inferInstance

/-- Hypothesis-sharpness witness: `Order.SubwordWord ℤ` is not partially well-ordered since `ℤ`
is not well-quasi-ordered. -/
theorem not_wellQuasiOrderedLE_subwordWord_int : ¬ WellQuasiOrderedLE (SubwordWord ℤ) := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  intro h
  have hgood := h (fun n : ℕ ↦ toSubwordWord [-(n : ℤ)])
  rw [isGoodSeq_iff] at hgood
  obtain ⟨i, j, hij, hle⟩ := hgood
  have hdom : DominatedSubword (· ≤ ·) [-(i : ℤ)] [-(j : ℤ)] :=
    toSubwordWord_le_toSubwordWord.mp hle
  rw [dominatedSubword_singleton_left_iff] at hdom
  obtain ⟨b, hb, hleb⟩ := hdom
  rcases List.mem_singleton.mp hb with rfl
  omega

end Witnesses

end Order

end Papers.arxiv_2402_13982
