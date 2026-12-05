module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnauld Mesinga Mwafise, Gi-Sang Cheon,
   Hong Joon Choi, Samuele Giraudo, "Operad Structure of Poset Matrices", arXiv:2401.06814,
   https://arxiv.org/abs/2401.06814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06814.MinMaxOperads
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Operad Constructions of Small Poset Matrices and Insertion-Point Invariance

Explicit operad constructions of all $3 \times 3$ and $4 \times 4$ poset matrices up to
permutation equivalence, together with insertion-point invariance criteria for modular partial
composition $\square_i$ on totally connected and totally disconnected principal subposets, from
*Operad Structure of Poset Matrices* (`arXiv:2401.06814`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_06814.conn3_1`–`Papers.arxiv_2401_06814.conn3_3`,
  `Papers.arxiv_2401_06814.disconn3_1`, `Papers.arxiv_2401_06814.disconn3_2`,
  `Papers.arxiv_2401_06814.pairwise_not_isPermEquivalent_sec21Order3`,
  `Papers.arxiv_2401_06814.exists_isPermEquivalent_sec21_order3`.
* `Papers.arxiv_2401_06814.conn4_1`–`Papers.arxiv_2401_06814.conn4_10`,
  `Papers.arxiv_2401_06814.disconn4_1`–`Papers.arxiv_2401_06814.disconn4_6`,
  `Papers.arxiv_2401_06814.pairwise_not_isPermEquivalent_sec21Order4`,
  `Papers.arxiv_2401_06814.exists_isPermEquivalent_sec21_order4`,
  `Papers.arxiv_2401_06814.conn4_10_not_posetBox`.
* `Papers.arxiv_2401_06814.intervalOrderEmb`,
  `Papers.arxiv_2401_06814.posetBox_eq_of_interval_totallyConnected`,
  `Papers.arxiv_2401_06814.thm219_part1`, `Papers.arxiv_2401_06814.thm219_part2`,
  `Papers.arxiv_2401_06814.thm219_part3_repaired`,
  `Papers.arxiv_2401_06814.counterexample_thm219_part3`.
* `Papers.arxiv_2401_06814.posetBox_eq_of_interval_totallyDisconnected`,
  `Papers.arxiv_2401_06814.thm226_part1`, `Papers.arxiv_2401_06814.thm226_part2`,
  `Papers.arxiv_2401_06814.thm226_part3_repaired`,
  `Papers.arxiv_2401_06814.counterexample_thm226_part3`.
* `Papers.arxiv_2401_06814.example220A`–`Papers.arxiv_2401_06814.example229C`.

## Source correspondence

* Subsection 2.1 (lines 870–1047): `conn3_1`–`conn3_3`, `disconn3_1`, `disconn3_2`,
  `conn3_1_eq_posetBox`–`disconn3_2_eq_posetBox`, `isConnectedPosetMatrix_order3_iff`,
  `pairwise_not_isPermEquivalent_sec21Order3`, `exists_isPermEquivalent_sec21_order3`.
* Subsection 2.1 (lines 1049–1682): `conn4_1`–`conn4_10`, `disconn4_1`–`disconn4_6`,
  `conn4_1_eq_posetBox`–`disconn4_6_eq_posetBox`, `conn4_10_eq_posetComp10`,
  `conn4_10_not_posetBox`, `pairwise_not_isPermEquivalent_sec21Order4`,
  `exists_isPermEquivalent_sec21_order4`.
* Section 2, Definitions 2.16–2.17 & Remark 2.18 (lines 1684–1695): `intervalOrderEmb`.
* Section 2, Theorem 2.19 `\label{connectedsubposet}` (lines 1698–1762):
  `posetBox_eq_of_interval_totallyConnected`, `thm219_part1`, `thm219_part2`,
  `thm219_part3_repaired`, `counterexample_thm219_part3`.
* Section 2, Examples 2.20, 2.22, 2.24 & Remarks 2.21, 2.23, 2.25 (lines 1764–1861):
  `example220A`, `example220C`, `posetBox_example220_eq`, `posetBox_example220_ne`,
  `remark221_properties`, `example222A`, `example222C`, `posetBox_example222_eq`,
  `posetBox_example222_ne`, `remark223_properties`, `example224A`, `example224C`,
  `posetBox_example224_eq`, `posetBox_example224_ne`, `remark225_properties`.
* Section 2, Theorem 2.26 `\label{disconnectedsubposet}` (lines 1866–1876):
  `posetBox_eq_of_interval_totallyDisconnected`, `thm226_part1`, `thm226_part2`,
  `thm226_part3_repaired`, `counterexample_thm226_part3`.
* Section 2, Examples 2.27, 2.29 & Remarks 2.28, 2.30 (lines 1878–1945):
  `example227A`, `example227C`, `posetBox_example227_eq`, `posetBox_example227_ne`,
  `remark228_properties`, `example229A`, `example229C`, `posetBox_example229_eq`,
  `posetBox_example229_ne`, `remark230_properties`.

## Formalization Notes

* In Theorem 2.19(3) (`\label{connectedsubposet}`, line 1702) and Theorem 2.26(3)
  (`\label{disconnectedsubposet}`, line 1870), for an interior interval $\alpha = \{d, \dots, k\}$
  with $1 < d < k < n$, constraining $D := A[\{k, \dots, n\} \mid \{1, \dots, k - 1\}]$ to have
  equal all-zero or all-ones rows leaves both the rows in $A[\alpha \mid \{1, \dots, d - 1\}]$
  (e.g. row $d$) and the columns in $A[\{k + 1, \dots, n\} \mid \alpha]$ (column $k$)
  unconstrained, so $A \square_i B = A \square_r B$ fails (`counterexample_thm219_part3`,
  `counterexample_thm226_part3`). Requiring equal rows in $A[\alpha \mid \{1, \dots, d - 1\}]$
  and equal columns in $A[\{k + 1, \dots, n\} \mid \alpha]$ repairs both statements
  (`thm219_part3_repaired`, `thm226_part3_repaired`).
-/

public section

namespace Papers.arxiv_2401_06814

open scoped Matrix

/-! ### 1. Permutation-Equivalence Decidability and Structural Invariants -/

/-- Decidability of permutation equivalence on `n × n` poset matrices. -/
instance instDecidableRelIsPermEquivalent (n : ℕ) : DecidableRel (@IsPermEquivalent n) :=
  fun A B ↦ decidable_of_iff
    (∃ σ : Equiv.Perm (Fin n), A.toMatrix = B.toMatrix.submatrix σ σ)
    isPermEquivalent_iff_exists_perm.symm

private def checkPosetMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Bool :=
  (List.finRange n).all fun i ↦
    (M i i == 1) && (List.finRange n).all fun j ↦
      ((M i j == 0) || (M i j == 1)) && (!(decide (i < j)) || (M i j == 0)) &&
        (List.finRange n).all fun k ↦ !((M i j == 1) && (M j k == 1)) || (M i k == 1)

private theorem isPosetMatrix_of_nested {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h : checkPosetMatrix M = true) : IsPosetMatrix M := by
  simp only [checkPosetMatrix, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, beq_iff_eq] at h
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ (h i (List.mem_finRange i)).1,
    fun i j k hij hjk ↦ ?_⟩
  · exact (((h i (List.mem_finRange i)).2 j (List.mem_finRange j)).1).1
  · have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    rcases (((h i (List.mem_finRange i)).2 j (List.mem_finRange j)).1).2 with hge | h0
    · omega
    · exact h0
  · have hk := ((h i (List.mem_finRange i)).2 j (List.mem_finRange j)).2 k (List.mem_finRange k)
    rcases hk with hnot | h1
    · simp [hij, hjk] at hnot
    · exact h1

private theorem isDisconnectedPosetMatrix_of_permEquivalent {n : ℕ} {A B : PosetMatrix n}
    (h : IsPermEquivalent A B) (hB : IsDisconnectedPosetMatrix B) :
    IsDisconnectedPosetMatrix A := by
  obtain ⟨σ, hσ⟩ := isPermEquivalent_iff_exists_perm.mp h
  have hrc (r c : Fin n) : A r c = B (σ r) (σ c) := congr_fun (congr_fun hσ r) c
  obtain ⟨α, ⟨k₀, hk₀⟩, hα_univ, hsep⟩ := hB
  let α' : Finset (Fin n) := α.map σ.symm.toEmbedding
  refine ⟨α', ⟨σ.symm k₀, Finset.mem_map.mpr ⟨k₀, hk₀, rfl⟩⟩, fun huniv ↦ hα_univ ?_,
    fun k hk i hi ↦ ?_⟩
  · refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx : σ.symm x ∈ α' := huniv ▸ Finset.mem_univ (σ.symm x)
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    exact σ.symm.injective hyx ▸ hy
  · obtain ⟨y, hy, hyk⟩ := Finset.mem_map.mp hk
    have hk' : σ k ∈ α := by
      have hky : σ k = y := by simpa using congr_arg σ hyk.symm
      exact hky ▸ hy
    have hi' : σ i ∉ α := fun hmem ↦
      hi (Finset.mem_map.mpr ⟨σ i, hmem, σ.symm_apply_apply i⟩)
    exact ⟨(hrc i k).trans (hsep (σ k) hk' (σ i) hi').1,
      (hrc k i).trans (hsep (σ k) hk' (σ i) hi').2⟩

/-- Disconnectedness of poset matrices is invariant under permutation equivalence. -/
theorem IsPermEquivalent.isDisconnectedPosetMatrix_iff {n : ℕ} {A B : PosetMatrix n}
    (h : IsPermEquivalent A B) : IsDisconnectedPosetMatrix A ↔ IsDisconnectedPosetMatrix B :=
  ⟨isDisconnectedPosetMatrix_of_permEquivalent h.symm,
    isDisconnectedPosetMatrix_of_permEquivalent h⟩

/-- Connectedness of poset matrices is invariant under permutation equivalence. -/
theorem IsPermEquivalent.isConnectedPosetMatrix_iff {n : ℕ} {A B : PosetMatrix n}
    (h : IsPermEquivalent A B) : IsConnectedPosetMatrix A ↔ IsConnectedPosetMatrix B :=
  not_congr h.isDisconnectedPosetMatrix_iff

private def posetOnesCount {n : ℕ} (A : PosetMatrix n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j

private def posetMinCount {n : ℕ} (A : PosetMatrix n) : ℕ :=
  (Finset.univ.filter (IsMinimalElem A)).card

private def posetMaxCount {n : ℕ} (A : PosetMatrix n) : ℕ :=
  (Finset.univ.filter (IsMaximalElem A)).card

private def posetInvariant {n : ℕ} (A : PosetMatrix n) : Bool × ℕ × ℕ × ℕ :=
  (decide (IsConnectedPosetMatrix A), posetOnesCount A, posetMinCount A, posetMaxCount A)

private theorem isMinimalElem_iff_forall_apply {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMinimalElem A i ↔ ∀ j : Fin n, A i j = 1 → A j i = 1 :=
  ⟨fun h _ hij ↦ h.2 trivial hij, fun h ↦ ⟨trivial, fun _ _ hij ↦ h _ hij⟩⟩

private theorem isMaximalElem_iff_forall_apply {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMaximalElem A i ↔ ∀ j : Fin n, A j i = 1 → A i j = 1 :=
  ⟨fun h _ hji ↦ h.2 trivial hji, fun h ↦ ⟨trivial, fun _ _ hji ↦ h _ hji⟩⟩

private theorem card_filter_eq_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i, P i ↔ Q (σ i)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  rw [← Finset.card_map σ.toEmbedding]; congr 1; ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i, hi, hxi⟩ ↦ hxi ▸ (hPQ i).mp hi,
    fun hx ↦ ⟨σ.symm x, (hPQ (σ.symm x)).mpr (by simpa using hx), σ.apply_symm_apply x⟩⟩

private theorem posetInvariant_eq_of_isPermEquivalent {n : ℕ} {A B : PosetMatrix n}
    (h : IsPermEquivalent A B) : posetInvariant A = posetInvariant B := by
  obtain ⟨σ, hσ⟩ := isPermEquivalent_iff_exists_perm.mp h
  have hrc (r c : Fin n) : A r c = B (σ r) (σ c) := congr_fun (congr_fun hσ r) c
  have hconn : decide (IsConnectedPosetMatrix A) = decide (IsConnectedPosetMatrix B) :=
    decide_eq_decide.mpr h.isConnectedPosetMatrix_iff
  have hones : posetOnesCount A = posetOnesCount B := by
    simp only [posetOnesCount, hrc]
    rw [Equiv.sum_comp σ fun i ↦ ∑ j : Fin n, B i (σ j)]
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ fun j ↦ B i j
  have hmin : posetMinCount A = posetMinCount B := card_filter_eq_of_perm σ fun i ↦ by
    rw [isMinimalElem_iff_forall_apply, isMinimalElem_iff_forall_apply]
    refine ⟨fun hmin z hBz ↦ ?_, fun hmin y hAy ↦ ?_⟩
    · have h1 : A i (σ.symm z) = 1 :=
        (hrc i (σ.symm z)).trans ((B.apply_congr rfl (by simp)).trans hBz)
      exact (B.apply_congr (by simp) rfl).symm.trans
        ((hrc (σ.symm z) i).symm.trans (hmin (σ.symm z) h1))
    · exact (hrc y i).trans (hmin (σ y) ((hrc i y).symm.trans hAy))
  have hmax : posetMaxCount A = posetMaxCount B := card_filter_eq_of_perm σ fun i ↦ by
    rw [isMaximalElem_iff_forall_apply, isMaximalElem_iff_forall_apply]
    refine ⟨fun hmax z hBz ↦ ?_, fun hmax y hAy ↦ ?_⟩
    · have h1 : A (σ.symm z) i = 1 :=
        (hrc (σ.symm z) i).trans ((B.apply_congr (by simp) rfl).trans hBz)
      exact (B.apply_congr rfl (by simp)).symm.trans
        ((hrc i (σ.symm z)).symm.trans (hmax (σ.symm z) h1))
    · exact (hrc i y).trans (hmax (σ y) ((hrc y i).symm.trans hAy))
  simp only [posetInvariant, hconn, hones, hmin, hmax]

private theorem pairwise_not_isPermEquivalent_of_nodup_map {n : ℕ} (L : List (PosetMatrix n))
    (h : (L.map posetInvariant).Nodup) : L.Pairwise fun A B ↦ ¬ IsPermEquivalent A B := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    exact List.Pairwise.cons
      (fun b hb hab ↦ ha (posetInvariant_eq_of_isPermEquivalent hab ▸ List.mem_map_of_mem hb))
      (ih hl)

/-! ### 2. Operad Construction of All `3 × 3` Poset Matrices -/

/-- First connected `3 × 3` poset matrix `1 0 0; 1 1 0; 1 1 1` (the `3`-element chain). -/
@[expose] def conn3_1 : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => 1 | _, _ => 0, by decide⟩

/-- Second connected `3 × 3` poset matrix `1 0 0; 0 1 0; 1 1 1` (two minima below one maximum). -/
@[expose] def conn3_2 : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => 1 | _, _ => 0, by decide⟩

/-- Third connected `3 × 3` poset matrix `1 0 0; 1 1 0; 1 0 1` (one minimum below two maxima). -/
@[expose] def conn3_3 : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 => 1 | _, _ => 0, by decide⟩

/-- First disconnected `3 × 3` poset matrix `1 0 0; 0 1 0; 0 0 1` (the `3`-element antichain). -/
@[expose] def disconn3_1 : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with | 0, 0 | 1, 1 | 2, 2 => 1 | _, _ => 0, by decide⟩

/-- Second disconnected `3 × 3` poset matrix `1 0 0; 1 1 0; 0 0 1` (`C_2 ⊔ I_1`). -/
@[expose] def disconn3_2 : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 2 => 1 | _, _ => 0, by decide⟩

/-- Shifted disconnected `3 × 3` poset matrix `1 0 0; 0 1 0; 0 1 1` (`I_1 ⊔ C_2`), permutation
equivalent to `disconn3_2` and used as an input in constructing `4 × 4` disconnected matrices. -/
@[expose] def disconn3_2' : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 1 | 2, 2 => 1 | _, _ => 0, by decide⟩

theorem conn3_1_eq_chain : conn3_1 = .chain 3 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn3_1_eq_antichain : disconn3_1 = .antichain 3 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn3_1_eq_posetBox : posetBox (.chain 2) 0 (.chain 2) = conn3_1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn3_2_eq_posetBox : posetBox (.chain 2) 0 (.antichain 2) = conn3_2 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn3_3_eq_posetBox : posetBox (.chain 2) 1 (.antichain 2) = conn3_3 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn3_1_eq_posetBox : posetBox (.antichain 2) 0 (.antichain 2) = disconn3_1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn3_2_eq_posetBox : posetBox (.antichain 2) 0 (.chain 2) = disconn3_2 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn3_2'_eq_posetBox : posetBox (.antichain 2) 1 (.chain 2) = disconn3_2' := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem isPermEquivalent_disconn3_2'_disconn3_2 : IsPermEquivalent disconn3_2' disconn3_2 :=
  isPermEquivalent_iff_exists_perm.mpr
    ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩

theorem isConnectedPosetMatrix_conn3_1 : IsConnectedPosetMatrix conn3_1 := by decide
theorem isConnectedPosetMatrix_conn3_2 : IsConnectedPosetMatrix conn3_2 := by decide
theorem isConnectedPosetMatrix_conn3_3 : IsConnectedPosetMatrix conn3_3 := by decide
theorem isDisconnectedPosetMatrix_disconn3_1 : IsDisconnectedPosetMatrix disconn3_1 := by decide
theorem isDisconnectedPosetMatrix_disconn3_2 : IsDisconnectedPosetMatrix disconn3_2 := by decide
theorem isDisconnectedPosetMatrix_disconn3_2' : IsDisconnectedPosetMatrix disconn3_2' := by decide

/-- Representative list of all five `3 × 3` poset matrices up to permutation equivalence. -/
@[expose] def sec21Order3List : List (PosetMatrix 3) :=
  [conn3_1, conn3_2, conn3_3, disconn3_1, disconn3_2]

theorem sec21Order3List_def :
    sec21Order3List = [conn3_1, conn3_2, conn3_3, disconn3_1, disconn3_2] := rfl

/-- The five `3 × 3` representatives are pairwise non-permutation-equivalent. -/
theorem pairwise_not_isPermEquivalent_sec21Order3 :
    sec21Order3List.Pairwise fun A B ↦ ¬ IsPermEquivalent A B :=
  pairwise_not_isPermEquivalent_of_nodup_map sec21Order3List (by decide)

private def disconn3_mid : PosetMatrix 3 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 2 => 1 | _, _ => 0, by decide⟩

private theorem posetMatrix3_eq_of_offDiag {A B : PosetMatrix 3}
    (h10 : A 1 0 = B 1 0) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) : A = B := by
  ext r c; fin_cases r <;> fin_cases c <;> first
    | exact (A.apply_diag _).trans (B.apply_diag _).symm
    | exact (A.apply_eq_zero_of_lt (by decide)).trans (B.apply_eq_zero_of_lt (by decide)).symm
    | exact h10 | exact h20 | exact h21

private theorem posetMatrix3_cases (A : PosetMatrix 3) :
    A = conn3_1 ∨ A = conn3_2 ∨ A = conn3_3 ∨ A = disconn3_1 ∨
      A = disconn3_2 ∨ A = disconn3_2' ∨ A = disconn3_mid := by
  have h {B : PosetMatrix 3} := @posetMatrix3_eq_of_offDiag A B
  rcases A.apply_eq_zero_or_one 1 0 with h10 | h10 <;>
    rcases A.apply_eq_zero_or_one 2 0 with h20 | h20 <;>
    rcases A.apply_eq_zero_or_one 2 1 with h21 | h21
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| h h10 h20 h21
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| h h10 h20 h21
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| h h10 h20 h21
  · exact Or.inr <| Or.inl <| h h10 h20 h21
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| h h10 h20 h21
  · exfalso; have := A.trans h21 h10; omega
  · exact Or.inr <| Or.inr <| Or.inl <| h h10 h20 h21
  · exact Or.inl <| h h10 h20 h21

/-- The connected `3 × 3` poset matrices are literally `conn3_1`, `conn3_2`, and `conn3_3`. -/
theorem isConnectedPosetMatrix_order3_iff (A : PosetMatrix 3) :
    IsConnectedPosetMatrix A ↔ A = conn3_1 ∨ A = conn3_2 ∨ A = conn3_3 := by
  refine ⟨fun hA ↦ ?_, fun h ↦ ?_⟩
  · rcases posetMatrix3_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd isDisconnectedPosetMatrix_disconn3_1 hA
    · exact absurd isDisconnectedPosetMatrix_disconn3_2 hA
    · exact absurd isDisconnectedPosetMatrix_disconn3_2' hA
    · exact absurd (by decide : IsDisconnectedPosetMatrix disconn3_mid) hA
  · rcases h with rfl | rfl | rfl
    · exact isConnectedPosetMatrix_conn3_1
    · exact isConnectedPosetMatrix_conn3_2
    · exact isConnectedPosetMatrix_conn3_3

/-- Every `3 × 3` poset matrix is permutation equivalent to one of the five `3 × 3` operad-generated
representatives (`conn3_1`, `conn3_2`, `conn3_3`, `disconn3_1`, `disconn3_2`). -/
theorem exists_isPermEquivalent_sec21_order3 (A : PosetMatrix 3) :
    ∃ B ∈ sec21Order3List, IsPermEquivalent A B := by
  rcases posetMatrix3_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨conn3_1, by simp [sec21Order3List], .refl _⟩
  · exact ⟨conn3_2, by simp [sec21Order3List], .refl _⟩
  · exact ⟨conn3_3, by simp [sec21Order3List], .refl _⟩
  · exact ⟨disconn3_1, by simp [sec21Order3List], .refl _⟩
  · exact ⟨disconn3_2, by simp [sec21Order3List], .refl _⟩
  · exact ⟨disconn3_2, by simp [sec21Order3List], isPermEquivalent_disconn3_2'_disconn3_2⟩
  · exact ⟨disconn3_2, by simp [sec21Order3List],
      isPermEquivalent_iff_exists_perm.mpr
        ⟨Equiv.swap 1 2, by ext r c; fin_cases r <;> fin_cases c <;> decide⟩⟩

/-! ### 3. Operad Construction of All `4 × 4` Poset Matrices -/

/-- Connected `4 × 4` poset matrix `conn4_1`: `1 0 0 0; 1 1 0 0; 1 1 1 0; 1 1 0 1`. -/
@[expose] def conn4_1 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_2`: `1 0 0 0; 0 1 0 0; 1 1 1 0; 1 1 1 1`. -/
@[expose] def conn4_2 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_3`: `1 0 0 0; 1 1 0 0; 1 1 1 0; 1 1 1 1` (`4`-chain). -/
@[expose] def conn4_3 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1
    | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_4`: `1 0 0 0; 1 1 0 0; 1 0 1 0; 1 1 1 1` (diamond). -/
@[expose] def conn4_4 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_5`: `1 0 0 0; 0 1 0 0; 1 1 1 0; 1 1 0 1` (`K_{2,2}`). -/
@[expose] def conn4_5 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_6`: `1 0 0 0; 1 1 0 0; 1 0 1 0; 1 0 0 1` (`K_{1,3}`). -/
@[expose] def conn4_6 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_7`: `1 0 0 0; 0 1 0 0; 0 0 1 0; 1 1 1 1` (dual claw). -/
@[expose] def conn4_7 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_8`: `1 0 0 0; 1 1 0 0; 0 0 1 0; 1 1 1 1`. -/
@[expose] def conn4_8 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_9`: `1 0 0 0; 1 1 0 0; 1 1 1 0; 1 0 0 1`. -/
@[expose] def conn4_9 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Connected `4 × 4` poset matrix `conn4_10`: `1 0 0 0; 0 1 0 0; 1 1 1 0; 1 0 0 1` (`4`-fence). -/
@[expose] def conn4_10 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Disconnected `4 × 4` poset matrix `disconn4_1`: `1 0 0 0; 1 1 0 0; 0 0 1 0; 0 0 1 1`. -/
@[expose] def disconn4_1 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 2 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Disconnected `4 × 4` poset matrix `disconn4_2`: `1 0 0 0; 0 1 0 0; 0 0 1 0; 0 0 0 1`. -/
@[expose] def disconn4_2 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Disconnected `4 × 4` poset matrix `disconn4_3`: `1 0 0 0; 0 1 0 0; 0 0 1 0; 0 0 1 1`. -/
@[expose] def disconn4_3 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Disconnected `4 × 4` poset matrix `disconn4_4`: `1 0 0 0; 1 1 0 0; 1 1 1 0; 0 0 0 1`. -/
@[expose] def disconn4_4 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Disconnected `4 × 4` poset matrix `disconn4_5`: `1 0 0 0; 0 1 0 0; 0 0 1 0; 0 1 1 1`. -/
@[expose] def disconn4_5 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Disconnected `4 × 4` poset matrix `disconn4_6`: `1 0 0 0; 0 1 0 0; 0 1 1 0; 0 1 0 1`. -/
@[expose] def disconn4_6 : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 1 | 2, 2 | 3, 1 | 3, 3 => 1 | _, _ => 0, by decide⟩

theorem conn4_1_eq_posetBox : posetBox conn3_1 2 (.antichain 2) = conn4_1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_2_eq_posetBox : posetBox conn3_2 2 (.chain 2) = conn4_2 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_3_eq_posetBox : posetBox conn3_1 0 (.chain 2) = conn4_3 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_4_eq_posetBox : posetBox (.chain 2) 0 conn3_3 = conn4_4 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_5_eq_posetBox : posetBox conn3_3 0 (.antichain 2) = conn4_5 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_6_eq_posetBox : posetBox conn3_3 1 (.antichain 2) = conn4_6 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_7_eq_posetBox : posetBox conn3_2 0 (.antichain 2) = conn4_7 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_8_eq_posetBox : posetBox conn3_2 0 (.chain 2) = conn4_8 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_9_eq_posetBox : posetBox conn3_3 1 (.chain 2) = conn4_9 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem conn4_10_eq_posetComp10 : posetComp10 conn3_3 1 (.chain 2) = conn4_10 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn4_1_eq_posetBox : posetBox disconn3_2 2 (.chain 2) = disconn4_1 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn4_2_eq_posetBox : posetBox disconn3_1 0 (.antichain 2) = disconn4_2 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn4_3_eq_posetBox : posetBox disconn3_2' 0 (.antichain 2) = disconn4_3 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn4_4_eq_posetBox : posetBox disconn3_2 0 (.chain 2) = disconn4_4 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn4_5_eq_posetBox : posetBox disconn3_2' 1 (.antichain 2) = disconn4_5 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide
theorem disconn4_6_eq_posetBox : posetBox disconn3_2' 2 (.antichain 2) = disconn4_6 := by
  ext r c; fin_cases r <;> fin_cases c <;> decide

theorem isConnectedPosetMatrix_conn4_1 : IsConnectedPosetMatrix conn4_1 := by decide
theorem isConnectedPosetMatrix_conn4_2 : IsConnectedPosetMatrix conn4_2 := by decide
theorem isConnectedPosetMatrix_conn4_3 : IsConnectedPosetMatrix conn4_3 := by decide
theorem isConnectedPosetMatrix_conn4_4 : IsConnectedPosetMatrix conn4_4 := by decide
theorem isConnectedPosetMatrix_conn4_5 : IsConnectedPosetMatrix conn4_5 := by decide
theorem isConnectedPosetMatrix_conn4_6 : IsConnectedPosetMatrix conn4_6 := by decide
theorem isConnectedPosetMatrix_conn4_7 : IsConnectedPosetMatrix conn4_7 := by decide
theorem isConnectedPosetMatrix_conn4_8 : IsConnectedPosetMatrix conn4_8 := by decide
theorem isConnectedPosetMatrix_conn4_9 : IsConnectedPosetMatrix conn4_9 := by decide
theorem isConnectedPosetMatrix_conn4_10 : IsConnectedPosetMatrix conn4_10 := by decide
theorem isDisconnectedPosetMatrix_disconn4_1 : IsDisconnectedPosetMatrix disconn4_1 := by decide
theorem isDisconnectedPosetMatrix_disconn4_2 : IsDisconnectedPosetMatrix disconn4_2 := by decide
theorem isDisconnectedPosetMatrix_disconn4_3 : IsDisconnectedPosetMatrix disconn4_3 := by decide
theorem isDisconnectedPosetMatrix_disconn4_4 : IsDisconnectedPosetMatrix disconn4_4 := by decide
theorem isDisconnectedPosetMatrix_disconn4_5 : IsDisconnectedPosetMatrix disconn4_5 := by decide
theorem isDisconnectedPosetMatrix_disconn4_6 : IsDisconnectedPosetMatrix disconn4_6 := by decide

/-- Representative list of all `16` (`10` connected + `6` disconnected) `4 × 4` poset matrices up
to permutation equivalence. -/
@[expose] def sec21Order4List : List (PosetMatrix 4) :=
  [conn4_1, conn4_2, conn4_3, conn4_4, conn4_5, conn4_6, conn4_7, conn4_8, conn4_9, conn4_10,
    disconn4_1, disconn4_2, disconn4_3, disconn4_4, disconn4_5, disconn4_6]

theorem sec21Order4List_def :
    sec21Order4List = [conn4_1, conn4_2, conn4_3, conn4_4, conn4_5, conn4_6, conn4_7, conn4_8,
      conn4_9, conn4_10, disconn4_1, disconn4_2, disconn4_3, disconn4_4, disconn4_5, disconn4_6] :=
  rfl

/-- All `16` `4 × 4` representatives are pairwise non-permutation-equivalent. -/
theorem pairwise_not_isPermEquivalent_sec21Order4 :
    sec21Order4List.Pairwise fun A B ↦ ¬ IsPermEquivalent A B :=
  pairwise_not_isPermEquivalent_of_nodup_map sec21Order4List (by decide)

private def lower4Mat (b10 b20 b21 b30 b31 b32 : Bool) : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
    | 1, 0 => if b10 then 1 else 0 | 2, 0 => if b20 then 1 else 0 | 2, 1 => if b21 then 1 else 0
    | 3, 0 => if b30 then 1 else 0 | 3, 1 => if b31 then 1 else 0 | 3, 2 => if b32 then 1 else 0
    | _, _ => 0

private theorem toMatrix_eq_lower4Mat (A : PosetMatrix 4) :
    A.toMatrix = lower4Mat (A 1 0 == 1) (A 2 0 == 1) (A 2 1 == 1)
      (A 3 0 == 1) (A 3 1 == 1) (A 3 2 == 1) := by
  have hb {r c : Fin 4} : (if (A r c == 1) = true then 1 else 0) = A r c := by
    rcases A.apply_eq_zero_or_one r c with h | h <;> simp [h]
  ext r c
  fin_cases r <;> fin_cases c <;>
    first | exact A.apply_diag _ | exact A.apply_eq_zero_of_lt (by decide) | exact hb.symm

private def isTransLower4 (b10 b20 b21 b30 b31 b32 : Bool) : Bool :=
  (!(b21 && b10) || b20) && (!(b31 && b10) || b30) &&
    (!(b32 && b20) || b30) && (!(b32 && b21) || b31)

private theorem isTransLower4_of_posetMatrix (A : PosetMatrix 4) :
    isTransLower4 (A 1 0 == 1) (A 2 0 == 1) (A 2 1 == 1)
      (A 3 0 == 1) (A 3 1 == 1) (A 3 2 == 1) = true := by
  have ht {i j k : Fin 4} : (!((A i j == 1) && (A j k == 1)) || (A i k == 1)) = true := by
    by_cases hij : A i j = 1
    · by_cases hjk : A j k = 1
      · simp [hij, hjk, A.trans hij hjk]
      · simp [hij, hjk]
    · simp [hij]
  simp only [isTransLower4, Bool.and_eq_true]
  exact ⟨⟨⟨ht, ht⟩, ht⟩, ht⟩

private def perms4List : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 2 3, Equiv.swap 1 3, Equiv.swap 0 3].flatMap fun τ ↦
    ([1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1] :
        List (Equiv.Perm (Fin 4))).map fun σ ↦ τ * σ

private def eqSubmatrix4 (M : Matrix (Fin 4) (Fin 4) ℕ) (B : PosetMatrix 4)
    (σ : Equiv.Perm (Fin 4)) : Bool :=
  (M 0 1 == B (σ 0) (σ 1)) && (M 0 2 == B (σ 0) (σ 2)) && (M 0 3 == B (σ 0) (σ 3)) &&
    (M 1 0 == B (σ 1) (σ 0)) && (M 1 2 == B (σ 1) (σ 2)) && (M 1 3 == B (σ 1) (σ 3)) &&
    (M 2 0 == B (σ 2) (σ 0)) && (M 2 1 == B (σ 2) (σ 1)) && (M 2 3 == B (σ 2) (σ 3)) &&
    (M 3 0 == B (σ 3) (σ 0)) && (M 3 1 == B (σ 3) (σ 1)) && (M 3 2 == B (σ 3) (σ 2))

private theorem lower4Mat_eq_submatrix_of_eqSubmatrix4
    {b10 b20 b21 b30 b31 b32 : Bool} {B : PosetMatrix 4} {σ : Equiv.Perm (Fin 4)}
    (h : eqSubmatrix4 (lower4Mat b10 b20 b21 b30 b31 b32) B σ = true) :
    lower4Mat b10 b20 b21 b30 b31 b32 = B.toMatrix.submatrix σ σ := by
  simp only [eqSubmatrix4, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h10⟩, h12⟩, h13⟩, h20⟩, h21⟩, h23⟩, h30⟩, h31⟩, h32⟩
  ext r c
  fin_cases r <;> fin_cases c <;>
    first | exact (B.apply_diag _).symm | assumption

private theorem lower4Mat_exists_perm :
    ∀ b10 b20 b21 b30 b31 b32 : Bool,
      isTransLower4 b10 b20 b21 b30 b31 b32 = true →
        (sec21Order4List.any fun B ↦
          perms4List.any fun σ ↦
            eqSubmatrix4 (lower4Mat b10 b20 b21 b30 b31 b32) B σ) = true := by decide

/-- Every `4 × 4` poset matrix is permutation equivalent to one of the `16` operad-generated
representatives (`conn4_1`–`conn4_10`, `disconn4_1`–`disconn4_6`). -/
theorem exists_isPermEquivalent_sec21_order4 (A : PosetMatrix 4) :
    ∃ B ∈ sec21Order4List, IsPermEquivalent A B := by
  have hany := lower4Mat_exists_perm _ _ _ _ _ _ (isTransLower4_of_posetMatrix A)
  obtain ⟨B, hB, hσ_any⟩ := List.any_eq_true.mp hany
  obtain ⟨σ, _, heq⟩ := List.any_eq_true.mp hσ_any
  exact ⟨B, hB, isPermEquivalent_iff_exists_perm.mpr
    ⟨σ, (toMatrix_eq_lower4Mat A).trans (lower4Mat_eq_submatrix_of_eqSubmatrix4 heq)⟩⟩

private theorem posetBox_ne_of_out_pair {n m : ℕ} {A : PosetMatrix n} {i : Fin n}
    {B : PosetMatrix m} {C : PosetMatrix (n + m - 1)}
    (r₁ c₁ r₂ c₂ : Fin (n + m - 1))
    (h₁ : ¬ (i.1 ≤ r₁.1 ∧ r₁.1 < i.1 + m ∧ i.1 ≤ c₁.1 ∧ c₁.1 < i.1 + m))
    (h₂ : ¬ (i.1 ≤ r₂.1 ∧ r₂.1 < i.1 + m ∧ i.1 ≤ c₂.1 ∧ c₂.1 < i.1 + m))
    (hp : boxProj i m r₁ = boxProj i m r₂) (hq : boxProj i m c₁ = boxProj i m c₂)
    (hne : C r₁ c₁ ≠ C r₂ c₂) : posetBox A i B ≠ C := fun h ↦ hne <| by
  have e₁ : posetBox A i B r₁ c₁ = C r₁ c₁ := congr_arg (fun M : PosetMatrix _ ↦ M r₁ c₁) h
  have e₂ : posetBox A i B r₂ c₂ = C r₂ c₂ := congr_arg (fun M : PosetMatrix _ ↦ M r₂ c₂) h
  rw [← e₁, ← e₂, posetBox_apply_of_not_mid A i B h₁, posetBox_apply_of_not_mid A i B h₂]
  exact A.apply_congr (congr_arg Fin.val hp) (congr_arg Fin.val hq)

/-- The `4`-fence poset matrix `conn4_10` cannot be obtained via any nontrivial modular box
composition `posetBox A i B` of a `3 × 3` and a `2 × 2` poset matrix in either order, explaining why
maximal-element grafting `posetComp10` is required to generate `conn4_10`. -/
theorem conn4_10_not_posetBox :
    (∀ (A : PosetMatrix 3) (i : Fin 3) (B : PosetMatrix 2), posetBox A i B ≠ conn4_10) ∧
      (∀ (A : PosetMatrix 2) (i : Fin 2) (B : PosetMatrix 3), posetBox A i B ≠ conn4_10) := by
  refine ⟨fun A i B ↦ ?_, fun A i B ↦ ?_⟩
  · fin_cases i
    · exact posetBox_ne_of_out_pair 3 0 3 1 (by decide) (by decide) rfl rfl (by decide)
    · exact posetBox_ne_of_out_pair 1 0 2 0 (by decide) (by decide) rfl rfl (by decide)
    · exact posetBox_ne_of_out_pair 2 1 3 1 (by decide) (by decide) rfl rfl (by decide)
  · fin_cases i
    · exact posetBox_ne_of_out_pair 3 0 3 1 (by decide) (by decide) rfl rfl (by decide)
    · exact posetBox_ne_of_out_pair 1 0 2 0 (by decide) (by decide) rfl rfl (by decide)

/-! ### 4. Insertion-Point Invariance for Totally Connected Subposets -/

/-- Order embedding of the contiguous index interval `[d, k)` (`1`-indexed `{d + 1, …, k}`) into
`Fin n`. -/
@[expose] def intervalOrderEmb (d k n : ℕ) (hdk : d ≤ k) (hkn : k ≤ n) :
    Fin (k - d) ↪o Fin n where
  toFun x := ⟨d + x.1, by omega⟩
  inj' x₁ x₂ h := Fin.ext (by
    have hval : d + x₁.1 = d + x₂.1 := congr_arg Fin.val h; omega)
  map_rel_iff' := fun {x₁ x₂} ↦ by change d + x₁.1 ≤ d + x₂.1 ↔ x₁.1 ≤ x₂.1; omega

@[simp, grind =] theorem intervalOrderEmb_apply (d k n : ℕ) (hdk : d ≤ k) (hkn : k ≤ n)
    (x : Fin (k - d)) : intervalOrderEmb d k n hdk hkn x = ⟨d + x.1, by omega⟩ := rfl

private theorem eq_of_forall_succ_eq {f : ℕ → ℕ} {d k : ℕ}
    (hadj : ∀ p : ℕ, d ≤ p → p + 1 < k → f p = f (p + 1)) :
    ∀ a b : ℕ, d ≤ a → a < k → d ≤ b → b < k → f a = f b := by
  have hle : ∀ b a : ℕ, d ≤ a → a ≤ b → b < k → f a = f b := by
    intro b
    induction b with
    | zero => intro a _ hab _; cases Nat.eq_zero_of_le_zero hab; rfl
    | succ b ih =>
      intro a hda hab hbk
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · exact (ih a hda (by omega) (by omega)).trans (hadj b (by omega) hbk)
  intro a b hda hak hdb hbk
  rcases le_total a b with hab | hba
  · exact hle b a hda hab hbk
  · exact (hle a b hdb hba hak).symm

private theorem row_eq_of_adj_eq {n d k : ℕ} (A : PosetMatrix n) (hkn : k ≤ n)
    (hrows : ∀ (p : ℕ) (_ : d + p + 1 < k), ∀ c : Fin n, c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c)
    {r₁ r₂ c : Fin n} (hr₁d : d ≤ r₁.1) (hr₁k : r₁.1 < k)
    (hr₂d : d ≤ r₂.1) (hr₂k : r₂.1 < k) (hc : c.1 < d) : A r₁ c = A r₂ c := by
  let f : ℕ → ℕ := fun q ↦ if hq : q < n then A ⟨q, hq⟩ c else 0
  have hf := eq_of_forall_succ_eq (f := f) (d := d) (k := k) fun q hdq hqk ↦ by
    simp only [f, show q < n by omega, show q + 1 < n by omega, ↓reduceDIte]
    convert hrows (q - d) (by omega) c hc using 2 <;> exact Fin.ext (by dsimp; omega)
  simpa [f, r₁.2, r₂.2] using hf r₁.1 r₂.1 hr₁d hr₁k hr₂d hr₂k

private theorem col_eq_of_adj_eq {n d k : ℕ} (A : PosetMatrix n) (hkn : k ≤ n)
    (hcols : ∀ (p : ℕ) (_ : d + p + 1 < k), ∀ r : Fin n, k ≤ r.1 →
      A r ⟨d + p, by omega⟩ = A r ⟨d + p + 1, by omega⟩)
    {r c₁ c₂ : Fin n} (hr : k ≤ r.1) (hc₁d : d ≤ c₁.1) (hc₁k : c₁.1 < k)
    (hc₂d : d ≤ c₂.1) (hc₂k : c₂.1 < k) : A r c₁ = A r c₂ := by
  let g : ℕ → ℕ := fun q ↦ if hq : q < n then A r ⟨q, hq⟩ else 0
  have hg := eq_of_forall_succ_eq (f := g) (d := d) (k := k) fun q hdq hqk ↦ by
    simp only [g, show q < n by omega, show q + 1 < n by omega, ↓reduceDIte]
    convert hcols (q - d) (by omega) r hr using 2 <;> exact Fin.ext (by dsimp; omega)
  simpa [g, c₁.2, c₂.2] using hg c₁.1 c₂.1 hc₁d hc₁k hc₂d hc₂k

private theorem ne_of_apply_ne {n : ℕ} {M N : PosetMatrix n} (r c : Fin n) (h : M r c ≠ N r c) :
    M ≠ N :=
  fun heq ↦ h (congr_arg (fun X : PosetMatrix n ↦ X r c) heq)

private theorem posetBox_apply_mid_interval_of_totallyConnected {n m d k : ℕ}
    {A : PosetMatrix n} {B : PosetMatrix m} (hB : IsTotallyConnected B)
    (hdk : d ≤ k) (hkn : k ≤ n)
    (hsub : IsTotallyConnected (A.subposet (intervalOrderEmb d k n hdk hkn)))
    {i : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k)
    {x y : Fin (n + m - 1)} (hxd : d ≤ x.1) (hxk : x.1 < k + m - 1)
    (hyd : d ≤ y.1) (hyk : y.1 < k + m - 1) :
    posetBox A i B x y = if y ≤ x then 1 else 0 := by
  by_cases hyx : y ≤ x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyx h]
    have hyx' : y.1 ≤ x.1 := hyx
    by_cases hmid : i.1 ≤ x.1 ∧ x.1 < i.1 + m ∧ i.1 ≤ y.1 ∧ y.1 < i.1 + m
    · rw [posetBox_apply_mid A i B hmid.1 hmid.2.1 hmid.2.2.1 hmid.2.2.2]
      exact hB _ _ (by rw [Fin.le_def]; dsimp; omega)
    · rw [posetBox_apply_of_not_mid A i B hmid]
      have hbx_lo : d ≤ (boxProj i m x).1 := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hbx_hi : (boxProj i m x).1 < k := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hby_lo : d ≤ (boxProj i m y).1 := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hby_hi : (boxProj i m y).1 < k := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hbyx : (boxProj i m y).1 ≤ (boxProj i m x).1 := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hsub_xy := hsub ⟨(boxProj i m x).1 - d, by omega⟩ ⟨(boxProj i m y).1 - d, by omega⟩
        (by rw [Fin.le_def]; dsimp; omega)
      simp only [PosetMatrix.subposet_apply, intervalOrderEmb_apply] at hsub_xy
      exact (A.apply_congr (by dsimp; omega) (by dsimp; omega)).trans hsub_xy
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
    exact (posetBox A i B).apply_eq_zero_of_lt (lt_of_not_ge hyx)

private theorem posetBox_eq_outside_interval {n m d k : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hrows : ∀ r₁ r₂ : Fin n, d ≤ r₁.1 → r₁.1 < k → d ≤ r₂.1 → r₂.1 < k →
      ∀ c : Fin n, c.1 < d → A r₁ c = A r₂ c)
    (hcols : ∀ r : Fin n, k ≤ r.1 → ∀ c₁ c₂ : Fin n, d ≤ c₁.1 → c₁.1 < k →
      d ≤ c₂.1 → c₂.1 < k → A r c₁ = A r c₂)
    {i r : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k) (hdr : d ≤ r.1) (hrk : r.1 < k)
    {x y : Fin (n + m - 1)}
    (hout : ¬ (d ≤ x.1 ∧ x.1 < k + m - 1 ∧ d ≤ y.1 ∧ y.1 < k + m - 1)) :
    posetBox A i B x y = posetBox A r B x y := by
  by_cases hyx : y ≤ x
  · have hyx' : y.1 ≤ x.1 := hyx
    rw [posetBox_apply_of_not_mid A i B (by omega), posetBox_apply_of_not_mid A r B (by omega)]
    by_cases hx₁ : x.1 < d
    · exact A.apply_congr
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
    · by_cases hx₂ : x.1 < k + m - 1
      · have hy₁ : y.1 < d := by omega
        have heqy : boxProj i m y = boxProj r m y :=
          Fin.ext (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        rw [← heqy]
        exact hrows (boxProj i m x) (boxProj r m x)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (boxProj i m y)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
      · have heqx : boxProj i m x = boxProj r m x :=
          Fin.ext (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        rw [← heqx]
        by_cases hyM : d ≤ y.1 ∧ y.1 < k + m - 1
        · exact hcols (boxProj i m x)
            (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
            (boxProj i m y) (boxProj r m y)
            (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
            (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
            (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
            (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        · exact A.apply_congr rfl (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
  · rw [(posetBox A i B).apply_eq_zero_of_lt (lt_of_not_ge hyx),
      (posetBox A r B).apply_eq_zero_of_lt (lt_of_not_ge hyx)]

/-- Unified insertion-point invariance for totally connected insertions: if `B` and the principal
subposet `A[[d, k))` are totally connected, the rows of `A` in `[d, k) × [0, d)` are identical, and
the columns of `A` in `[k, n) × [d, k)` are identical, then `posetBox A i B = posetBox A r B` for
all `i, r ∈ [d, k)`. -/
theorem posetBox_eq_of_interval_totallyConnected {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyConnected B) (d k : ℕ) (hdk : d ≤ k) (hkn : k ≤ n)
    (hsub : IsTotallyConnected (A.subposet (intervalOrderEmb d k n hdk hkn)))
    (hrows : ∀ r₁ r₂ : Fin n, d ≤ r₁.1 → r₁.1 < k → d ≤ r₂.1 → r₂.1 < k →
      ∀ c : Fin n, c.1 < d → A r₁ c = A r₂ c)
    (hcols : ∀ r : Fin n, k ≤ r.1 → ∀ c₁ c₂ : Fin n, d ≤ c₁.1 → c₁.1 < k →
      d ≤ c₂.1 → c₂.1 < k → A r c₁ = A r c₂)
    {i r : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k) (hdr : d ≤ r.1) (hrk : r.1 < k) :
    posetBox A i B = posetBox A r B := by
  ext x y
  by_cases hM : d ≤ x.1 ∧ x.1 < k + m - 1 ∧ d ≤ y.1 ∧ y.1 < k + m - 1
  · rw [posetBox_apply_mid_interval_of_totallyConnected hB hdk hkn hsub hdi hik
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2,
      posetBox_apply_mid_interval_of_totallyConnected hB hdk hkn hsub hdr hrk
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2]
  · exact posetBox_eq_outside_interval A B hrows hcols hdi hik hdr hrk hM

/-- Prefix totally connected subposet invariance (`α = [0, k)`, `k ≤ n`, holding for arbitrary `A`
without requiring connectedness of `A` or `1 < k`): adjacent column equality in `[k, n) × [0, k)`
implies `posetBox A i B = posetBox A r B` for all `i, r < k`. -/
theorem thm219_part1 {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyConnected B) (k : ℕ) (hkn : k ≤ n)
    (hsub : IsTotallyConnected (A.subposet (intervalOrderEmb 0 k n (Nat.zero_le k) hkn)))
    (hcols : ∀ (p : ℕ) (hp : p < k - 1), ∀ r : Fin n, k ≤ r.1 →
      A r ⟨p, by omega⟩ = A r ⟨p + 1, by omega⟩)
    {i r : Fin n} (hik : i.1 < k) (hrk : r.1 < k) : posetBox A i B = posetBox A r B :=
  posetBox_eq_of_interval_totallyConnected A B hB 0 k (Nat.zero_le k) hkn hsub
    (fun _ _ _ _ _ _ _ hc ↦ by omega)
    (fun row hrow _ _ hc₁d hc₁k hc₂d hc₂k ↦ col_eq_of_adj_eq A hkn
      (fun p hp rw hrw ↦ by
        convert hcols p (by omega) rw hrw using 2 <;> exact Fin.ext (by dsimp; omega))
      hrow hc₁d hc₁k hc₂d hc₂k)
    (Nat.zero_le _) hik (Nat.zero_le _) hrk

/-- Suffix totally connected subposet invariance (`α = [d, n)`, `d ≤ n`, holding for arbitrary `A`
without requiring connectedness of `A` or `0 < d`): adjacent row equality in `[d, n) × [0, d)`
implies `posetBox A i B = posetBox A r B` for all `i, r ≥ d`. -/
theorem thm219_part2 {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyConnected B) (d : ℕ) (hdn : d ≤ n)
    (hsub : IsTotallyConnected (A.subposet (intervalOrderEmb d n n hdn le_rfl)))
    (hrows : ∀ (p : ℕ) (hp : d + p + 1 < n), ∀ c : Fin n, c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c)
    {i r : Fin n} (hdi : d ≤ i.1) (hdr : d ≤ r.1) : posetBox A i B = posetBox A r B :=
  posetBox_eq_of_interval_totallyConnected A B hB d n hdn le_rfl hsub
    (fun _ _ hr₁d hr₁k hr₂d hr₂k _ hc ↦ row_eq_of_adj_eq A le_rfl hrows hr₁d hr₁k hr₂d hr₂k hc)
    (fun _ hrow _ _ _ _ _ _ ↦ by omega) hdi i.2 hdr r.2

/-- Repaired interior totally connected subposet invariance (`α = [d, k)`, `d ≤ k ≤ n`, holding for
arbitrary `A`): adjacent row equality in `[d, k) × [0, d)` and adjacent column equality in
`[k, n) × [d, k)` imply `posetBox A i B = posetBox A r B` for all `i, r ∈ [d, k)`. -/
theorem thm219_part3_repaired {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyConnected B) (d k : ℕ) (hdk : d ≤ k) (hkn : k ≤ n)
    (hsub : IsTotallyConnected (A.subposet (intervalOrderEmb d k n hdk hkn)))
    (hrows : ∀ (p : ℕ) (hp : d + p + 1 < k), ∀ c : Fin n, c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c)
    (hcols : ∀ (p : ℕ) (hp : d + p + 1 < k), ∀ r : Fin n, k ≤ r.1 →
      A r ⟨d + p, by omega⟩ = A r ⟨d + p + 1, by omega⟩)
    {i r : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k) (hdr : d ≤ r.1) (hrk : r.1 < k) :
    posetBox A i B = posetBox A r B :=
  posetBox_eq_of_interval_totallyConnected A B hB d k hdk hkn hsub
    (fun _ _ hr₁d hr₁k hr₂d hr₂k _ hc ↦ row_eq_of_adj_eq A hkn hrows hr₁d hr₁k hr₂d hr₂k hc)
    (fun _ hrow _ _ hc₁d hc₁k hc₂d hc₂k ↦ col_eq_of_adj_eq A hkn hcols hrow hc₁d hc₁k hc₂d hc₂k)
    hdi hik hdr hrk

/-- Counterexample to the unedited interior-interval condition for totally connected insertions:
for `A = conn4_5`, `B = PosetMatrix.chain 2`, and `0`-indexed interval `[1, 3)` (`1`-indexed
`{2, 3}`), `A` is connected, `B` and `A[[1, 3))` are totally connected, and every entry of
`A[{2, 3} | {0, 1}]` (`1`-indexed `A[{3, 4} | {1, 2}]`) equals `1`, yet
`posetBox A 1 B ≠ posetBox A 2 B`. -/
theorem counterexample_thm219_part3 :
    let A := conn4_5
    let B := PosetMatrix.chain 2
    IsConnectedPosetMatrix A ∧ IsTotallyConnected B ∧
      IsTotallyConnected (A.subposet (intervalOrderEmb 1 3 4 (by omega) (by omega))) ∧
      (∀ r : Fin 4, 2 ≤ r.1 → ∀ c : Fin 4, c.1 < 2 → A r c = 1) ∧
      posetBox A 1 B ≠ posetBox A 2 B := by
  refine ⟨by decide, isTotallyConnected_chain 2, by decide, ?_, ne_of_apply_ne 2 0 (by decide)⟩
  intro r hr c hc; fin_cases r <;> fin_cases c <;> simp at hr hc <;> decide

/-! ### 5. Benchmarks for Totally Connected Subposet Insertions -/

/-- Input `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 1 1 0; 1 1 0 1` illustrating prefix chain
invariance on `{0, 1}` (`1`-indexed `{1, 2}`). -/
@[expose] def example220A : PosetMatrix 4 := conn4_1

/-- Output `5 × 5` poset matrix `1 0 0 0 0; 1 1 0 0 0; 1 1 1 0 0; 1 1 1 1 0; 1 1 1 0 1`. -/
@[expose] def example220C : PosetMatrix 5 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1
    | 4, 0 | 4, 1 | 4, 2 | 4, 4 => 1 | _, _ => 0, by exact isPosetMatrix_of_nested _ (by decide)⟩

theorem posetBox_example220_eq :
    posetBox example220A 0 (.chain 2) = example220C ∧
      posetBox example220A 1 (.chain 2) = example220C := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

theorem posetBox_example220_ne :
    posetBox example220A 0 (.chain 2) ≠ posetBox example220A 2 (.chain 2) ∧
      posetBox example220A 2 (.chain 2) ≠ posetBox example220A 3 (.chain 2) ∧
      posetBox example220A 0 (.chain 2) ≠ posetBox example220A 3 (.chain 2) :=
  ⟨ne_of_apply_ne 4 2 (by decide), ne_of_apply_ne 3 2 (by decide), ne_of_apply_ne 3 2 (by decide)⟩

theorem remark221_properties :
    IsTotallyConnected (example220A.subposet (intervalOrderEmb 0 2 4 (by omega) (by omega))) ∧
      (∀ r : Fin 4, 2 ≤ r.1 → example220A r 0 = example220A r 1) ∧
      IsTotallyConnected (example220A.subposet (intervalOrderEmb 0 3 4 (by omega) (by omega))) ∧
      example220A 3 2 ≠ example220A 3 0 := by
  refine ⟨by decide, ?_, by decide, by decide⟩; intro r hr; fin_cases r <;> simp at hr <;> decide

/-- Input `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 0 0 1 0; 1 1 1 1` contrasting equal-column prefix
`{0, 1}` with unequal-row suffix `{2, 3}`. -/
@[expose] def example222A : PosetMatrix 4 := conn4_8

/-- Output `5 × 5` poset matrix `1 0 0 0 0; 1 1 0 0 0; 1 1 1 0 0; 0 0 0 1 0; 1 1 1 1 1`. -/
@[expose] def example222C : PosetMatrix 5 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 3 | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => 1
    | _, _ => 0, by exact isPosetMatrix_of_nested _ (by decide)⟩

theorem posetBox_example222_eq :
    posetBox example222A 0 (.chain 2) = example222C ∧
      posetBox example222A 1 (.chain 2) = example222C := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

theorem posetBox_example222_ne :
    posetBox example222A 0 (.chain 2) ≠ posetBox example222A 2 (.chain 2) ∧
      posetBox example222A 2 (.chain 2) ≠ posetBox example222A 3 (.chain 2) ∧
      posetBox example222A 0 (.chain 2) ≠ posetBox example222A 3 (.chain 2) :=
  ⟨ne_of_apply_ne 2 0 (by decide), ne_of_apply_ne 3 0 (by decide), ne_of_apply_ne 2 0 (by decide)⟩

theorem remark223_properties :
    IsTotallyConnected (example222A.subposet (intervalOrderEmb 0 2 4 (by omega) (by omega))) ∧
      (∀ r : Fin 4, 2 ≤ r.1 → example222A r 0 = example222A r 1) ∧
      IsTotallyConnected (example222A.subposet (intervalOrderEmb 2 4 4 (by omega) (by omega))) ∧
      example222A 2 0 ≠ example222A 3 0 := by
  refine ⟨by decide, ?_, by decide, by decide⟩; intro r hr; fin_cases r <;> simp at hr <;> decide

/-- Input `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 0 1 0; 1 0 1 1` contrasting equal-row suffix
`{2, 3}` with unequal-column prefix `{0, 1}`. -/
@[expose] def example224A : PosetMatrix 4 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 2 | 3, 3 => 1 | _, _ => 0, by decide⟩

/-- Output `5 × 5` poset matrix `1 0 0 0 0; 1 1 0 0 0; 1 0 1 0 0; 1 0 1 1 0; 1 0 1 1 1`. -/
@[expose] def example224C : PosetMatrix 5 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 0 | 3, 2 | 3, 3 | 4, 0 | 4, 2 | 4, 3 | 4, 4 => 1
    | _, _ => 0, by exact isPosetMatrix_of_nested _ (by decide)⟩

theorem posetBox_example224_eq :
    posetBox example224A 2 (.chain 2) = example224C ∧
      posetBox example224A 3 (.chain 2) = example224C := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

theorem posetBox_example224_ne :
    posetBox example224A 2 (.chain 2) ≠ posetBox example224A 0 (.chain 2) ∧
      posetBox example224A 0 (.chain 2) ≠ posetBox example224A 1 (.chain 2) ∧
      posetBox example224A 2 (.chain 2) ≠ posetBox example224A 1 (.chain 2) :=
  ⟨ne_of_apply_ne 2 1 (by decide), ne_of_apply_ne 3 1 (by decide), ne_of_apply_ne 2 1 (by decide)⟩

theorem remark225_properties :
    IsTotallyConnected (example224A.subposet (intervalOrderEmb 2 4 4 (by omega) (by omega))) ∧
      (∀ c : Fin 4, c.1 < 2 → example224A 2 c = example224A 3 c) ∧
      IsTotallyConnected (example224A.subposet (intervalOrderEmb 0 2 4 (by omega) (by omega))) ∧
      example224A 2 0 ≠ example224A 2 1 := by
  refine ⟨by decide, ?_, by decide, by decide⟩; intro c hc; fin_cases c <;> simp at hc <;> decide

/-! ### 6. Insertion-Point Invariance for Totally Disconnected Subposets -/

private theorem posetBox_apply_mid_interval_of_totallyDisconnected {n m d k : ℕ}
    {A : PosetMatrix n} {B : PosetMatrix m} (hB : IsTotallyDisconnected B)
    (hdk : d ≤ k) (hkn : k ≤ n)
    (hsub : IsTotallyDisconnected (A.subposet (intervalOrderEmb d k n hdk hkn)))
    {i : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k)
    {x y : Fin (n + m - 1)} (hxd : d ≤ x.1) (hxk : x.1 < k + m - 1)
    (hyd : d ≤ y.1) (hyk : y.1 < k + m - 1) :
    posetBox A i B x y = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    have hval_ne : x.1 ≠ y.1 := fun hv ↦ hxy (Fin.ext hv)
    by_cases hmid : i.1 ≤ x.1 ∧ x.1 < i.1 + m ∧ i.1 ≤ y.1 ∧ y.1 < i.1 + m
    · rw [posetBox_apply_mid A i B hmid.1 hmid.2.1 hmid.2.2.1 hmid.2.2.2]
      exact hB _ _ fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp at hv; omega
    · rw [posetBox_apply_of_not_mid A i B hmid]
      have hbx_lo : d ≤ (boxProj i m x).1 := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hbx_hi : (boxProj i m x).1 < k := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hby_lo : d ≤ (boxProj i m y).1 := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hby_hi : (boxProj i m y).1 < k := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hb_ne : (boxProj i m x).1 ≠ (boxProj i m y).1 := by
        simp only [boxProj_val_eq_if]; split_ifs <;> omega
      have hsub_xy := hsub ⟨(boxProj i m x).1 - d, by omega⟩ ⟨(boxProj i m y).1 - d, by omega⟩
        fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp at hv; omega
      simp only [PosetMatrix.subposet_apply, intervalOrderEmb_apply] at hsub_xy
      exact (A.apply_congr (by dsimp; omega) (by dsimp; omega)).trans hsub_xy

/-- Unified insertion-point invariance for totally disconnected insertions: if `B` and the principal
subposet `A[[d, k))` are totally disconnected, the rows of `A` in `[d, k) × [0, d)` are identical,
and the columns of `A` in `[k, n) × [d, k)` are identical, then `posetBox A i B = posetBox A r B`
for all `i, r ∈ [d, k)`. -/
theorem posetBox_eq_of_interval_totallyDisconnected {n m : ℕ} (A : PosetMatrix n)
    (B : PosetMatrix m) (hB : IsTotallyDisconnected B) (d k : ℕ) (hdk : d ≤ k) (hkn : k ≤ n)
    (hsub : IsTotallyDisconnected (A.subposet (intervalOrderEmb d k n hdk hkn)))
    (hrows : ∀ r₁ r₂ : Fin n, d ≤ r₁.1 → r₁.1 < k → d ≤ r₂.1 → r₂.1 < k →
      ∀ c : Fin n, c.1 < d → A r₁ c = A r₂ c)
    (hcols : ∀ r : Fin n, k ≤ r.1 → ∀ c₁ c₂ : Fin n, d ≤ c₁.1 → c₁.1 < k →
      d ≤ c₂.1 → c₂.1 < k → A r c₁ = A r c₂)
    {i r : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k) (hdr : d ≤ r.1) (hrk : r.1 < k) :
    posetBox A i B = posetBox A r B := by
  ext x y
  by_cases hM : d ≤ x.1 ∧ x.1 < k + m - 1 ∧ d ≤ y.1 ∧ y.1 < k + m - 1
  · rw [posetBox_apply_mid_interval_of_totallyDisconnected hB hdk hkn hsub hdi hik
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2,
      posetBox_apply_mid_interval_of_totallyDisconnected hB hdk hkn hsub hdr hrk
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2]
  · exact posetBox_eq_outside_interval A B hrows hcols hdi hik hdr hrk hM

/-- Prefix totally disconnected subposet invariance (`α = [0, k)`, `k ≤ n`, without requiring
`1 < k`): adjacent column equality in `[k, n) × [0, k)` implies `posetBox A i B = posetBox A r B`
for all `i, r < k`. -/
theorem thm226_part1 {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyDisconnected B) (k : ℕ) (hkn : k ≤ n)
    (hsub : IsTotallyDisconnected (A.subposet (intervalOrderEmb 0 k n (Nat.zero_le k) hkn)))
    (hcols : ∀ (p : ℕ) (hp : p < k - 1), ∀ r : Fin n, k ≤ r.1 →
      A r ⟨p, by omega⟩ = A r ⟨p + 1, by omega⟩)
    {i r : Fin n} (hik : i.1 < k) (hrk : r.1 < k) : posetBox A i B = posetBox A r B :=
  posetBox_eq_of_interval_totallyDisconnected A B hB 0 k (Nat.zero_le k) hkn hsub
    (fun _ _ _ _ _ _ _ hc ↦ by omega)
    (fun row hrow _ _ hc₁d hc₁k hc₂d hc₂k ↦ col_eq_of_adj_eq A hkn
      (fun p hp rw hrw ↦ by
        convert hcols p (by omega) rw hrw using 2 <;> exact Fin.ext (by dsimp; omega))
      hrow hc₁d hc₁k hc₂d hc₂k)
    (Nat.zero_le _) hik (Nat.zero_le _) hrk

/-- Suffix totally disconnected subposet invariance (`α = [d, n)`, `d ≤ n`, without requiring
`0 < d`): adjacent row equality in `[d, n) × [0, d)` implies `posetBox A i B = posetBox A r B` for
all `i, r ≥ d`. -/
theorem thm226_part2 {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyDisconnected B) (d : ℕ) (hdn : d ≤ n)
    (hsub : IsTotallyDisconnected (A.subposet (intervalOrderEmb d n n hdn le_rfl)))
    (hrows : ∀ (p : ℕ) (hp : d + p + 1 < n), ∀ c : Fin n, c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c)
    {i r : Fin n} (hdi : d ≤ i.1) (hdr : d ≤ r.1) : posetBox A i B = posetBox A r B :=
  posetBox_eq_of_interval_totallyDisconnected A B hB d n hdn le_rfl hsub
    (fun _ _ hr₁d hr₁k hr₂d hr₂k _ hc ↦ row_eq_of_adj_eq A le_rfl hrows hr₁d hr₁k hr₂d hr₂k hc)
    (fun _ hrow _ _ _ _ _ _ ↦ by omega) hdi i.2 hdr r.2

/-- Repaired interior totally disconnected subposet invariance (`α = [d, k)`, `d ≤ k ≤ n`):
adjacent row equality in `[d, k) × [0, d)` and adjacent column equality in `[k, n) × [d, k)` imply
`posetBox A i B = posetBox A r B` for all `i, r ∈ [d, k)`. -/
theorem thm226_part3_repaired {n m : ℕ} (A : PosetMatrix n) (B : PosetMatrix m)
    (hB : IsTotallyDisconnected B) (d k : ℕ) (hdk : d ≤ k) (hkn : k ≤ n)
    (hsub : IsTotallyDisconnected (A.subposet (intervalOrderEmb d k n hdk hkn)))
    (hrows : ∀ (p : ℕ) (hp : d + p + 1 < k), ∀ c : Fin n, c.1 < d →
      A ⟨d + p, by omega⟩ c = A ⟨d + p + 1, by omega⟩ c)
    (hcols : ∀ (p : ℕ) (hp : d + p + 1 < k), ∀ r : Fin n, k ≤ r.1 →
      A r ⟨d + p, by omega⟩ = A r ⟨d + p + 1, by omega⟩)
    {i r : Fin n} (hdi : d ≤ i.1) (hik : i.1 < k) (hdr : d ≤ r.1) (hrk : r.1 < k) :
    posetBox A i B = posetBox A r B :=
  posetBox_eq_of_interval_totallyDisconnected A B hB d k hdk hkn hsub
    (fun _ _ hr₁d hr₁k hr₂d hr₂k _ hc ↦ row_eq_of_adj_eq A hkn hrows hr₁d hr₁k hr₂d hr₂k hc)
    (fun _ hrow _ _ hc₁d hc₁k hc₂d hc₂k ↦ col_eq_of_adj_eq A hkn hcols hrow hc₁d hc₁k hc₂d hc₂k)
    hdi hik hdr hrk

/-- Counterexample to the unedited interior-interval condition for totally disconnected insertions:
for `A = disconn4_1`, `B = PosetMatrix.antichain 2`, and `0`-indexed interval `[1, 3)` (`1`-indexed
`{2, 3}`), `B` and `A[[1, 3))` are totally disconnected, and every entry of `A[{2, 3} | {0, 1}]`
(`1`-indexed `A[{3, 4} | {1, 2}]`) equals `0`, yet `posetBox A 1 B ≠ posetBox A 2 B`. -/
theorem counterexample_thm226_part3 :
    let A := disconn4_1
    let B := PosetMatrix.antichain 2
    IsTotallyDisconnected B ∧
      IsTotallyDisconnected (A.subposet (intervalOrderEmb 1 3 4 (by omega) (by omega))) ∧
      (∀ r : Fin 4, 2 ≤ r.1 → ∀ c : Fin 4, c.1 < 2 → A r c = 0) ∧
      posetBox A 1 B ≠ posetBox A 2 B := by
  refine ⟨isTotallyDisconnected_antichain 2, by decide, ?_, ne_of_apply_ne 2 0 (by decide)⟩
  intro r hr c hc; fin_cases r <;> fin_cases c <;> simp at hr hc <;> decide

/-! ### 7. Benchmarks for Totally Disconnected Subposet Insertions -/

/-- Input `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 1 1 1 0; 1 1 0 1` illustrating suffix antichain
invariance on `{2, 3}` (`1`-indexed `{3, 4}`). -/
@[expose] def example227A : PosetMatrix 4 := conn4_1

/-- Output `5 × 5` poset matrix `1 0 0 0 0; 1 1 0 0 0; 1 1 1 0 0; 1 1 0 1 0; 1 1 0 0 1`. -/
@[expose] def example227C : PosetMatrix 5 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 3 | 4, 0 | 4, 1 | 4, 4 => 1
    | _, _ => 0, by exact isPosetMatrix_of_nested _ (by decide)⟩

theorem posetBox_example227_eq :
    posetBox example227A 2 (.antichain 2) = example227C ∧
      posetBox example227A 3 (.antichain 2) = example227C := by
  constructor <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

theorem posetBox_example227_ne :
    posetBox example227A 0 (.antichain 2) ≠ posetBox example227A 1 (.antichain 2) ∧
      posetBox example227A 1 (.antichain 2) ≠ posetBox example227A 3 (.antichain 2) ∧
      posetBox example227A 0 (.antichain 2) ≠ posetBox example227A 3 (.antichain 2) :=
  ⟨ne_of_apply_ne 1 0 (by decide), ne_of_apply_ne 2 1 (by decide), ne_of_apply_ne 1 0 (by decide)⟩

theorem remark228_properties :
    IsTotallyDisconnected (example227A.subposet (intervalOrderEmb 2 4 4 (by omega) (by omega))) ∧
      (∀ c : Fin 4, c.1 < 2 → example227A 2 c = example227A 3 c) := by
  refine ⟨by decide, ?_⟩; intro c hc; fin_cases c <;> simp at hc <;> decide

/-- Input `4 × 4` poset matrix `1 0 0 0; 0 1 0 0; 0 0 1 0; 1 1 1 1` illustrating prefix antichain
invariance on `{0, 1, 2}` (`1`-indexed `{1, 2, 3}`). -/
@[expose] def example229A : PosetMatrix 4 := conn4_7

/-- Output `5 × 5` poset matrix `1 0 0 0 0; 0 1 0 0 0; 0 0 1 0 0; 0 0 0 1 0; 1 1 1 1 1`. -/
@[expose] def example229C : PosetMatrix 5 :=
  ⟨Matrix.of fun r c ↦ match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => 1
    | _, _ => 0, by exact isPosetMatrix_of_nested _ (by decide)⟩

theorem posetBox_example229_eq :
    posetBox example229A 0 (.antichain 2) = example229C ∧
      posetBox example229A 1 (.antichain 2) = example229C ∧
      posetBox example229A 2 (.antichain 2) = example229C := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext r c; fin_cases r <;> fin_cases c <;> decide)

theorem posetBox_example229_ne :
    posetBox example229A 0 (.antichain 2) ≠ posetBox example229A 3 (.antichain 2) :=
  ne_of_apply_ne 3 0 (by decide)

theorem remark230_properties :
    IsTotallyDisconnected (example229A.subposet (intervalOrderEmb 0 3 4 (by omega) (by omega))) ∧
      example229A 3 0 = example229A 3 1 ∧ example229A 3 1 = example229A 3 2 := by decide

end Papers.arxiv_2401_06814
end
