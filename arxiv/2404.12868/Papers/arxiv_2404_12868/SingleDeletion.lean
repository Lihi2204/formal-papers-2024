module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Walter, Omer Sabary, Antonia
   Wachter-Zeh, Eitan Yaakobi, "Coding for Composite DNA to Correct Substitutions, Strand
   Losses, and Deletions", arXiv:2404.12868 (v1), https://arxiv.org/abs/2404.12868v1, DOI:
   https://doi.org/10.1109/ISIT57864.2024.10619202. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_12868/README.md.
-/

public import PaperLib.InformationTheory.Coding.RunCount
public import Papers.arxiv_2404_12868.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Composite DNA Indel Equivalence and Single-Deletion Error Ball Cardinality

This module formalizes Section 5 intro and
Section 5.1 (Theorem 14) of Walter, Sabary, Wachter-Zeh, and Yaakobi (*"Coding for Composite DNA
to Correct Substitutions, Strand Losses, and Deletions"*, `arXiv:2404.12868v1`):
1. **Deletion and indel equivalence**: for $t \le M n$, disjointness of
   $t$-indel error balls $B_t^{\mathbb{ID}}(\mathbf{c}) \cap B_t^{\mathbb{ID}}(\mathbf{c}') =
   \emptyset$ is equivalent to disjointness of $t$-deletion error balls
   $B_t^{\mathbb{D}}(\mathbf{c}) \cap B_t^{\mathbb{D}}(\mathbf{c}') = \emptyset$, yielding
   `isIndelCode_iff_isDelCode` and $A_n^{\mathbb{ID}}(M, t) = A_n^{\mathbb{D}}(M, t)$. We also
   establish exact sharpness of $t \le M n$ (`delBall_eq_empty_of_lt`,
   `disjoint_delBall_and_not_disjoint_indelBall_of_lt`, and the explicit counterexample
   `claimThirteen_counterexample_two_two_five` at $M = 2, n = 2, t = 5$).
2. **Single-deletion error ball cardinality (`\label{sec:deletion}`, Theorem 14)**: the
   row-support set `rowSupportSet` ($V(\mathbf{x})$), its coordinatewise characterization, the
   exact cardinality formula
   $|B_1^{\mathbb{D}}(\mathbf{x})| = M \sum_{\mathbf{y} \in V(\mathbf{x})} \rho(\mathbf{y})
   \prod_{j=0}^{n-1} \binom{M - 1}{x_j - y_j}$, and a concrete witness at $M = 2, n = 2$.

## Main declarations

* `Papers.arxiv_2404_12868.delBall_subset_indelBall`: inclusion
  $B_t^{\mathbb{D}}(\mathbf{c}) \subseteq B_t^{\mathbb{ID}}(\mathbf{c})$.
* `Papers.arxiv_2404_12868.disjoint_indelBall_iff_disjoint_delBall`,
  `Papers.arxiv_2404_12868.disjoint_indelBall_iff_disjoint_delBall_witness`,
  `Papers.arxiv_2404_12868.isIndelCode_iff_isDelCode`,
  `Papers.arxiv_2404_12868.maxIndelCodeCard_eq_maxDelCodeCard`: equivalence of $t$-indel and
  $t$-deletion error correction for $t \le M n$ and concrete non-vacuity witness at
  $M = 2, n = 2, t = 1$.
* `Papers.arxiv_2404_12868.delBall_eq_empty_of_lt`,
  `Papers.arxiv_2404_12868.not_disjoint_indelBall_of_mul_le`,
  `Papers.arxiv_2404_12868.disjoint_delBall_and_not_disjoint_indelBall_of_lt`,
  `Papers.arxiv_2404_12868.claimThirteen_counterexample_two_two_five`,
  `Papers.arxiv_2404_12868.claimThirteen_unguarded_false`: boundary sharpness, explicit
  counterexample at $M = 2, n = 2, t = 5$, and formal refutation of unguarded Claim 13 when
  $t > M n$.
* `Papers.arxiv_2404_12868.rowSupportSet`, `Papers.arxiv_2404_12868.mem_rowSupportSet_iff`,
  `Papers.arxiv_2404_12868.ncard_delBall_one_eq`,
  `Papers.arxiv_2404_12868.ncard_delBall_one_two_two_witness`: single-deletion ball size
  $|B_1^{\mathbb{D}}(\mathbf{x})|$ and concrete witness.

## Source correspondence

* `isit-composite-dna.tex` (`arXiv:2404.12868v1`):
  * Section 5 (`\label{sec:deletion}`, lines 538–555), Claim 13 (`\label{cla:indel}`, lines
    542–553): `delBall_subset_indelBall`, `disjoint_indelBall_iff_disjoint_delBall`,
    `disjoint_indelBall_iff_disjoint_delBall_witness`, `isIndelCode_iff_isDelCode`,
    `maxIndelCodeCard_eq_maxDelCodeCard`, `claimThirteen_counterexample_two_two_five`,
    `claimThirteen_unguarded_false`.
  * Section 5.1 (lines 557–575), Theorem 14: `rowSupportSet`, `mem_rowSupportSet_iff`,
    `ncard_delBall_one_eq`.

## Formalization notes

* Claim 13 (`\label{cla:indel}`, lines 542–547 of `isit-composite-dna.tex` in
  `arXiv:2404.12868v1`) is stated without an upper bound $t \le M n$. When $t > M n$ (witnessed
  at $M = 2, n = 2, t = 5$ in `claimThirteen_counterexample_two_two_five`, refuted in
  `claimThirteen_unguarded_false`, and shown in general in
  `disjoint_delBall_and_not_disjoint_indelBall_of_lt`), $B_t^{\mathbb{D}}(\mathbf{c}) = \emptyset$
  while $B_t^{\mathbb{ID}}(\mathbf{c}) \cap B_t^{\mathbb{ID}}(\mathbf{c}') \neq \emptyset$. See
  `Papers/arxiv_2404_12868/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped List

namespace Papers.arxiv_2404_12868

/-! ### Shared subsequence and row helpers -/

private lemma ofFn_comp_orderEmb_sublist {n m : ℕ} {α : Type*}
    (x : Fin n → α) (f : Fin m ↪o Fin n) :
    List.ofFn (x ∘ f) <+ List.ofFn x := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x ∘ f))).toOrderEmbedding.trans
    (f.trans (Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding), fun i ↦ ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg (fun k : Fin m ↦ x (f k)) (Fin.ext rfl)

private lemma exists_orderEmb_of_sublist_ofFn {n m : ℕ} {α : Type*}
    {w : List α} {x : Fin n → α} (hw : w <+ List.ofFn x) (hm : m ≤ w.length) :
    ∃ ι : Fin m ↪o Fin n, ∀ r : Fin m, x (ι r) = w[r.val] := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  let ι : Fin m ↪o Fin n :=
    (Fin.castLEOrderEmb hm).trans
      (e.trans (Fin.castOrderIso List.length_ofFn).toOrderEmbedding)
  refine ⟨ι, fun r ↦ ?_⟩
  have hget := he (Fin.castLE hm r)
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  have hidx : ι r = ⟨(e (Fin.castLE hm r)).val,
      Nat.lt_of_lt_of_eq (e (Fin.castLE hm r)).isLt List.length_ofFn⟩ :=
    Fin.ext rfl
  rw [hidx]
  exact hget.symm

private lemma mem_delSubBall_zero_iff_sublist {n t : ℕ} (ht : t ≤ n)
    (x : Fin n → ZMod 2) (z : Fin (n - t) → ZMod 2) :
    z ∈ TauCeti.delSubBall x t 0 ↔ List.ofFn z <+ List.ofFn x := by
  rw [TauCeti.mem_delSubBall_def]
  constructor
  · rintro ⟨_, ι, hdist⟩
    have hcomp : x ∘ ι = z := hammingDist_eq_zero.mp (Nat.le_zero.mp hdist)
    exact hcomp ▸ ofFn_comp_orderEmb_sublist x ι
  · intro hsub
    obtain ⟨ι, hι⟩ := exists_orderEmb_of_sublist_ofFn (m := n - t) hsub (by simp)
    have hcomp : x ∘ ι = z := funext fun r ↦ (hι r).trans (by simp)
    exact ⟨ht, ι, by simp [hcomp]⟩

private def insertRow {M' : ℕ} {α : Type*} (k : Fin (M' + 1)) (r0 : α) (rest : Fin M' → α) :
    Fin (M' + 1) → α :=
  fun i ↦ if h : i = k then r0 else
    rest ⟨if i.val < k.val then i.val else i.val - 1, by
      have hik : i.val ≠ k.val := fun hv ↦ h (Fin.ext hv)
      have hi := i.isLt; have hk := k.isLt; split_ifs <;> omega⟩

@[simp]
private lemma insertRow_self {M' : ℕ} {α : Type*} (k : Fin (M' + 1)) (r0 : α)
    (rest : Fin M' → α) : insertRow k r0 rest k = r0 := by simp [insertRow]

@[simp]
private lemma insertRow_succAbove {M' : ℕ} {α : Type*} (k : Fin (M' + 1)) (r0 : α)
    (rest : Fin M' → α) (i' : Fin M') :
    insertRow k r0 rest (k.succAbove i') = rest i' := by
  dsimp only [insertRow]
  split_ifs with h hlt_k
  · exact absurd h (Fin.succAbove_ne k i')
  · rcases lt_or_ge i'.castSucc k with hlt | hle
    · have hval : (k.succAbove i').val = i'.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      congr 1; exact Fin.ext hval
    · have hval : (k.succAbove i').val = i'.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
      have hle' : k.val ≤ i'.val := by simpa [Fin.le_def] using hle
      omega
  · rcases lt_or_ge i'.castSucc k with hlt | hle
    · have hval : (k.succAbove i').val = i'.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      have hlt' : i'.val < k.val := by simpa [Fin.lt_def] using hlt
      omega
    · have hval : (k.succAbove i').val = i'.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
      congr 1; exact Fin.ext (by simp [hval])

private lemma zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

private lemma zmod_two_val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  fin_cases a <;> decide

private lemma colSum_canonicalMatrix {M n : ℕ} (x : Fin n → Fin (M + 1)) :
    Matrix.of (fun (i : Fin M) (j : Fin n) ↦ if i.val < (x j).val then (1 : ZMod 2) else 0) ∈
      matrixSet M n x := by
  intro j
  simp only [Matrix.of_apply]
  have hterm : (∑ i : Fin M, (if i.val < (x j).val then (1 : ZMod 2) else 0).val) =
      ∑ i : Fin M, if i.val < (x j).val then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> decide
  rw [hterm, ← Finset.card_filter]
  have hx : (x j).val ≤ M := Nat.lt_succ_iff.mp (x j).isLt
  have hcard : (Finset.univ.filter fun i : Fin M ↦ i.val < (x j).val).card =
      (Finset.univ : Finset (Fin (x j).val)).card :=
    Finset.card_bij
      (fun (i : Fin M) (hi : i ∈ Finset.univ.filter fun i : Fin M ↦ i.val < (x j).val) ↦
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (x j).val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
  simpa using hcard

/-! ### Equivalence of $t$-indel and $t$-deletion error correction -/

section IndelEquivalence

/-- Every element of the $t$-deletion ball `delBall M n t c` lies in the $t$-indel ball
`indelBall M n t c`. -/
theorem delBall_subset_indelBall (M n t : ℕ) (c : Fin n → Fin (M + 1)) :
    delBall M n t c ⊆ indelBall M n t c := by
  intro R hR
  rw [mem_delBall_iff] at hR
  obtain ⟨X, hX, hsub, hsum⟩ := hR
  refine ⟨X, hX, fun i ↦ n - (R i).length, hsum, fun i ↦ ?_⟩
  have hseq := PaperLib.List.HasInsdelSeq.of_sublist (hsub i)
  rwa [List.length_ofFn] at hseq

private lemma exists_between_sum_eq {ι : Type*} (S : Finset ι) (f g : ι → ℕ)
    (hfg : ∀ i ∈ S, f i ≤ g i) (t : ℕ) (hft : ∑ i ∈ S, f i ≤ t) (htg : t ≤ ∑ i ∈ S, g i) :
    ∃ d : ι → ℕ, (∀ i ∈ S, f i ≤ d i ∧ d i ≤ g i) ∧ ∑ i ∈ S, d i = t := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty] at hft htg ⊢
    exact ⟨f, fun _ hmem ↦ absurd hmem (Finset.notMem_empty _), by omega⟩
  | @insert a S' ha ih =>
    rw [Finset.sum_insert ha] at hft htg
    have hfa_ga : f a ≤ g a := hfg a (Finset.mem_insert_self a S')
    have hfg' : ∀ i ∈ S', f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hsum_le : ∑ i ∈ S', f i ≤ ∑ i ∈ S', g i := Finset.sum_le_sum hfg'
    let da : ℕ := min (g a) (t - ∑ i ∈ S', f i)
    have hda_ge : f a ≤ da := le_min hfa_ga (by omega)
    have hda_le : da ≤ g a := min_le_left _ _
    have hda_le_t : da ≤ t := le_trans (min_le_right _ _) (Nat.sub_le _ _)
    obtain ⟨d', hd'_bounds, hd'_sum⟩ := ih hfg' (t - da) (by omega) (by omega)
    refine ⟨Function.update d' a da, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp [hda_ge, hda_le]
      · have hne : i ≠ a := fun h : i = a ↦ ha (h ▸ hi')
        simpa [Function.update_of_ne hne] using hd'_bounds i hi'
    · rw [Finset.sum_insert ha, Function.update_self]
      have hcongr : ∑ i ∈ S', Function.update d' a da i = ∑ i ∈ S', d' i :=
        Finset.sum_congr rfl fun i hi' ↦
          Function.update_of_ne (fun h : i = a ↦ ha (h ▸ hi')) da d'
      rw [hcongr, hd'_sum]
      omega

/-- For $t \le M n$, two composite vectors $\mathbf{c}, \mathbf{c}' \in [0, M]^n$ have disjoint
$t$-indel error balls if and only if they have disjoint $t$-deletion error balls. -/
theorem disjoint_indelBall_iff_disjoint_delBall {M n t : ℕ} (ht : t ≤ M * n)
    (c c' : Fin n → Fin (M + 1)) :
    Disjoint (indelBall M n t c) (indelBall M n t c') ↔
      Disjoint (delBall M n t c) (delBall M n t c') := by
  constructor
  · exact Disjoint.mono (delBall_subset_indelBall M n t c) (delBall_subset_indelBall M n t c')
  · intro hdisj_del
    by_contra hnot
    rw [Set.not_disjoint_iff] at hnot
    obtain ⟨R, hRc, hRc'⟩ := hnot
    rw [mem_indelBall_iff] at hRc hRc'
    obtain ⟨X, hX, k, hk_sum, hX_seq⟩ := hRc
    obtain ⟨X', hX', k', hk'_sum, hX'_seq⟩ := hRc'
    let s : Fin M → ℕ := fun i ↦ n - List.lcsLength (List.ofFn (X i)) (List.ofFn (X' i))
    have hs_double : ∀ i : Fin M, 2 * s i ≤ k i + k' i := by
      intro i
      have hdist_le := ((hX_seq i).trans (hX'_seq i).symm).insdelDist_le
      have hid :=
        PaperLib.List.insdelDist_add_two_mul_lcsLength (List.ofFn (X i)) (List.ofFn (X' i))
      rw [List.length_ofFn, List.length_ofFn] at hid
      have hlcs_le : List.lcsLength (List.ofFn (X i)) (List.ofFn (X' i)) ≤ n := by
        simpa using List.lcsLength_le_length_left (List.ofFn (X i)) (List.ofFn (X' i))
      dsimp only [s]
      omega
    have hsum_s_le : (∑ i : Fin M, s i) ≤ t := by
      have hmul : 2 * (∑ i : Fin M, s i) ≤ 2 * t := by
        calc 2 * (∑ i : Fin M, s i) = ∑ i : Fin M, 2 * s i := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin M, (k i + k' i) := Finset.sum_le_sum fun i _ ↦ hs_double i
          _ = (∑ i : Fin M, k i) + (∑ i : Fin M, k' i) := Finset.sum_add_distrib
          _ = 2 * t := by rw [hk_sum, hk'_sum]; omega
      omega
    have ht_le_sum_n : t ≤ ∑ _ : Fin M, n := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using ht
    obtain ⟨d, hd_bounds, hd_sum⟩ :=
      exists_between_sum_eq Finset.univ s (fun _ ↦ n) (fun i _ ↦ Nat.sub_le n _) t
        hsum_s_le ht_le_sum_n
    let RD : Fin M → List (ZMod 2) := fun i ↦
      (List.lcs (List.ofFn (X i)) (List.ofFn (X' i))).take (n - d i)
    have hRD_len : ∀ i : Fin M, (RD i).length = n - d i := by
      intro i
      have hsi : n - List.lcsLength (List.ofFn (X i)) (List.ofFn (X' i)) ≤ d i :=
        (hd_bounds i (Finset.mem_univ i)).1
      have hdi : d i ≤ n := (hd_bounds i (Finset.mem_univ i)).2
      have hlen_lcs : (List.lcs (List.ofFn (X i)) (List.ofFn (X' i))).length =
          List.lcsLength (List.ofFn (X i)) (List.ofFn (X' i)) :=
        List.length_lcs _ _
      refine List.length_take_of_le ?_
      rw [hlen_lcs]
      omega
    have hRD_sum : (∑ i : Fin M, (n - (RD i).length)) = t := by
      rw [← hd_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : d i ≤ n := (hd_bounds i (Finset.mem_univ i)).2
      rw [hRD_len i]
      omega
    exact Set.disjoint_left.mp hdisj_del
      ⟨X, hX, fun i ↦ (List.take_sublist _ _).trans (List.lcs_sublist_left _ _), hRD_sum⟩
      ⟨X', hX', fun i ↦ (List.take_sublist _ _).trans (List.lcs_sublist_right _ _), hRD_sum⟩

/-- For $t \le M n$, a code $C \subseteq [0, M]^n$ is $t$-indel-correcting if and only if it is
$t$-deletion-correcting. -/
theorem isIndelCode_iff_isDelCode {M n t : ℕ} (ht : t ≤ M * n)
    (C : Set (Fin n → Fin (M + 1))) :
    IsIndelCode M n t C ↔ IsDelCode M n t C := by
  rw [isIndelCode_iff, isDelCode_iff]
  refine forall₂_congr fun c _ ↦ forall₂_congr fun c' _ ↦ imp_congr_right fun _ ↦ ?_
  exact disjoint_indelBall_iff_disjoint_delBall ht c c'

/-- For $t \le M n$, the maximum cardinality of a $t$-indel-correcting code in $[0, M]^n$ equals
the maximum cardinality of a $t$-deletion-correcting code in $[0, M]^n$. -/
theorem maxIndelCodeCard_eq_maxDelCodeCard {M n t : ℕ} (ht : t ≤ M * n) :
    maxIndelCodeCard M n t = maxDelCodeCard M n t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isIndelCode_card_eq_maxIndelCodeCard M n t
    have hCdel : IsDelCode M n t (C : Set (Fin n → Fin (M + 1))) :=
      (isIndelCode_iff_isDelCode ht (C : Set (Fin n → Fin (M + 1)))).mp hC
    exact hcard ▸ hCdel.card_le_maxDelCodeCard
  · obtain ⟨C, hC, hcard⟩ := exists_isDelCode_card_eq_maxDelCodeCard M n t
    have hCindel : IsIndelCode M n t (C : Set (Fin n → Fin (M + 1))) :=
      (isIndelCode_iff_isDelCode ht (C : Set (Fin n → Fin (M + 1)))).mpr hC
    exact hcard ▸ hCindel.card_le_maxIndelCodeCard

/-- When $t > M n$, no received matrix can be obtained by $t$ deletions from an $M \times n$
matrix, so `delBall M n t x` is empty. -/
theorem delBall_eq_empty_of_lt {M n t : ℕ} (ht : M * n < t) (x : Fin n → Fin (M + 1)) :
    delBall M n t x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro R hR
  rw [mem_delBall_iff] at hR
  obtain ⟨_, _, _, hsum⟩ := hR
  have hle : (∑ i : Fin M, (n - (R i).length)) ≤ M * n := by
    calc (∑ i : Fin M, (n - (R i).length))
        ≤ ∑ _ : Fin M, n := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le n _
      _ = M * n := by simp
  omega

/-- Sharpness of the bound $t \le M n$: whenever $M \ge 1$ and $t \ge M n$, every pair of
composite vectors $\mathbf{c}, \mathbf{c}' \in [0, M]^n$ shares an element in both $t$-insertion
and $t$-indel balls. -/
theorem not_disjoint_indelBall_of_mul_le {M n t : ℕ} (hM : 1 ≤ M) (ht : M * n ≤ t)
    (c c' : Fin n → Fin (M + 1)) :
    ¬ Disjoint (insBall M n t c) (insBall M n t c') ∧
      ¬ Disjoint (indelBall M n t c) (indelBall M n t c') := by
  let X : Matrix (Fin M) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.val < (c j).val then 1 else 0
  let X' : Matrix (Fin M) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.val < (c' j).val then 1 else 0
  have hX : X ∈ matrixSet M n c := colSum_canonicalMatrix c
  have hX' : X' ∈ matrixSet M n c' := colSum_canonicalMatrix c'
  let i₀ : Fin M := ⟨0, hM⟩
  let R : Fin M → List (ZMod 2) := fun i ↦
    if i = i₀ then List.ofFn (X i) ++ List.ofFn (X' i) ++ List.replicate (t - M * n) 0
    else List.ofFn (X i) ++ List.ofFn (X' i)
  have hsubX : ∀ i : Fin M, List.ofFn (X i) <+ R i := by
    intro i
    dsimp only [R]
    split_ifs with hi
    · rw [List.append_assoc]
      exact List.sublist_append_left _ _
    · exact List.sublist_append_left _ _
  have hsubX' : ∀ i : Fin M, List.ofFn (X' i) <+ R i := by
    intro i
    dsimp only [R]
    split_ifs with hi
    · exact (List.sublist_append_right (List.ofFn (X i)) _).trans
        (List.sublist_append_left _ _)
    · exact List.sublist_append_right _ _
  have hlen : ∀ i : Fin M,
      (R i).length - n = n + if i = i₀ then t - M * n else 0 := by
    intro i
    dsimp only [R]
    split_ifs with hi <;> simp
  have hsum : (∑ i : Fin M, ((R i).length - n)) = t := by
    simp_rw [hlen]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ t - M * n)]
    simp only [Finset.mem_univ, ite_true]
    omega
  have hR_ins_c : R ∈ insBall M n t c := mem_insBall_iff.mpr ⟨X, hX, hsubX, hsum⟩
  have hR_ins_c' : R ∈ insBall M n t c' := mem_insBall_iff.mpr ⟨X', hX', hsubX', hsum⟩
  have hsum_indel : (∑ i : Fin M, ((R i).length - (List.ofFn (X i)).length)) = t := by
    simpa [List.length_ofFn] using hsum
  have hsum_indel' : (∑ i : Fin M, ((R i).length - (List.ofFn (X' i)).length)) = t := by
    simpa [List.length_ofFn] using hsum
  have hR_indel_c : R ∈ indelBall M n t c :=
    mem_indelBall_iff.mpr
      ⟨X, hX, fun i ↦ (R i).length - (List.ofFn (X i)).length, hsum_indel,
        fun i ↦ (PaperLib.List.HasInsdelSeq.of_sublist (hsubX i)).symm⟩
  have hR_indel_c' : R ∈ indelBall M n t c' :=
    mem_indelBall_iff.mpr
      ⟨X', hX', fun i ↦ (R i).length - (List.ofFn (X' i)).length, hsum_indel',
        fun i ↦ (PaperLib.List.HasInsdelSeq.of_sublist (hsubX' i)).symm⟩
  exact ⟨Set.not_disjoint_iff.mpr ⟨R, hR_ins_c, hR_ins_c'⟩,
    Set.not_disjoint_iff.mpr ⟨R, hR_indel_c, hR_indel_c'⟩⟩

/-- General failure of the unguarded deletion–indel ball equivalence whenever $M \ge 1$ and
$t > M n$: $B_t^{\mathbb{D}}(\mathbf{c}) \cap B_t^{\mathbb{D}}(\mathbf{c}') = \emptyset$ holds
vacuously for every pair $\mathbf{c}, \mathbf{c}'$, while
$B_t^{\mathbb{ID}}(\mathbf{c}) \cap B_t^{\mathbb{ID}}(\mathbf{c}') \neq \emptyset$. -/
theorem disjoint_delBall_and_not_disjoint_indelBall_of_lt {M n t : ℕ} (hM : 1 ≤ M)
    (ht : M * n < t) (c c' : Fin n → Fin (M + 1)) :
    Disjoint (delBall M n t c) (delBall M n t c') ∧
      ¬ Disjoint (indelBall M n t c) (indelBall M n t c') := by
  refine ⟨?_, (not_disjoint_indelBall_of_mul_le hM ht.le c c').2⟩
  rw [delBall_eq_empty_of_lt ht c, delBall_eq_empty_of_lt ht c']
  exact Set.disjoint_left.mpr fun _ h ↦ absurd h (Set.notMem_empty _)

/-- Explicit counterexample to the unguarded deletion–indel ball equivalence at $M = 2, n = 2,
t = 5 > M n$ with distinct codewords $\mathbf{c} = (0, 0) \neq (0, 1) = \mathbf{c}'$:
the $5$-deletion error balls are empty (hence disjoint), whereas both $5$-insertion and $5$-indel
error balls share the common received matrix `![[0, 0, 1, 0, 0, 0, 0], [0, 0]]`. -/
theorem claimThirteen_counterexample_two_two_five :
    let c : Fin 2 → Fin 3 := ![0, 0]
    let c' : Fin 2 → Fin 3 := ![0, 1]
    c ≠ c' ∧
      Disjoint (delBall 2 2 5 c) (delBall 2 2 5 c') ∧
      ¬ Disjoint (insBall 2 2 5 c) (insBall 2 2 5 c') ∧
      ¬ Disjoint (indelBall 2 2 5 c) (indelBall 2 2 5 c') := by
  intro c c'
  have hne : c ≠ c' := by
    intro h
    have h1 := congrFun h 1
    revert h1
    decide
  have hdel : Disjoint (delBall 2 2 5 c) (delBall 2 2 5 c') :=
    (disjoint_delBall_and_not_disjoint_indelBall_of_lt (by omega) (by omega) c c').1
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![ (![0, 0] : Fin 2 → ZMod 2), ![0, 0] ]
  let X' : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![ (![0, 1] : Fin 2 → ZMod 2), ![0, 0] ]
  let R : Fin 2 → List (ZMod 2) := ![([0, 0, 1, 0, 0, 0, 0] : List (ZMod 2)), [0, 0]]
  have hX : X ∈ matrixSet 2 2 c := by rw [mem_matrixSet_iff]; decide
  have hX' : X' ∈ matrixSet 2 2 c' := by rw [mem_matrixSet_iff]; decide
  have hsub0 : List.ofFn (X 0) <+ R 0 := by decide
  have hsub1 : List.ofFn (X 1) <+ R 1 := by decide
  have hsub0' : List.ofFn (X' 0) <+ R 0 := by decide
  have hsub1' : List.ofFn (X' 1) <+ R 1 := by decide
  have hlenR : (∑ i : Fin 2, ((R i).length - 2)) = 5 := by decide
  have hR_ins_c : R ∈ insBall 2 2 5 c :=
    mem_insBall_iff.mpr ⟨X, hX, fun i ↦ by fin_cases i <;> assumption, hlenR⟩
  have hR_ins_c' : R ∈ insBall 2 2 5 c' :=
    mem_insBall_iff.mpr ⟨X', hX', fun i ↦ by fin_cases i <;> assumption, hlenR⟩
  have hR_indel_c : R ∈ indelBall 2 2 5 c :=
    mem_indelBall_iff.mpr ⟨X, hX, ![5, 0], by decide, fun i ↦ by
      fin_cases i
      · exact (PaperLib.List.HasInsdelSeq.of_sublist hsub0).symm
      · exact (PaperLib.List.HasInsdelSeq.of_sublist hsub1).symm⟩
  have hR_indel_c' : R ∈ indelBall 2 2 5 c' :=
    mem_indelBall_iff.mpr ⟨X', hX', ![5, 0], by decide, fun i ↦ by
      fin_cases i
      · exact (PaperLib.List.HasInsdelSeq.of_sublist hsub0').symm
      · exact (PaperLib.List.HasInsdelSeq.of_sublist hsub1').symm⟩
  exact ⟨hne, hdel, Set.not_disjoint_iff.mpr ⟨R, hR_ins_c, hR_ins_c'⟩,
    Set.not_disjoint_iff.mpr ⟨R, hR_indel_c, hR_indel_c'⟩⟩

/-- Formal refutation of the unguarded Claim 13 when the upper bound
$t \le M n$ is omitted. -/
theorem claimThirteen_unguarded_false :
    ¬ ∀ (M n t : ℕ) (c c' : Fin n → Fin (M + 1)),
      (Disjoint (indelBall M n t c) (indelBall M n t c') ↔
        Disjoint (delBall M n t c) (delBall M n t c')) := by
  intro h
  obtain ⟨_, hdel, _, hindel⟩ := claimThirteen_counterexample_two_two_five
  exact hindel ((h 2 2 5 ![0, 0] ![0, 1]).mpr hdel)

/-- Concrete non-vacuity witness for `disjoint_indelBall_iff_disjoint_delBall`: at
$M = 2, n = 2, t = 1 \le M n$, the distinct composite vectors $\mathbf{c} = (0, 0)$ and
$\mathbf{c}' = (2, 2)$ have disjoint $1$-deletion and $1$-indel error balls. -/
theorem disjoint_indelBall_iff_disjoint_delBall_witness :
    let c : Fin 2 → Fin 3 := ![0, 0]
    let c' : Fin 2 → Fin 3 := ![2, 2]
    c ≠ c' ∧
      1 ≤ 2 * 2 ∧
      Disjoint (delBall 2 2 1 c) (delBall 2 2 1 c') ∧
      Disjoint (indelBall 2 2 1 c) (indelBall 2 2 1 c') := by
  intro c c'
  have hne : c ≠ c' := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  have hdel : Disjoint (delBall 2 2 1 c) (delBall 2 2 1 c') := by
    rw [Set.disjoint_left]
    intro R hRc hRc'
    rw [mem_delBall_iff] at hRc hRc'
    obtain ⟨X, hX, hsub, hsum⟩ := hRc
    obtain ⟨X', hX', hsub', _⟩ := hRc'
    have hX_zero : ∀ j : Fin 2, X 0 j = 0 := by
      intro j
      have hcol := hX j
      rw [Fin.sum_univ_two] at hcol
      have hcj : (c j).val = 0 := by fin_cases j <;> rfl
      have h0v : (0 : ZMod 2).val = 0 := by decide
      exact ZMod.val_injective 2 (by omega)
    have hX'_one : ∀ j : Fin 2, X' 0 j = 1 := by
      intro j
      have hcol := hX' j
      rw [Fin.sum_univ_two] at hcol
      have hc'j : (c' j).val = 2 := by fin_cases j <;> rfl
      have h1v : (1 : ZMod 2).val = 1 := by decide
      have h0_le := zmod_two_val_le_one (X' 0 j)
      have h1_le := zmod_two_val_le_one (X' 1 j)
      exact ZMod.val_injective 2 (by omega)
    have hR0_ne : R 0 ≠ [] := by
      intro hnil
      rw [Fin.sum_univ_two, hnil, List.length_nil] at hsum
      omega
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (R 0) hR0_ne
    have ha0 : a = 0 := by
      have haX : a ∈ List.ofFn (X 0) := List.Sublist.mem ha (hsub 0)
      rw [List.mem_ofFn] at haX
      obtain ⟨j, rfl⟩ := haX
      exact hX_zero j
    have ha1 : a = 1 := by
      have haX' : a ∈ List.ofFn (X' 0) := List.Sublist.mem ha (hsub' 0)
      rw [List.mem_ofFn] at haX'
      obtain ⟨j, rfl⟩ := haX'
      exact hX'_one j
    exact absurd (ha0.symm.trans ha1) (by decide)
  exact ⟨hne, by omega, hdel, (disjoint_indelBall_iff_disjoint_delBall (by omega) c c').mpr hdel⟩

end IndelEquivalence

/-! ### Single-deletion error ball cardinality -/

section SingleDeletionBallCardinality

/-- The row-support set $V(\mathbf{x}) \subseteq \{0, 1\}^n$ consisting of all binary row vectors
that can appear as a row of at least one matrix representation $X \in \mathcal{X}(\mathbf{x})$. -/
def rowSupportSet (M n : ℕ) (x : Fin n → Fin (M + 1)) : Set (Fin n → ZMod 2) :=
  {y | ¬ ∃ j : Fin n, ((x j).val = M ∧ y j = 0) ∨ ((x j).val = 0 ∧ y j = 1)}

/-- Definitional unfolding of `rowSupportSet`. -/
theorem rowSupportSet_def (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    rowSupportSet M n x =
      {y | ¬ ∃ j : Fin n, ((x j).val = M ∧ y j = 0) ∨ ((x j).val = 0 ∧ y j = 1)} :=
  rfl

/-- Decidable membership predicate for `rowSupportSet`. -/
instance instDecidablePredMemRowSupportSet (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    DecidablePred (· ∈ rowSupportSet M n x) :=
  fun y ↦ inferInstanceAs
    (Decidable (¬ ∃ j : Fin n, ((x j).val = M ∧ y j = 0) ∨ ((x j).val = 0 ∧ y j = 1)))

/-- Coordinatewise characterization of `rowSupportSet M n x` for $1 \le M$:
$\mathbf{y} \in V(\mathbf{x}) \iff \forall j,\, y_j \le x_j \land x_j - y_j \le M - 1$. -/
theorem mem_rowSupportSet_iff {M n : ℕ} (hM : 1 ≤ M)
    {x : Fin n → Fin (M + 1)} {y : Fin n → ZMod 2} :
    y ∈ rowSupportSet M n x ↔
      ∀ j : Fin n, (y j).val ≤ (x j).val ∧ (x j).val - (y j).val ≤ M - 1 := by
  rw [rowSupportSet_def, Set.mem_ofPred_eq]
  constructor
  · intro hnot j
    have hxj : (x j).val ≤ M := Nat.lt_succ_iff.mp (x j).isLt
    rcases zmod_two_cases (y j) with hy0 | hy1
    · have hneM : (x j).val ≠ M := fun h ↦ hnot ⟨j, Or.inl ⟨h, hy0⟩⟩
      have hyval : (y j).val = 0 := by rw [hy0]; decide
      omega
    · have hne0 : (x j).val ≠ 0 := fun h ↦ hnot ⟨j, Or.inr ⟨h, hy1⟩⟩
      have hyval : (y j).val = 1 := by rw [hy1]; decide
      omega
  · rintro hle ⟨j, ⟨hxM, hy0⟩ | ⟨hx0, hy1⟩⟩
    · have hsub := (hle j).2
      have hyval : (y j).val = 0 := by rw [hy0]; decide
      omega
    · have hle0 := (hle j).1
      have hyval : (y j).val = 1 := by rw [hy1]; decide
      omega

private lemma exists_unique_eq_one_of_sum_eq_one {M' : ℕ} {a : Fin (M' + 1) → ℕ}
    (hsum : (∑ i : Fin (M' + 1), a i) = 1) :
    ∃ k : Fin (M' + 1), a k = 1 ∧ ∀ i : Fin (M' + 1), i ≠ k → a i = 0 := by
  induction M' with
  | zero =>
    refine ⟨0, ?_, fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
    simpa using hsum
  | succ M' ih =>
    rw [Fin.sum_univ_succ] at hsum
    rcases Nat.eq_zero_or_pos (a 0) with ha0 | ha0
    · obtain ⟨k', hk'1, hk'0⟩ := ih (by omega : (∑ i : Fin (M' + 1), a i.succ) = 1)
      refine ⟨k'.succ, hk'1, fun i hi ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact ha0
      | succ j => exact hk'0 j (fun h ↦ hi (congrArg Fin.succ h))
    · have hsum_zero : (∑ i : Fin (M' + 1), a i.succ) = 0 := by omega
      have hsucc_zero : ∀ i : Fin (M' + 1), a i.succ = 0 := fun i ↦
        Finset.sum_eq_zero_iff.mp hsum_zero i (Finset.mem_univ i)
      refine ⟨0, by omega, fun i hi ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact absurd rfl hi
      | succ j => exact hsucc_zero j

private def subRow {M' n' : ℕ} (x : Fin (n' + 1) → Fin (M' + 2))
    (y : Fin (n' + 1) → ZMod 2) (hy : y ∈ rowSupportSet (M' + 1) (n' + 1) x) :
    Fin (n' + 1) → Fin (M' + 1) :=
  fun j ↦ ⟨(x j).val - (y j).val, by
    have hmem := (mem_rowSupportSet_iff (Nat.succ_pos M')).mp hy j; omega⟩

private noncomputable def chooseDelMatrix {M' n' : ℕ} {x : Fin (n' + 1) → Fin (M' + 2)}
    (R : {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}) :
    Matrix (Fin (M' + 1)) (Fin (n' + 1)) (ZMod 2) :=
  Classical.choose ((mem_delBall_iff).mp R.2)

private noncomputable def chooseDelRow {M' n' : ℕ} {x : Fin (n' + 1) → Fin (M' + 2)}
    (R : {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}) :
    Fin (M' + 1) :=
  Classical.choose (exists_unique_eq_one_of_sum_eq_one
    (Classical.choose_spec ((mem_delBall_iff).mp R.2)).2.2)

private lemma chooseDel_spec {M' n' : ℕ} {x : Fin (n' + 1) → Fin (M' + 2)}
    (R : {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}) :
    chooseDelMatrix R ∈ matrixSet (M' + 1) (n' + 1) x ∧
      (∀ i : Fin (M' + 1), R.1 i <+ List.ofFn (chooseDelMatrix R i)) ∧
      (R.1 (chooseDelRow R)).length = n' ∧
      (∀ i : Fin (M' + 1), i ≠ chooseDelRow R → (R.1 i).length = n' + 1) := by
  have hX_spec := Classical.choose_spec ((mem_delBall_iff).mp R.2)
  have hk_spec := Classical.choose_spec (exists_unique_eq_one_of_sum_eq_one hX_spec.2.2)
  have hlen_le : ∀ i : Fin (M' + 1), (R.1 i).length ≤ n' + 1 := fun i ↦ by
    simpa using (hX_spec.2.1 i).length_le
  refine ⟨hX_spec.1, hX_spec.2.1, ?_, fun i hik ↦ ?_⟩
  · have h1 : (n' + 1) - (R.1 (chooseDelRow R)).length = 1 := hk_spec.1
    have hle := hlen_le (chooseDelRow R)
    omega
  · have h0 : (n' + 1) - (R.1 i).length = 0 := hk_spec.2 i hik
    have hle := hlen_le i
    omega

private noncomputable def delBallOneToFun (M' n' : ℕ) (x : Fin (n' + 1) → Fin (M' + 2))
    (R : {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}) :
    Σ _ : Fin (M' + 1),
      Σ (y : ↥(Finset.univ.filter (· ∈ rowSupportSet (M' + 1) (n' + 1) x))),
        {z : Fin n' → ZMod 2 // z ∈ TauCeti.delSubBall y.1 1 0} ×
        {X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) //
          X' ∈ matrixSet M' (n' + 1) (subRow x y.1 (Finset.mem_filter.mp y.2).2)} := by
  classical
  obtain ⟨hX, hsub, hk_len, _⟩ := chooseDel_spec R
  set X := chooseDelMatrix R
  set k := chooseDelRow R
  let y : Fin (n' + 1) → ZMod 2 := X k
  have hy_mem : y ∈ rowSupportSet (M' + 1) (n' + 1) x := by
    rw [mem_rowSupportSet_iff (Nat.succ_pos M')]
    intro j
    have hcol := hX j
    rw [Fin.sum_univ_succAbove (fun i ↦ (X i j).val) k] at hcol
    have hrest : (∑ i' : Fin M', (X (k.succAbove i') j).val) ≤ M' := by
      calc ∑ i' : Fin M', (X (k.succAbove i') j).val
          ≤ ∑ _ : Fin M', 1 := Finset.sum_le_sum fun i' _ ↦ zmod_two_val_le_one _
        _ = M' := by simp
    change (X k j).val ≤ (x j).val ∧ (x j).val - (X k j).val ≤ M' + 1 - 1
    omega
  let z : Fin n' → ZMod 2 := fun r ↦ (R.1 k)[r.val]'(by omega)
  have hzk : List.ofFn z = R.1 k := List.ext_getElem (by simp [hk_len]) fun i hi₁ _ ↦ by
    simp [z]
  have hz_mem : z ∈ TauCeti.delSubBall y 1 0 :=
    (mem_delSubBall_zero_iff_sublist (by omega : 1 ≤ n' + 1) y z).mpr (hzk ▸ hsub k)
  let X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) := Matrix.of fun i' j ↦ X (k.succAbove i') j
  have hX'_mem : X' ∈ matrixSet M' (n' + 1) (subRow x y hy_mem) := by
    intro j
    have hcol := hX j
    rw [Fin.sum_univ_succAbove (fun i ↦ (X i j).val) k] at hcol
    simp only [X', Matrix.of_apply, subRow]
    change ∑ i' : Fin M', (X (k.succAbove i') j).val = (x j).val - (X k j).val
    omega
  exact ⟨k, ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_mem⟩⟩, ⟨z, hz_mem⟩, ⟨X', hX'_mem⟩⟩

private lemma delBallOneToFun_spec (M' n' : ℕ) (x : Fin (n' + 1) → Fin (M' + 2))
    (R : {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}) :
    let res := delBallOneToFun M' n' x R
    R.1 res.1 = List.ofFn res.2.2.1.1 ∧
      (∀ i' : Fin M', R.1 (res.1.succAbove i') = List.ofFn (res.2.2.2.1 i')) ∧
      (∀ j : Fin (n' + 1),
        (res.2.1.1 j).val + ∑ i' : Fin M', (res.2.2.2.1 i' j).val = (x j).val) := by
  obtain ⟨hX, hsub, hk_len, hsucc_len⟩ := chooseDel_spec R
  dsimp only [delBallOneToFun]
  refine ⟨?_, fun i' ↦ ?_, fun j ↦ ?_⟩
  · exact (List.ext_getElem (by simp [hk_len]) fun i hi₁ _ ↦ by simp).symm
  · have hlen_eq : (R.1 ((chooseDelRow R).succAbove i')).length =
        (List.ofFn (chooseDelMatrix R ((chooseDelRow R).succAbove i'))).length := by
      simp [hsucc_len _ (Fin.succAbove_ne _ i')]
    exact ((hsub ((chooseDelRow R).succAbove i')).eq_of_length hlen_eq).trans rfl
  · have hcol := hX j
    rw [Fin.sum_univ_succAbove (fun i ↦ (chooseDelMatrix R i j).val) (chooseDelRow R)] at hcol
    simpa using hcol

private def delBallOneInvFun (M' n' : ℕ) (x : Fin (n' + 1) → Fin (M' + 2)) :
    (Σ _ : Fin (M' + 1),
      Σ (y : ↥(Finset.univ.filter (· ∈ rowSupportSet (M' + 1) (n' + 1) x))),
        {z : Fin n' → ZMod 2 // z ∈ TauCeti.delSubBall y.1 1 0} ×
        {X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) //
          X' ∈ matrixSet M' (n' + 1) (subRow x y.1 (Finset.mem_filter.mp y.2).2)}) →
    {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}
  | ⟨k, y, z, X'⟩ =>
    ⟨insertRow k (List.ofFn z.1) (fun i' ↦ List.ofFn (X'.1 i')), by
      have hy_bounds := (mem_rowSupportSet_iff (Nat.succ_pos M')).mp (Finset.mem_filter.mp y.2).2
      let X : Matrix (Fin (M' + 1)) (Fin (n' + 1)) (ZMod 2) :=
        Matrix.of (insertRow k y.1 (fun i' ↦ X'.1 i'))
      have hX_mem : X ∈ matrixSet (M' + 1) (n' + 1) x := by
        intro j
        rw [Fin.sum_univ_succAbove (fun i ↦ (X i j).val) k]
        have hk_eq : (X k j).val = (y.1 j).val := by simp [X]
        have hrest_eq : (∑ i' : Fin M', (X (k.succAbove i') j).val) =
            (x j).val - (y.1 j).val := by
          have hcol := X'.2 j
          simp only [subRow] at hcol
          simpa [X] using hcol
        have hle := (hy_bounds j).1
        omega
      refine ⟨X, hX_mem, fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i k with hik | hik
        · subst hik
          have hXk : X i = y.1 := funext fun j ↦ by simp [X]
          rw [insertRow_self, hXk]
          exact (mem_delSubBall_zero_iff_sublist (by omega : 1 ≤ n' + 1) y.1 z.1).mp z.2
        · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hik
          rw [← hi']
          have hXi' : X (k.succAbove i') = X'.1 i' := funext fun j ↦ by simp [X]
          rw [insertRow_succAbove, hXi']
      · let R0 := insertRow k (List.ofFn z.1) (fun i' ↦ List.ofFn (X'.1 i'))
        change (∑ i : Fin (M' + 1), ((n' + 1) - (R0 i).length)) = 1
        rw [Fin.sum_univ_succAbove (fun i ↦ (n' + 1) - (R0 i).length) k]
        simp [R0]⟩

private lemma delBallOne_left_inv (M' n' : ℕ) (x : Fin (n' + 1) → Fin (M' + 2))
    (R : {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x}) :
    delBallOneInvFun M' n' x (delBallOneToFun M' n' x R) = R := by
  obtain ⟨hk, hsucc, _⟩ := delBallOneToFun_spec M' n' x R
  rcases hres : delBallOneToFun M' n' x R with ⟨k, y, z, X'⟩
  rw [hres] at hk hsucc
  apply Subtype.ext
  ext i
  rcases eq_or_ne i k with rfl | hik
  · simp [delBallOneInvFun, hk]
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
    simp [delBallOneInvFun, hsucc i']

private lemma delBallOne_right_inv (M' n' : ℕ) (x : Fin (n' + 1) → Fin (M' + 2))
    (p : Σ _ : Fin (M' + 1),
      Σ (y : ↥(Finset.univ.filter (· ∈ rowSupportSet (M' + 1) (n' + 1) x))),
        {z : Fin n' → ZMod 2 // z ∈ TauCeti.delSubBall y.1 1 0} ×
        {X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) //
          X' ∈ matrixSet M' (n' + 1) (subRow x y.1 (Finset.mem_filter.mp y.2).2)}) :
    delBallOneToFun M' n' x (delBallOneInvFun M' n' x p) = p := by
  rcases p with ⟨k, y, z, X'⟩
  set R := delBallOneInvFun M' n' x ⟨k, y, z, X'⟩
  obtain ⟨hk₁, hsucc₁, hcol₁⟩ := delBallOneToFun_spec M' n' x R
  rcases hres : delBallOneToFun M' n' x R with ⟨k₁, y₁, z₁, X₁'⟩
  rw [hres] at hk₁ hsucc₁ hcol₁
  dsimp only at hk₁ hsucc₁ hcol₁
  have hk_eq : k₁ = k := by
    by_contra hne
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have hlen1 : (R.1 k).length = n' := by simp [R, delBallOneInvFun]
    have hlen2 : (R.1 k).length = n' + 1 := by
      have := congrArg List.length (hi' ▸ hsucc₁ i')
      simpa using this
    omega
  obtain rfl : k₁ = k := hk_eq
  have hz_eq : z₁.1 = z.1 :=
    List.ofFn_inj.mp (hk₁.symm.trans (by simp [R, delBallOneInvFun]))
  have hX'_eq : X₁'.1 = X'.1 := by
    ext i' j
    have h1 : R.1 (k₁.succAbove i') = List.ofFn (X'.1 i') := by simp [R, delBallOneInvFun]
    exact congrFun (List.ofFn_inj.mp ((hsucc₁ i').symm.trans h1)) j
  have hy_eq : y₁.1 = y.1 := by
    ext j
    have h1 := hcol₁ j
    have h2 := X'.2 j
    simp only [subRow] at h2
    have hy_le := ((mem_rowSupportSet_iff (Nat.succ_pos M')).mp (Finset.mem_filter.mp y.2).2 j).1
    have hsum_eq : (∑ i' : Fin M', (X₁'.1 i' j).val) = ∑ i' : Fin M', (X'.1 i' j).val :=
      Finset.sum_congr rfl fun i' _ ↦ by rw [hX'_eq]
    have hval_eq : (y₁.1 j).val = (y.1 j).val := by omega
    exact ZMod.val_injective 2 hval_eq
  obtain rfl : y₁ = y := Subtype.ext hy_eq
  congr 1
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hz_eq) (Subtype.ext hX'_eq)))

private noncomputable def delBallOneEquiv (M' n' : ℕ) (x : Fin (n' + 1) → Fin (M' + 2)) :
    {R : Fin (M' + 1) → List (ZMod 2) // R ∈ delBall (M' + 1) (n' + 1) 1 x} ≃
      Σ _ : Fin (M' + 1),
        Σ (y : ↥(Finset.univ.filter (· ∈ rowSupportSet (M' + 1) (n' + 1) x))),
          {z : Fin n' → ZMod 2 // z ∈ TauCeti.delSubBall y.1 1 0} ×
          {X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) //
            X' ∈ matrixSet M' (n' + 1) (subRow x y.1 (Finset.mem_filter.mp y.2).2)} where
  toFun := delBallOneToFun M' n' x
  invFun := delBallOneInvFun M' n' x
  left_inv := delBallOne_left_inv M' n' x
  right_inv := delBallOne_right_inv M' n' x

/-- Exact cardinality of the single-deletion error ball $B_1^{\mathbb{D}}(\mathbf{x})$:
$|B_1^{\mathbb{D}}(\mathbf{x})| = M \sum_{\mathbf{y} \in V(\mathbf{x})} \rho(\mathbf{y})
\prod_{j=0}^{n-1} \binom{M - 1}{x_j - y_j}$. -/
theorem ncard_delBall_one_eq (M n : ℕ) (x : Fin n → Fin (M + 1)) :
    (delBall M n 1 x).ncard =
      M * ∑ y ∈ Finset.univ.filter (· ∈ rowSupportSet M n x),
        Coding.numRuns y * ∏ j : Fin n, Nat.choose (M - 1) ((x j).val - (y j).val) := by
  cases M with
  | zero =>
    have hempty : delBall 0 n 1 x = ∅ := by ext R; simp
    simp [hempty]
  | succ M' =>
    cases n with
    | zero =>
      have hempty : delBall (M' + 1) 0 1 x = ∅ := by ext R; simp
      rw [hempty, Set.ncard_empty]
      symm
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ by simp [Coding.numRuns_def])
    | succ n' =>
      classical
      rw [← Nat.card_coe_set_eq, Nat.card_congr (delBallOneEquiv M' n' x), Nat.card_eq_fintype_card]
      simp only [Fintype.card_sigma, Fintype.card_prod]
      have hinner : ∀ y : ↥(Finset.univ.filter (· ∈ rowSupportSet (M' + 1) (n' + 1) x)),
          Fintype.card {z : Fin n' → ZMod 2 // z ∈ TauCeti.delSubBall y.1 1 0} *
            Fintype.card {X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) //
              X' ∈ matrixSet M' (n' + 1) (subRow x y.1 (Finset.mem_filter.mp y.2).2)} =
          Coding.numRuns y.1 *
            ∏ j : Fin (n' + 1), Nat.choose (M' + 1 - 1) ((x j).val - (y.1 j).val) := by
        intro y
        have h1 : Fintype.card {z : Fin n' → ZMod 2 // z ∈ TauCeti.delSubBall y.1 1 0} =
            Coding.numRuns y.1 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
            Coding.ncard_delSubBall_one_zero_eq_numRuns]
        have h2 : Fintype.card {X' : Matrix (Fin M') (Fin (n' + 1)) (ZMod 2) //
            X' ∈ matrixSet M' (n' + 1) (subRow x y.1 (Finset.mem_filter.mp y.2).2)} =
            ∏ j : Fin (n' + 1), Nat.choose (M' + 1 - 1) ((x j).val - (y.1 j).val) := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_matrixSet_eq_prod_choose]
          simp [subRow]
        rw [h1, h2]
      simp_rw [hinner, Finset.univ_eq_attach, Finset.sum_attach
        (Finset.univ.filter (· ∈ rowSupportSet (M' + 1) (n' + 1) x))
        (fun y ↦ Coding.numRuns y *
          ∏ j : Fin (n' + 1), Nat.choose (M' + 1 - 1) ((x j).val - (y j).val))]
      simp [Finset.sum_const, smul_eq_mul]

/-- Concrete single-deletion ball size witness: at $M = 2, n = 2$, the balanced composite
vector $\mathbf{x} = (1, 1)$ has single-deletion error ball cardinality
$|B_1^{\mathbb{D}}(1, 1)| = 12$. -/
theorem ncard_delBall_one_two_two_witness :
    (delBall 2 2 1 (![1, 1] : Fin 2 → Fin 3)).ncard = 12 := by
  rw [ncard_delBall_one_eq]
  simp only [Coding.numRuns_def]
  decide

end SingleDeletionBallCardinality

end Papers.arxiv_2404_12868
