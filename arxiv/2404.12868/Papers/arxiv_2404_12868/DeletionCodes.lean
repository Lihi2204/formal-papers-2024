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

public import PaperLib.InformationTheory.Coding.DeletionCode
public import Papers.arxiv_2404_12868.Defs

import PaperLib.InformationTheory.Coding.RunCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds and Varshamov–Tenengolts Constructions for Composite DNA Deletion Codes

This module formalizes Sections 5.2 and 5.3
(`\label{the:sdc}`, Corollary 18, the Kulkarni–Kiyavash asymptotic comparison for odd $M$, and
`\label{exa:del-correct}`) of Walter, Sabary, Wachter-Zeh, and Yaakobi (*"Coding for Composite
DNA to Correct Substitutions, Strand Losses, and Deletions"*, `arXiv:2404.12868v1`):
1. **Upper bound on $t$-deletion codes**: box-partition
   reduction to binary $t$-deletion codes proving
   $A_n^{\mathbb{D}}(M, t) \le \lceil (M + 1) / 2 \rceil^n D(n, t)$ for $t \le n$ (and $t < n$).
2. **Composite Varshamov–Tenengolts single-deletion codes**: syndrome
   `compositeVTSyndrome`, code `compositeVTCode`, proof that $\mathcal{C}_1^{\mathbb{D}}(a)$ is a
   $1$-deletion-correcting code for every $a \in \mathbb{Z}_{n+1}$, and the pigeonhole lower bound
   $\lceil (M + 1)^n / (n + 1) \rceil \le |\mathcal{C}_1^{\mathbb{D}}(a)| \le
   A_n^{\mathbb{D}}(M, 1)$.
3. **Kulkarni–Kiyavash upper bound and odd-$M$ comparison**: self-contained proof that
   $D(n, 1) \le (2^n - 2) / (n - 1)$ for $n \ge 2$, yielding
   $A_n^{\mathbb{D}}(M, 1) \le ((M + 1) / 2)^n \cdot (2^n - 2) / (n - 1) \le (M + 1)^n / (n - 1)$
   for odd $M$.
4. **Running decoding example**: explicit verification for
   $\mathbf{x} = (3, 5, 3, 2)$, the residual rows $(2, 4, 3, 2)$ of syndrome $2 \pmod 5$, and
   unique decoding of the deleted second row $(1, 1, 0, 0) \in \mathrm{VT}_4(3)$.

## Main declarations

* `Papers.arxiv_2404_12868.maxDelCodeCard_le_ceil_div_pow_mul_of_le`,
  `Papers.arxiv_2404_12868.maxDelCodeCard_le_ceil_div_pow_mul`: upper bound
  $A_n^{\mathbb{D}}(M, t) \le \lceil (M + 1) / 2 \rceil^n D(n, t)$.
* `Papers.arxiv_2404_12868.compositeVTSyndrome`, `Papers.arxiv_2404_12868.compositeVTCode`,
  `Papers.arxiv_2404_12868.compositeVTCode_isDelCode`,
  `Papers.arxiv_2404_12868.exists_compositeVTCode_ncard_ge`: composite VT codes,
  single-deletion correction, and pigeonhole lower bound.
* `Papers.arxiv_2404_12868.binaryMaxDeletionCodeCard_one_le`,
  `Papers.arxiv_2404_12868.maxDelCodeCard_one_le_of_odd`: Kulkarni–Kiyavash single-deletion
  bound $D(n, 1) \le (2^n - 2)/(n - 1)$ and odd-$M$ upper bound
  $A_n^{\mathbb{D}}(M, 1) \le (M + 1)^n / (n - 1)$.
* `Papers.arxiv_2404_12868.exampleOneVec_mem_compositeVTCode`,
  `Papers.arxiv_2404_12868.exampleTwoRemainingVec`,
  `Papers.arxiv_2404_12868.exampleTwoRemainingVec_syndrome`,
  `Papers.arxiv_2404_12868.exampleTwoDeletedRow`,
  `Papers.arxiv_2404_12868.exampleTwoDeletedRow_mem_vtCode`,
  `Papers.arxiv_2404_12868.exampleTwoDeletedRow_unique_correction`,
  `Papers.arxiv_2404_12868.exampleTwo_from_exampleOne`: witnesses for
  `\label{exa:del-correct}`.

## Source correspondence

* `isit-composite-dna.tex` (`arXiv:2404.12868v1`):
  * Section 5.2 (lines 577–613), Definition 15 and Theorem 16:
    `maxDelCodeCard_le_ceil_div_pow_mul`, `maxDelCodeCard_le_ceil_div_pow_mul_of_le`.
  * Section 5.3 (lines 615–665), Construction B, Theorem 17, Corollary 18,
    Kulkarni–Kiyavash odd-$M$ bound (line 660), Example 19:
    `compositeVTSyndrome`, `compositeVTCode`, `compositeVTCode_isDelCode`,
    `exists_compositeVTCode_ncard_ge`, `binaryMaxDeletionCodeCard_one_le`,
    `maxDelCodeCard_one_le_of_odd`, `exampleOneVec_mem_compositeVTCode`,
    `exampleTwoRemainingVec`, `exampleTwoDeletedRow`, `exampleTwoDeletedRow_mem_vtCode`,
    `exampleTwoDeletedRow_unique_correction`, `exampleTwo_from_exampleOne`.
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

private def snocRow {M' : ℕ} {α : Type*} (A : Fin M' → α) (last : α) :
    Fin (M' + 1) → α :=
  fun i ↦ if h : i.val < M' then A ⟨i.val, h⟩ else last

@[simp]
private lemma snocRow_castSucc {M' : ℕ} {α : Type*} (A : Fin M' → α) (last : α) (i' : Fin M') :
    snocRow A last i'.castSucc = A i' := by
  simp [snocRow, i'.isLt]

@[simp]
private lemma snocRow_last {M' : ℕ} {α : Type*} (A : Fin M' → α) (last : α) :
    snocRow A last (Fin.last M') = last := by
  simp [snocRow]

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

/-! ### Upper bound on $t$-deletion-correcting codes -/

section DeletionUpperBound

private def boxBase (M' : ℕ) {m : ℕ} (r : Fin m) : ℕ :=
  min (2 * r.val) M'

private lemma boxBase_le (M' : ℕ) {m : ℕ} (r : Fin m) : boxBase M' r ≤ M' :=
  min_le_right _ _

private lemma exists_boxBase_add_zmod_two (M' : ℕ) (v : Fin (M' + 2)) :
    ∃ (r : Fin (Nat.ceil (((M' + 2 : ℕ) : ℚ) / 2))) (b : ZMod 2),
      v.val = boxBase M' r + b.val := by
  set m : ℕ := Nat.ceil (((M' + 2 : ℕ) : ℚ) / 2)
  have hm_eq : m = (M' + 3) / 2 := by
    have h := Coding.nat_ceil_div_eq_add_sub_div (M' + 2) (d := 2) (by omega)
    rwa [show M' + 2 + 2 - 1 = M' + 3 by omega] at h
  have hv_lt : v.val < M' + 2 := v.isLt
  have hr_lt : v.val / 2 < m := by
    have hdiv : (M' + 1) / 2 + 1 = (M' + 3) / 2 := by
      have h := (Nat.add_div_right (M' + 1) (by omega : 0 < 2)).symm
      rwa [show M' + 1 + 2 = M' + 3 by omega] at h
    exact lt_of_lt_of_eq
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))) (hdiv.trans hm_eq.symm)
  let r : Fin m := ⟨v.val / 2, hr_lt⟩
  have hmul_le : 2 * (v.val / 2) ≤ v.val := Nat.mul_div_le v.val 2
  by_cases hv_top : v.val = M' + 1
  · refine ⟨r, 1, ?_⟩
    have hbase : boxBase M' r = M' := by dsimp only [boxBase, r]; exact min_eq_right (by omega)
    have hb1 : (1 : ZMod 2).val = 1 := by decide
    omega
  · refine ⟨r, ((v.val % 2 : ℕ) : ZMod 2), ?_⟩
    have hbase : boxBase M' r = 2 * (v.val / 2) := by
      dsimp only [boxBase, r]; exact min_eq_left (by omega)
    have hb_val : (((v.val % 2 : ℕ) : ZMod 2)).val = v.val % 2 := by
      rw [ZMod.val_natCast]; omega
    omega

private lemma exists_binary_row_of_boxBase_eq {M' : ℕ} {v : Fin (M' + 2)} {r : ℕ}
    (h : ∃ b : ZMod 2, v.val = min (2 * r) M' + b.val) :
    v.val - min (2 * r) M' < 2 ∧ min (2 * r) M' ≤ v.val := by
  obtain ⟨b, hb⟩ := h
  have hb_lt : b.val < 2 := b.val_lt
  omega

/-- Upper bound on the cardinality of a $t$-deletion-correcting code for $t \le n$:
$A_n^{\mathbb{D}}(M, t) \le \lceil (M + 1) / 2 \rceil^n \cdot D(n, t)$. -/
theorem maxDelCodeCard_le_ceil_div_pow_mul_of_le {M n t : ℕ} (ht : t ≤ n) :
    maxDelCodeCard M n t ≤
      Nat.ceil (((M + 1 : ℕ) : ℚ) / 2) ^ n * Coding.binaryMaxDeletionCodeCard n t := by
  classical
  cases M with
  | zero =>
    obtain ⟨C, _, hC_card⟩ := exists_isDelCode_card_eq_maxDelCodeCard 0 n t
    have hC_le : C.card ≤ 1 := by
      calc C.card ≤ (Finset.univ : Finset (Fin n → Fin 1)).card := Finset.card_le_univ C
        _ = 1 := by simp
    have h1 : Nat.ceil (((0 + 1 : ℕ) : ℚ) / 2) = 1 :=
      Coding.nat_ceil_div_eq_add_sub_div (0 + 1) (d := 2) (by omega)
    have hbin_pos : 1 ≤ Coding.binaryMaxDeletionCodeCard n t := by
      let C0 : Finset (Fin n → ZMod 2) := {fun _ ↦ 0}
      have hC0 : Coding.IsDeletionCode (C0 : Set (Fin n → ZMod 2)) t := by simp [C0]
      simpa [C0] using hC0.card_le_binaryMaxDeletionCodeCard
    calc maxDelCodeCard 0 n t = C.card := hC_card.symm
      _ ≤ 1 := hC_le
      _ ≤ Coding.binaryMaxDeletionCodeCard n t := hbin_pos
      _ = Nat.ceil (((0 + 1 : ℕ) : ℚ) / 2) ^ n * Coding.binaryMaxDeletionCodeCard n t := by
          rw [h1, one_pow, one_mul]
  | succ M' =>
    set m : ℕ := Nat.ceil (((M' + 2 : ℕ) : ℚ) / 2)
    obtain ⟨C, hC_del, hC_card⟩ := exists_isDelCode_card_eq_maxDelCodeCard (M' + 1) n t
    let box : (Fin n → Fin m) → Finset (Fin n → Fin (M' + 2)) := fun u ↦
      Finset.univ.filter fun p ↦ ∀ j : Fin n, ∃ b : ZMod 2, (p j).val = boxBase M' (u j) + b.val
    have hcov : C ⊆ Finset.univ.biUnion (fun u ↦ C ∩ box u) := by
      intro p hp
      choose u b hub using fun j : Fin n ↦ exists_boxBase_add_zmod_two M' (p j)
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun j ↦ ⟨b j, hub j⟩⟩⟩⟩
    have hbox_card : ∀ u : Fin n → Fin m,
        (C ∩ box u).card ≤ Coding.binaryMaxDeletionCodeCard n t := by
      intro u
      let lastRow : (Fin n → Fin (M' + 2)) → (Fin n → ZMod 2) := fun p j ↦
        (((p j).val - boxBase M' (u j) : ℕ) : ZMod 2)
      have hinj : Set.InjOn lastRow ((C ∩ box u : Finset _) : Set (Fin n → Fin (M' + 2))) := by
        intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter] at hp₁ hp₂
        ext j
        have h1 := exists_binary_row_of_boxBase_eq (hp₁.2.2 j)
        have h2 := exists_binary_row_of_boxBase_eq (hp₂.2.2 j)
        have hj := congrArg ZMod.val (congrFun heq j)
        simp only [lastRow, boxBase, ZMod.val_natCast] at hj
        rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hj
        omega
      let D : Finset (Fin n → ZMod 2) := (C ∩ box u).image lastRow
      have hD_del : Coding.IsDeletionCode (D : Set (Fin n → ZMod 2)) t := by
        rw [Coding.isDeletionCode_iff]
        intro b₁ hb₁ b₂ hb₂ hbne
        rw [Finset.mem_coe, Finset.mem_image] at hb₁ hb₂
        obtain ⟨p₁, hp₁, rfl⟩ := hb₁
        obtain ⟨p₂, hp₂, rfl⟩ := hb₂
        have hpne : p₁ ≠ p₂ := fun h ↦ hbne (congrArg lastRow h)
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        rw [mem_delSubBall_zero_iff_sublist ht] at hz₁ hz₂
        let A : Matrix (Fin M') (Fin n) (ZMod 2) :=
          Matrix.of fun i j ↦ if i.val < boxBase M' (u j) then (1 : ZMod 2) else 0
        have hA_col : ∀ j : Fin n, (∑ i : Fin M', (A i j).val) = boxBase M' (u j) := by
          intro j
          have hsum_ite : (∑ i : Fin M', (A i j).val) =
              ∑ i : Fin M', if i.val < boxBase M' (u j) then 1 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> decide
          rw [hsum_ite, ← Finset.card_filter]
          let f : Fin (boxBase M' (u j)) → Fin M' :=
            fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt (boxBase_le M' (u j))⟩
          have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
          have himg : Finset.univ.image f =
              Finset.univ.filter (fun i : Fin M' ↦ i.val < boxBase M' (u j)) := by
            ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
          rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        have hP_mem : ∀ p ∈ C ∩ box u,
            Matrix.of (snocRow (fun i : Fin M' ↦ A i) (lastRow p)) ∈
              matrixSet (M' + 1) n p := by
          intro p hp j
          rw [Fin.sum_univ_castSucc]
          have hb := exists_binary_row_of_boxBase_eq
            ((Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2 j)
          have hb_val : (lastRow p j).val = (p j).val - boxBase M' (u j) := by
            simp only [lastRow, boxBase, ZMod.val_natCast]; rw [Nat.mod_eq_of_lt hb.1]
          have hcast : (∑ i : Fin M', (Matrix.of (snocRow (fun i : Fin M' ↦ A i) (lastRow p))
              i.castSucc j).val) = boxBase M' (u j) := by simpa using hA_col j
          have hlast : (Matrix.of (snocRow (fun i : Fin M' ↦ A i) (lastRow p))
              (Fin.last M') j).val = (p j).val - boxBase M' (u j) := by simpa using hb_val
          rw [hcast, hlast]; dsimp only [boxBase] at hb ⊢; omega
        let R : Fin (M' + 1) → List (ZMod 2) :=
          snocRow (fun i : Fin M' ↦ List.ofFn (A i)) (List.ofFn z)
        have hR_sum : (∑ i : Fin (M' + 1), (n - (R i).length)) = t := by
          rw [Fin.sum_univ_castSucc]
          have hzero : (∑ i : Fin M', (n - (R i.castSucc).length)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [R]
          have hlast : n - (R (Fin.last M')).length = t := by
            simp only [R, snocRow_last, List.length_ofFn]; omega
          rw [hzero, zero_add, hlast]
        have hR_del : ∀ p ∈ C ∩ box u, List.ofFn z <+ List.ofFn (lastRow p) →
            R ∈ delBall (M' + 1) n t p := by
          intro p hp hz
          refine ⟨Matrix.of (snocRow (fun i : Fin M' ↦ A i) (lastRow p)),
            hP_mem p hp, fun i ↦ ?_, hR_sum⟩
          induction i using Fin.lastCases with
          | last =>
            have hrow : Matrix.of (snocRow (fun i : Fin M' ↦ A i) (lastRow p)) (Fin.last M') =
                lastRow p := funext fun j ↦ by simp
            simpa [R, hrow] using hz
          | cast i' =>
            have hrow : Matrix.of (snocRow (fun i : Fin M' ↦ A i) (lastRow p)) i'.castSucc =
                A i' := funext fun j ↦ by simp
            simp [R, hrow]
        exact Set.disjoint_left.mp
          ((isDelCode_iff.mp hC_del) p₁ (Finset.mem_inter.mp hp₁).1 p₂
            (Finset.mem_inter.mp hp₂).1 hpne)
          (hR_del p₁ hp₁ hz₁) (hR_del p₂ hp₂ hz₂)
      calc (C ∩ box u).card = D.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Coding.binaryMaxDeletionCodeCard n t := hD_del.card_le_binaryMaxDeletionCodeCard
    calc maxDelCodeCard (M' + 1) n t = C.card := hC_card.symm
      _ ≤ (Finset.univ.biUnion (fun u ↦ C ∩ box u)).card := Finset.card_le_card hcov
      _ ≤ ∑ u : Fin n → Fin m, (C ∩ box u).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n → Fin m, Coding.binaryMaxDeletionCodeCard n t :=
          Finset.sum_le_sum fun u _ ↦ hbox_card u
      _ = m ^ n * Coding.binaryMaxDeletionCodeCard n t := by
          simp [Finset.sum_const, smul_eq_mul]

/-- Upper bound on the cardinality of a $t$-deletion-correcting code for $t < n$:
$A_n^{\mathbb{D}}(M, t) \le \lceil (M + 1) / 2 \rceil^n \cdot D(n, t)$. -/
theorem maxDelCodeCard_le_ceil_div_pow_mul {M n t : ℕ} (ht : t < n) :
    maxDelCodeCard M n t ≤
      Nat.ceil (((M + 1 : ℕ) : ℚ) / 2) ^ n * Coding.binaryMaxDeletionCodeCard n t :=
  maxDelCodeCard_le_ceil_div_pow_mul_of_le ht.le

end DeletionUpperBound

/-! ### Composite Varshamov–Tenengolts single-deletion-correcting codes -/

section CompositeVTCode

/-- The composite Varshamov–Tenengolts syndrome
$s(\mathbf{c}) = \sum_{j=0}^{n-1} (j + 1) c_j$ of a composite vector
$\mathbf{c} \in [0, M]^n$. -/
def compositeVTSyndrome {M n : ℕ} (c : Fin n → Fin (M + 1)) : ℕ :=
  ∑ j : Fin n, (j.val + 1) * (c j).val

/-- Definitional unfolding of `compositeVTSyndrome`. -/
theorem compositeVTSyndrome_def {M n : ℕ} (c : Fin n → Fin (M + 1)) :
    compositeVTSyndrome c = ∑ j : Fin n, (j.val + 1) * (c j).val :=
  rfl

/-- The composite Varshamov–Tenengolts code $\mathcal{C}_1^{\mathbb{D}}(a)$ consisting of all
composite vectors $\mathbf{c} \in [0, M]^n$ whose composite VT syndrome is congruent to
$a \pmod{n + 1}$. -/
def compositeVTCode (M n : ℕ) (a : ZMod (n + 1)) : Set (Fin n → Fin (M + 1)) :=
  {c | (compositeVTSyndrome c : ZMod (n + 1)) = a}

/-- Definitional unfolding of `compositeVTCode`. -/
theorem compositeVTCode_def (M n : ℕ) (a : ZMod (n + 1)) :
    compositeVTCode M n a = {c | (compositeVTSyndrome c : ZMod (n + 1)) = a} :=
  rfl

/-- Membership characterization for `compositeVTCode`. -/
@[simp, grind =]
theorem mem_compositeVTCode_iff {M n : ℕ} (a : ZMod (n + 1)) (c : Fin n → Fin (M + 1)) :
    c ∈ compositeVTCode M n a ↔ (compositeVTSyndrome c : ZMod (n + 1)) = a :=
  Iff.rfl

private lemma sum_vtSyndrome_eq_compositeVTSyndrome {M n : ℕ} {c : Fin n → Fin (M + 1)}
    {X : Matrix (Fin M) (Fin n) (ZMod 2)} (hX : X ∈ matrixSet M n c) :
    (∑ i : Fin M, TauCeti.vtSyndrome 1 (X i)) = compositeVTSyndrome c := by
  simp_rw [TauCeti.vtSyndrome_one_eq]
  rw [Finset.sum_comm, compositeVTSyndrome_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, hX j]

/-- For every $M, n \in \mathbb{N}$ and every $a \in \mathbb{Z}_{n+1}$, the composite
Varshamov–Tenengolts code $\mathcal{C}_1^{\mathbb{D}}(a)$ is a single-deletion-correcting
code. -/
theorem compositeVTCode_isDelCode (M n : ℕ) (a : ZMod (n + 1)) :
    IsDelCode M n 1 (compositeVTCode M n a) := by
  rw [isDelCode_iff]
  intro c hc c' hc' hne
  cases M with
  | zero =>
    have hsub : Subsingleton (Fin n → Fin (0 + 1)) :=
      ⟨fun f g ↦ funext fun j ↦ Fin.ext (by omega)⟩
    exact absurd (Subsingleton.elim c c') hne
  | succ M' =>
    cases n with
    | zero => exact absurd (Subsingleton.elim c c') hne
    | succ n' =>
      rw [Set.disjoint_left]
      intro R hRc hRc'
      rw [mem_delBall_iff] at hRc hRc'
      obtain ⟨X, hX, hsub, hsum⟩ := hRc
      obtain ⟨X', hX', hsub', _⟩ := hRc'
      obtain ⟨k, hk1, hk0⟩ := exists_unique_eq_one_of_sum_eq_one hsum
      have hlen_le : ∀ i : Fin (M' + 1), (R i).length ≤ n' + 1 := fun i ↦ by
        simpa using (hsub i).length_le
      have hrow_eq : ∀ i : Fin (M' + 1), i ≠ k → X i = X' i := by
        intro i hik
        have h0 := hk0 i hik
        have hle := hlen_le i
        have hlen1 : (R i).length = (List.ofFn (X i)).length := by
          simp only [List.length_ofFn]; omega
        have hlen2 : (R i).length = (List.ofFn (X' i)).length := by
          simp only [List.length_ofFn]; omega
        exact List.ofFn_inj.mp ((hsub i).eq_of_length hlen1 |>.symm.trans
          ((hsub' i).eq_of_length hlen2))
      have hsyn_eq : ((∑ i : Fin (M' + 1), TauCeti.vtSyndrome 1 (X i) : ℕ) : ZMod (n' + 2)) =
          ((∑ i : Fin (M' + 1), TauCeti.vtSyndrome 1 (X' i) : ℕ) : ZMod (n' + 2)) := by
        rw [sum_vtSyndrome_eq_compositeVTSyndrome hX, sum_vtSyndrome_eq_compositeVTSyndrome hX']
        exact (mem_compositeVTCode_iff a c).mp hc |>.trans
          ((mem_compositeVTCode_iff a c').mp hc').symm
      rw [Fin.sum_univ_succAbove (fun i ↦ TauCeti.vtSyndrome 1 (X i)) k,
        Fin.sum_univ_succAbove (fun i ↦ TauCeti.vtSyndrome 1 (X' i)) k] at hsyn_eq
      push_cast at hsyn_eq
      have hrest_eq : (∑ i' : Fin M', (TauCeti.vtSyndrome 1 (X (k.succAbove i')) : ZMod (n' + 2))) =
          ∑ i' : Fin M', (TauCeti.vtSyndrome 1 (X' (k.succAbove i')) : ZMod (n' + 2)) :=
        Finset.sum_congr rfl fun i' _ ↦ by rw [hrow_eq (k.succAbove i') (Fin.succAbove_ne k i')]
      rw [hrest_eq] at hsyn_eq
      have hk_syn : (TauCeti.vtSyndrome 1 (X k) : ZMod (n' + 2)) =
          (TauCeti.vtSyndrome 1 (X' k) : ZMod (n' + 2)) := add_right_cancel hsyn_eq
      set b : ZMod (n' + 2) := (TauCeti.vtSyndrome 1 (X k) : ZMod (n' + 2))
      have hk_len : (R k).length = n' := by have := hlen_le k; omega
      let z : Fin n' → ZMod 2 := fun r ↦ (R k)[r.val]'(by omega)
      have hzk : List.ofFn z = R k := List.ext_getElem (by simp [hk_len]) fun i hi₁ _ ↦ by
        simp [z]
      have hk_row_eq : X k = X' k := by
        by_contra hrow_ne
        have hvt := Coding.vtCode_isDeletionCode (n' + 1) b
        rw [Coding.isDeletionCode_iff] at hvt
        exact Set.disjoint_left.mp
          (hvt (X k) rfl (X' k) hk_syn.symm hrow_ne)
          ((mem_delSubBall_zero_iff_sublist (by omega : 1 ≤ n' + 1) (X k) z).mpr (hzk ▸ hsub k))
          ((mem_delSubBall_zero_iff_sublist (by omega : 1 ≤ n' + 1) (X' k) z).mpr (hzk ▸ hsub' k))
      have hX_eq : X = X' := by
        ext i j; rcases eq_or_ne i k with rfl | hik
        · exact congrFun hk_row_eq j
        · exact congrFun (hrow_eq i hik) j
      have hc_eq : c = c' := by
        ext j; have h1 := hX j; have h2 := hX' j; rw [hX_eq] at h1; omega
      exact hne hc_eq

/-- Pigeonhole lower bound for composite Varshamov–Tenengolts codes: for all $M, n \in \mathbb{N}$,
there exists $a \in \mathbb{Z}_{n+1}$ with
$\lceil (M + 1)^n / (n + 1) \rceil \le |\mathcal{C}_1^{\mathbb{D}}(a)| \le
A_n^{\mathbb{D}}(M, 1)$. -/
theorem exists_compositeVTCode_ncard_ge (M n : ℕ) :
    ∃ a : ZMod (n + 1),
      Nat.ceil (((M + 1 : ℕ) ^ n : ℚ) / (n + 1)) ≤ (compositeVTCode M n a).ncard ∧
        (compositeVTCode M n a).ncard ≤ maxDelCodeCard M n 1 := by
  have hT : 0 < (Finset.univ : Finset (ZMod (n + 1))).card := by simp
  obtain ⟨a, _, ha⟩ := Coding.nat_ceil_div_le_card_fiber_of_mapsTo
    (S := (Finset.univ : Finset (Fin n → Fin (M + 1))))
    (T := (Finset.univ : Finset (ZMod (n + 1)))) hT
    (fun c ↦ (compositeVTSyndrome c : ZMod (n + 1))) (fun _ _ ↦ Finset.mem_univ _)
  refine ⟨a, ?_, (compositeVTCode_isDelCode M n a).ncard_le_maxDelCodeCard⟩
  have hcardS : (Finset.univ : Finset (Fin n → Fin (M + 1))).card = (M + 1) ^ n := by simp
  have hcardT : ((Finset.univ : Finset (ZMod (n + 1))).card : ℚ) = n + 1 := by simp
  rw [hcardS, hcardT] at ha
  have hset : compositeVTCode M n a =
      (((Finset.univ : Finset (Fin n → Fin (M + 1))).filter
        fun c ↦ (compositeVTSyndrome c : ZMod (n + 1)) = a) : Set (Fin n → Fin (M + 1))) := by
    ext c; simp [mem_compositeVTCode_iff]
  rw [hset, Set.ncard_coe_finset]; simpa using ha

/-! ### Kulkarni–Kiyavash single-deletion upper bound and odd-$M$ comparison -/

private lemma numRuns_le_numRuns_cons {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    w.numRuns ≤ (a :: w).numRuns := by
  cases w with
  | nil => simp
  | cons b u =>
    rw [List.numRuns_cons_cons]
    split_ifs <;> omega

private lemma numRuns_sublist_pair {α : Type*} [DecidableEq α] :
    ∀ {v u : List α}, u <+ v → u.numRuns ≤ v.numRuns ∧ ∀ a : α, (a :: u).numRuns ≤ (a :: v).numRuns
  | [], u, h => by
    obtain rfl := List.sublist_nil.mp h
    exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  | c :: v', u, h => by
    rcases List.sublist_cons_iff.mp h with huv | ⟨u', rfl, hu'v'⟩
    · have ih := numRuns_sublist_pair huv
      refine ⟨ih.1.trans (numRuns_le_numRuns_cons c v'), fun a ↦ ?_⟩
      by_cases hac : a = c
      · subst hac
        rw [List.numRuns_cons_self]
        exact ih.2 a
      · rw [List.numRuns_cons_of_ne hac]
        have h1 : (a :: u).numRuns ≤ 1 + u.numRuns := by
          cases u with
          | nil => simp
          | cons b w =>
            rw [List.numRuns_cons_cons]
            split_ifs <;> omega
        exact h1.trans (Nat.add_le_add_left (ih.1.trans (numRuns_le_numRuns_cons c v')) 1)
    · have ih := numRuns_sublist_pair hu'v'
      refine ⟨ih.2 c, fun a ↦ ?_⟩
      by_cases hac : a = c
      · subst hac
        rw [List.numRuns_cons_self, List.numRuns_cons_self]
        exact ih.2 a
      · rw [List.numRuns_cons_of_ne hac, List.numRuns_cons_of_ne hac]
        exact Nat.add_le_add_left (ih.2 c) 1

private lemma numRuns_sublist_le {α : Type*} [DecidableEq α] {u v : List α} (h : u <+ v) :
    u.numRuns ≤ v.numRuns :=
  (numRuns_sublist_pair h).1

private def prefixFlipRec (m' : ℕ) (b : ZMod 2) (S : Finset (Fin m')) : ℕ → ZMod 2
  | 0 => b
  | k + 1 =>
    let prev := prefixFlipRec m' b S k
    if h : k < m' then if (⟨k, h⟩ : Fin m') ∈ S then prev + 1 else prev else prev

private lemma prefixFlipRec_succ_ne_iff {m' : ℕ} (b : ZMod 2) (S : Finset (Fin m'))
    (k : Fin m') :
    prefixFlipRec m' b S k.val ≠ prefixFlipRec m' b S (k.val + 1) ↔ k ∈ S := by
  dsimp only [prefixFlipRec]
  split_ifs with h hmem
  · have hfin : (⟨k.val, h⟩ : Fin m') = k := Fin.ext rfl
    rw [hfin] at hmem
    exact iff_of_true ((by decide : ∀ z : ZMod 2, z ≠ z + 1) _) hmem
  · have hfin : (⟨k.val, h⟩ : Fin m') = k := Fin.ext rfl
    rw [hfin] at hmem
    exact iff_of_false (not_not.mpr rfl) hmem
  · exact absurd k.isLt h

private lemma zmod_two_add_ite_ne (a c : ZMod 2) :
    (if a ≠ c then a + 1 else a) = c := by
  revert a c
  decide

private def wordEquivInitTransitions (m' : ℕ) :
    (Fin (m' + 1) → ZMod 2) ≃ ZMod 2 × Finset (Fin m') where
  toFun y := (y 0, Finset.univ.filter fun k : Fin m' ↦ y k.castSucc ≠ y k.succ)
  invFun p i := prefixFlipRec m' p.1 p.2 i.val
  left_inv y := by
    ext i
    have hrec : ∀ k (hk : k < m' + 1),
        prefixFlipRec m' (y 0)
          (Finset.univ.filter fun j : Fin m' ↦ y j.castSucc ≠ y j.succ) k = y ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hkm' : k < m' := by omega
        have hk0 : k < m' + 1 := by omega
        dsimp only [prefixFlipRec]
        split_ifs with hmem
        · rw [ih hk0]
          have hne : y ⟨k, hk0⟩ ≠ y ⟨k + 1, hk⟩ := (Finset.mem_filter.mp hmem).2
          have hadd := zmod_two_add_ite_ne (y ⟨k, hk0⟩) (y ⟨k + 1, hk⟩)
          simpa [hne] using hadd
        · rw [ih hk0]
          have hnot : ¬ y ⟨k, hk0⟩ ≠ y ⟨k + 1, hk⟩ := fun hne ↦
            hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          exact not_ne_iff.mp hnot
    exact hrec i.val i.isLt
  right_inv p := by
    rcases p with ⟨b, S⟩
    ext1
    · rfl
    · ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact prefixFlipRec_succ_ne_iff b S k

private lemma numRuns_eq_one_add_card_transitions_fin {m' : ℕ} (y : Fin (m' + 1) → ZMod 2) :
    Coding.numRuns y =
      1 + (Finset.univ.filter fun k : Fin m' ↦ y k.castSucc ≠ y k.succ).card := by
  rw [Coding.numRuns_def]
  have hne : List.ofFn y ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
  rw [List.numRuns_eq_one_add_card_transitions hne]
  congr 1
  have hlen : (List.ofFn y).length - 1 = m' := by simp
  let e : Fin ((List.ofFn y).length - 1) ≃ Fin m' := finCongr hlen
  have he1 : ∀ k : Fin ((List.ofFn y).length - 1),
      (List.ofFn y)[k.val]'(by omega) = y (e k).castSucc := by
    intro k
    rw [List.getElem_ofFn]
    exact congrArg y (Fin.ext rfl)
  have he2 : ∀ k : Fin ((List.ofFn y).length - 1),
      (List.ofFn y)[k.val + 1]'(by omega) = y (e k).succ := by
    intro k
    rw [List.getElem_ofFn]
    exact congrArg y (Fin.ext rfl)
  refine Finset.card_nbij (fun k ↦ e k) ?_ e.injective.injOn ?_
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← he1 k, ← he2 k]
    exact hk.2
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
    rw [Finset.mem_coe, Finset.mem_filter, he1 (e.symm k), he2 (e.symm k), e.apply_symm_apply k]
    exact ⟨Finset.mem_univ _, hk.2⟩

private lemma sum_inv_numRuns_eq (m' : ℕ) :
    (∑ y : Fin (m' + 1) → ZMod 2, (1 / (Coding.numRuns y : ℚ))) =
      ((2 : ℚ) ^ (m' + 2) - 2) / (m' + 1 : ℚ) := by
  have hequiv :
      (∑ y : Fin (m' + 1) → ZMod 2, (1 / (Coding.numRuns y : ℚ))) =
        ∑ p : ZMod 2 × Finset (Fin m'), (1 / ((1 + p.2.card : ℕ) : ℚ)) := by
    refine Fintype.sum_equiv (wordEquivInitTransitions m') _ _ fun y ↦ ?_
    change (1 / (Coding.numRuns y : ℚ)) =
      1 / ((1 + (Finset.univ.filter fun k : Fin m' ↦ y k.castSucc ≠ y k.succ).card : ℕ) : ℚ)
    rw [numRuns_eq_one_add_card_transitions_fin]
  have hprod :
      (∑ p : ZMod 2 × Finset (Fin m'), (1 / ((1 + p.2.card : ℕ) : ℚ))) =
        2 * ∑ S : Finset (Fin m'), (1 / ((1 + S.card : ℕ) : ℚ)) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, ZMod.card]
  have hfiber :
      (∑ S : Finset (Fin m'), (1 / ((1 + S.card : ℕ) : ℚ))) =
        ∑ k ∈ Finset.range (m' + 1), (m'.choose k : ℚ) / (k + 1 : ℚ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin m'))))
      (t := Finset.range (m' + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq
        (Fintype.card_fin m'))))
      (fun S ↦ (1 / ((1 + S.card : ℕ) : ℚ)))
    change (∑ S ∈ (Finset.univ : Finset (Finset (Fin m'))),
      (1 / ((1 + S.card : ℕ) : ℚ))) = _
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilter_eq : (Finset.univ.filter fun S : Finset (Fin m') ↦ S.card = k) =
        (Finset.univ : Finset (Fin m')).powersetCard k := by
      ext S
      simp [Finset.mem_powersetCard]
    have hsum_c : (∑ S ∈ Finset.univ.filter fun S : Finset (Fin m') ↦ S.card = k,
        (1 / ((1 + S.card : ℕ) : ℚ))) =
        ∑ _ ∈ Finset.univ.filter fun S : Finset (Fin m') ↦ S.card = k,
          (1 / ((k + 1 : ℕ) : ℚ)) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hk := (Finset.mem_filter.mp hS).2
      rw [hk, Nat.add_comm]
    rw [hsum_c, Finset.sum_const, hfilter_eq, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hmul :
      ((m' + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range (m' + 1), (m'.choose k : ℚ) / (k + 1 : ℚ) =
        (2 : ℚ) ^ (m' + 1) - 1 := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (m' + 1),
        ((m' + 1 : ℕ) : ℚ) * ((m'.choose k : ℚ) / (k + 1 : ℚ)) =
          ((m' + 1).choose (k + 1) : ℚ) := by
      intro k _
      have hnat : (m' + 1) * m'.choose k = (k + 1) * (m' + 1).choose (k + 1) := by
        simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq m' k
      have hq : ((m' + 1 : ℕ) : ℚ) * (m'.choose k : ℚ) =
          ((k : ℚ) + 1) * ((m' + 1).choose (k + 1) : ℚ) := by
        exact_mod_cast hnat
      have hkpos : (k : ℚ) + 1 ≠ 0 := by positivity
      calc ((m' + 1 : ℕ) : ℚ) * ((m'.choose k : ℚ) / (k + 1 : ℚ))
          = (((m' + 1 : ℕ) : ℚ) * (m'.choose k : ℚ)) / (k + 1 : ℚ) := by ring
        _ = (((k : ℚ) + 1) * ((m' + 1).choose (k + 1) : ℚ)) / (k + 1 : ℚ) := by rw [hq]
        _ = ((m' + 1).choose (k + 1) : ℚ) := by field_simp [hkpos]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : (∑ j ∈ Finset.range (m' + 2), ((m' + 1).choose j : ℚ)) =
        1 + ∑ k ∈ Finset.range (m' + 1), ((m' + 1).choose (k + 1) : ℚ) := by
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_right, add_comm]
    have hbin : (∑ j ∈ Finset.range (m' + 2), ((m' + 1).choose j : ℚ)) = (2 : ℚ) ^ (m' + 1) := by
      exact_mod_cast Nat.sum_range_choose (m' + 1)
    linarith
  have hmpos : ((m' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum_fin : (∑ S : Finset (Fin m'), (1 / ((1 + S.card : ℕ) : ℚ))) =
      ((2 : ℚ) ^ (m' + 1) - 1) / (m' + 1 : ℚ) := by
    rw [hfiber]
    have hmul' : (∑ k ∈ Finset.range (m' + 1), (m'.choose k : ℚ) / (k + 1 : ℚ)) =
        ((2 : ℚ) ^ (m' + 1) - 1) / ((m' + 1 : ℕ) : ℚ) :=
      (eq_div_iff hmpos).mpr (by rw [mul_comm]; exact hmul)
    simpa using hmul'
  rw [hequiv, hprod, hsum_fin]
  have hpow : (2 : ℚ) ^ (m' + 2) = 2 * (2 : ℚ) ^ (m' + 1) := by
    rw [pow_succ']
  rw [hpow]
  ring

/-- **Kulkarni–Kiyavash single-deletion upper bound**: for every length $n \ge 2$, the maximum
cardinality of a binary $1$-deletion code satisfies
$D(n, 1) \le \frac{2^n - 2}{n - 1}$. -/
theorem binaryMaxDeletionCodeCard_one_le {n : ℕ} (hn : 2 ≤ n) :
    (Coding.binaryMaxDeletionCodeCard n 1 : ℚ) ≤ ((2 : ℚ) ^ n - 2) / (n - 1 : ℚ) := by
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, n = m' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨C, hC_del, hC_card⟩ := Coding.exists_isDeletionCode_card_eq_binaryMaxDeletionCodeCard
    (m' + 2) 1
  let delSet : (Fin (m' + 2) → ZMod 2) → Finset (Fin (m' + 1) → ZMod 2) :=
    fun x ↦ Finset.univ.image (TauCeti.deleteAt x)
  have hdisj : (C : Set (Fin (m' + 2) → ZMod 2)).PairwiseDisjoint delSet := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty, ← Finset.coe_eq_empty,
      Finset.coe_inter, Coding.coe_image_deleteAt_eq_delSubBall,
      Coding.coe_image_deleteAt_eq_delSubBall]
    exact Set.disjoint_iff_inter_eq_empty.mp ((Coding.isDeletionCode_iff.mp hC_del) x hx y hy hxy)
  have hunit : ∀ x : Fin (m' + 2) → ZMod 2,
      (1 : ℚ) ≤ ∑ y ∈ delSet x, (1 / (Coding.numRuns y : ℚ)) := by
    intro x
    have hle_runs : ∀ y ∈ delSet x, Coding.numRuns y ≤ Coding.numRuns x := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨d, _, rfl⟩ := hy
      rw [Coding.numRuns_def, Coding.numRuns_def]
      have hcomp : TauCeti.deleteAt x d = x ∘ d.succAboveOrderEmb := rfl
      rw [hcomp]
      exact numRuns_sublist_le (ofFn_comp_orderEmb_sublist x d.succAboveOrderEmb)
    have hcard_x : (delSet x).card = Coding.numRuns x :=
      Coding.card_image_deleteAt_eq_numRuns x
    have hx_pos : 1 ≤ Coding.numRuns x := Coding.one_le_numRuns (by omega) x
    have hx_qpos : (0 : ℚ) < (Coding.numRuns x : ℚ) := by positivity
    have hterm : ∀ y ∈ delSet x,
        (1 / (Coding.numRuns x : ℚ)) ≤ 1 / (Coding.numRuns y : ℚ) := by
      intro y hy
      have hy_pos : 1 ≤ Coding.numRuns y := Coding.one_le_numRuns (by omega) y
      have hy_qpos : (0 : ℚ) < (Coding.numRuns y : ℚ) := by positivity
      have hle_q : (Coding.numRuns y : ℚ) ≤ (Coding.numRuns x : ℚ) := by
        exact_mod_cast hle_runs y hy
      exact one_div_le_one_div_of_le hy_qpos hle_q
    calc (1 : ℚ)
        = ((delSet x).card : ℚ) * (1 / (Coding.numRuns x : ℚ)) := by
          rw [hcard_x]
          field_simp [hx_qpos.ne']
      _ = ∑ _y ∈ delSet x, (1 / (Coding.numRuns x : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ delSet x, (1 / (Coding.numRuns y : ℚ)) := Finset.sum_le_sum hterm
  have hsum_le : (C.card : ℚ) ≤
      ∑ y : Fin (m' + 1) → ZMod 2, (1 / (Coding.numRuns y : ℚ)) := by
    calc (C.card : ℚ)
        = ∑ _x ∈ C, (1 : ℚ) := by simp
      _ ≤ ∑ x ∈ C, ∑ y ∈ delSet x, (1 / (Coding.numRuns y : ℚ)) :=
          Finset.sum_le_sum fun x _ ↦ hunit x
      _ = ∑ y ∈ C.biUnion delSet, (1 / (Coding.numRuns y : ℚ)) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ y : Fin (m' + 1) → ZMod 2, (1 / (Coding.numRuns y : ℚ)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun y ↦ ?_
          positivity
  rw [← hC_card]
  have hcast_n : ((m' + 2 : ℕ) : ℚ) - 1 = (m' + 1 : ℚ) := by push_cast; ring
  rw [hcast_n]
  exact hsum_le.trans_eq (sum_inv_numRuns_eq m')

/-- **Odd-$M$ asymptotic optimality comparison**: for odd $M$ and $n \ge 2$, combining the
composite deletion-code upper bound with Kulkarni–Kiyavash's bound yields
$A_n^{\mathbb{D}}(M, 1) \le \left(\frac{M + 1}{2}\right)^n \cdot \frac{2^n - 2}{n - 1} \le
\frac{(M + 1)^n}{n - 1}$. -/
theorem maxDelCodeCard_one_le_of_odd {M n : ℕ} (hn : 2 ≤ n) (hM : Odd M) :
    (maxDelCodeCard M n 1 : ℚ) ≤
        ((M + 1 : ℚ) / 2) ^ n * (((2 : ℚ) ^ n - 2) / (n - 1 : ℚ)) ∧
      ((M + 1 : ℚ) / 2) ^ n * (((2 : ℚ) ^ n - 2) / (n - 1 : ℚ)) ≤
        (M + 1 : ℚ) ^ n / (n - 1 : ℚ) := by
  have hthm4 : (maxDelCodeCard M n 1 : ℚ) ≤
      (Nat.ceil (((M + 1 : ℕ) : ℚ) / 2) : ℚ) ^ n * (Coding.binaryMaxDeletionCodeCard n 1 : ℚ) := by
    exact_mod_cast maxDelCodeCard_le_ceil_div_pow_mul (M := M) (by omega : 1 < n)
  obtain ⟨k, rfl⟩ := hM
  have hnat : Nat.ceil (((2 * k + 2 : ℕ) : ℚ) / (2 : ℕ)) = k + 1 := by
    rw [Coding.nat_ceil_div_eq_add_sub_div (2 * k + 2) (d := 2) (by omega)]
    omega
  have hceil : (Nat.ceil (((2 * k + 1 + 1 : ℕ) : ℚ) / 2) : ℚ) =
      (((2 * k + 1 : ℕ) : ℚ) + 1) / 2 := by
    have hq : (((2 * k + 1 + 1 : ℕ) : ℚ) / 2) = (((2 * k + 2 : ℕ) : ℚ) / (2 : ℕ)) := by
      push_cast
      ring
    rw [hq, hnat]
    push_cast
    ring
  have hkk := binaryMaxDeletionCodeCard_one_le hn
  have hpow_nn : (0 : ℚ) ≤ ((((2 * k + 1 : ℕ) : ℚ) + 1) / 2) ^ n := by positivity
  refine ⟨?_, ?_⟩
  · calc (maxDelCodeCard (2 * k + 1) n 1 : ℚ)
        ≤ (Nat.ceil (((2 * k + 1 + 1 : ℕ) : ℚ) / 2) : ℚ) ^ n *
            (Coding.binaryMaxDeletionCodeCard n 1 : ℚ) := hthm4
      _ = ((((2 * k + 1 : ℕ) : ℚ) + 1) / 2) ^ n * (Coding.binaryMaxDeletionCodeCard n 1 : ℚ) := by
          rw [hceil]
      _ ≤ ((((2 * k + 1 : ℕ) : ℚ) + 1) / 2) ^ n * (((2 : ℚ) ^ n - 2) / (n - 1 : ℚ)) :=
          mul_le_mul_of_nonneg_left hkk hpow_nn
  · have hn_pos : (0 : ℚ) < (n : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    have hpow2_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hnum_nn : (0 : ℚ) ≤ (((2 * k + 1 : ℕ) : ℚ) + 1) ^ n := by positivity
    have hle_pow2 : (2 : ℚ) ^ n - 2 ≤ (2 : ℚ) ^ n := by linarith
    have hleft :
        ((((2 * k + 1 : ℕ) : ℚ) + 1) / 2) ^ n * (((2 : ℚ) ^ n - 2) / (n - 1 : ℚ)) =
          ((((2 * k + 1 : ℕ) : ℚ) + 1) ^ n * ((2 : ℚ) ^ n - 2)) /
            ((2 : ℚ) ^ n * (n - 1 : ℚ)) := by
      rw [div_pow]
      field_simp [hpow2_pos.ne', hn_pos.ne']
    have hright :
        ((((2 * k + 1 : ℕ) : ℚ) + 1) ^ n * (2 : ℚ) ^ n) /
            ((2 : ℚ) ^ n * (n - 1 : ℚ)) =
          (((2 * k + 1 : ℕ) : ℚ) + 1) ^ n / (n - 1 : ℚ) := by
      field_simp [hpow2_pos.ne', hn_pos.ne']
    rw [hleft, ← hright]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_pow2 hnum_nn)
      (mul_pos hpow2_pos hn_pos).le

/-- Verification that the running vector $\mathbf{x} = (3, 5, 3, 2) \in [0, 5]^4$ belongs to
the composite VT code $\mathcal{C}_1^{\mathbb{D}}(0)$. -/
theorem exampleOneVec_mem_compositeVTCode : exampleOneVec ∈ compositeVTCode 5 4 0 := by
  rw [mem_compositeVTCode_iff]; decide

/-- Sum of the uncorrupted rows $(0, 2, 3, 4)$ of `exampleOneMatrix`:
$(2, 4, 3, 2) \in [0, 5]^4$. -/
def exampleTwoRemainingVec : Fin 4 → Fin 6 := ![2, 4, 3, 2]

/-- Verification that the remaining rows $(2, 4, 3, 2)$ have composite VT syndrome
$2 \pmod 5$, yielding recovered syndrome $0 - 2 \equiv 3 \pmod 5$. -/
theorem exampleTwoRemainingVec_syndrome :
    (compositeVTSyndrome exampleTwoRemainingVec : ZMod 5) = 2 ∧
      ((0 : ZMod 5) - (compositeVTSyndrome exampleTwoRemainingVec : ZMod 5)) = 3 := by
  decide

/-- The deleted second row $(1, 1, 0, 0) \in \mathbb{F}_2^4$ from the running single-deletion
example. -/
def exampleTwoDeletedRow : Fin 4 → ZMod 2 := ![1, 1, 0, 0]

/-- Verification that `exampleTwoDeletedRow` lies in the binary VT code $\mathrm{VT}_4(3)$. -/
theorem exampleTwoDeletedRow_mem_vtCode : exampleTwoDeletedRow ∈ TauCeti.vtCode 4 3 := by
  rw [TauCeti.mem_vtCode_iff]; decide

/-- Unique recovery of the deleted row: among all codewords of $\mathrm{VT}_4(3)$,
`exampleTwoDeletedRow` is the unique word producing the deleted second row $(1, 0, 0)$ of
`exampleOneDelMatrix`. -/
theorem exampleTwoDeletedRow_unique_correction (y : Fin 4 → ZMod 2)
    (hy : y ∈ TauCeti.vtCode 4 3)
    (hdel : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ TauCeti.delSubBall y 1 0) :
    y = exampleTwoDeletedRow := by
  have hvt := Coding.vtCode_isDeletionCode 4 3
  rw [Coding.isDeletionCode_iff] at hvt
  by_contra hne
  have h100 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ TauCeti.delSubBall exampleTwoDeletedRow 1 0 := by
    rw [mem_delSubBall_zero_iff_sublist (by omega)]
    decide
  exact Set.disjoint_left.mp (hvt y hy exampleTwoDeletedRow exampleTwoDeletedRow_mem_vtCode hne)
    hdel h100

/-- Connection between the single-deletion decoding example and
`exampleOneMatrix` / `exampleOneDelMatrix`: only row `1` experiences a deletion (to length `3`),
the remaining rows sum columnwise to `exampleTwoRemainingVec`, row `1` of `exampleOneMatrix` is
`exampleTwoDeletedRow`, and row `1` of `exampleOneDelMatrix` is `[1, 0, 0]`. -/
theorem exampleTwo_from_exampleOne :
    (exampleOneDelMatrix 1).length = 3 ∧
      (∀ i : Fin 5, i ≠ 1 → (exampleOneDelMatrix i).length = 4) ∧
      (∀ j : Fin 4,
        (exampleTwoRemainingVec j).val =
          ∑ i : Fin 5, if i ≠ 1 then (exampleOneMatrix i j).val else 0) ∧
      exampleOneMatrix 1 = exampleTwoDeletedRow ∧
      exampleOneDelMatrix 1 = List.ofFn (![1, 0, 0] : Fin 3 → ZMod 2) := by
  refine ⟨by decide, ?_, ?_, ?_, by decide⟩
  · intro i hi
    fin_cases i <;> first | exact absurd rfl hi | decide
  · intro j
    fin_cases j <;> decide
  · ext j
    fin_cases j <;> rfl

end CompositeVTCode

end Papers.arxiv_2404_12868
