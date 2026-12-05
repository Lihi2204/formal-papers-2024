module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Weak multiset
   sequenceability and weak BHR conjecture", arXiv:2403.06781, https://arxiv.org/abs/2403.06781.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06781.Defs
public import PaperLib.GroupTheory.Sequenceable.ZeroSumRamsey

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Zero-Sum-Free Ramsey Theorem and Greedy Multiset Extensions

Formalization of the Ramsey proposition and the two greedy weak-sequenceability extension lemmas
from Section 2 of Simone Costa, *Weak multiset sequenceability and weak BHR conjecture*
(`arXiv:2403.06781`):

1. `prop_ramsey`: Ramsey existence of subsets avoiding short nonempty zero-sum sublists in
   arbitrary (not necessarily abelian) additive groups.
2. `prop_fix1`: greedy $t$-weak multiset extension adding at most `t ^ 2` distinct elements from
   a large zero-free multiset `M₂` to absorb all remaining multiplicities of `M₁` when every prime
   divisor of `Nat.card G` exceeds `t`.
3. `prop_fix2`: greedy $t$-weak extension of an existing multiset sequencing by `h` distinct
   nonzero elements from a subset `S` with `h + (t - 1) ≤ S.card`.

## Main declarations

- `Papers.arxiv_2403_06781.prop_ramsey`
- `Papers.arxiv_2403_06781.prop_fix1`
- `Papers.arxiv_2403_06781.prop_fix2`

## Source correspondence

- `main.tex`: Section 2 (`\label{Ramsey}`, and
  `\label{fix2}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_06781

/-! ### 1. Sequence, Multiset, and Partial-Sum Helpers -/

section Helpers

private lemma list_ofFn_append {α : Type*} {m h : ℕ} (a : Fin m → α) (b : Fin h → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_append]
  · intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₁
    rw [List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
      exact Fin.append_left a b ⟨i, him⟩
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt him), List.getElem_ofFn]
      have hidx : (⟨i, hi₁⟩ : Fin (m + h)) = Fin.natAdd m ⟨i - m, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, Fin.append_right]
      simp

private lemma list_ofFn_snoc {α : Type*} {m : ℕ} (y : Fin m → α) (x : α) :
    List.ofFn (Fin.snoc y x) = List.ofFn y ++ [x] := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_append]
  · intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₁
    rw [List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
      have hcast : (⟨i, hi₁⟩ : Fin (m + 1)) = (⟨i, him⟩ : Fin m).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have him_eq : i = m := by omega
      rw [List.getElem_append_right (by simp [him_eq])]
      simp only [List.length_ofFn, him_eq, Nat.sub_self, List.getElem_singleton]
      have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hlast, Fin.snoc_last]

private lemma multiset_ofFn_append_replicate {α : Type*} {m k : ℕ} (y : Fin m → α) (a : α) :
    Multiset.ofList (List.ofFn (Fin.append y (fun _ : Fin k ↦ a))) =
      Multiset.ofList (List.ofFn y) + Multiset.replicate k a := by
  rw [list_ofFn_append, ← Multiset.coe_add]
  congr 1
  have hrep : List.ofFn (fun _ : Fin k ↦ a) = List.replicate k a := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [hrep]
  rfl

private lemma multiset_ofFn_snoc {α : Type*} {m : ℕ} (y : Fin m → α) (x : α) :
    Multiset.ofList (List.ofFn (Fin.snoc y x)) = Multiset.ofList (List.ofFn y) + {x} := by
  rw [list_ofFn_snoc, ← Multiset.coe_add]
  rfl

private lemma prefixSum_const {G : Type*} [AddMonoid G] {k : ℕ} (a : G) (r : Fin (k + 1)) :
    Sequenceable.prefixSum (fun _ : Fin k ↦ a) r = r.1 • a := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Sequenceable.prefixSum_mk_succ, ih (Nat.lt_of_succ_lt hr), succ_nsmul]

private lemma hasTWeakPartialSum_snoc {G : Type*} [AddGroup G] {t m : ℕ} {y : Fin m → G}
    (hy : Sequenceable.HasTWeakPartialSum t y) {x : G} (hx0 : x ≠ 0)
    (hx : ∀ i : Fin (m + 1), i.1 < m → m + 1 - t ≤ i.1 →
      x ≠ -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i) :
    Sequenceable.HasTWeakPartialSum t (Fin.snoc y x) := by
  rw [Sequenceable.hasTWeakPartialSum_iff]
  intro i j hij hle hEq
  revert hij hle hEq
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · intro hij hle hEq
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
    have hcast_eq : Sequenceable.prefixSum (Fin.snoc y x) i'.castSucc =
        Sequenceable.prefixSum y i' :=
      Sequenceable.prefixSum_snoc_castSucc y x i'
    have hlast_eq : Sequenceable.prefixSum (Fin.snoc y x) (Fin.last (m + 1)) =
        Sequenceable.prefixSum y (Fin.last m) + x :=
      Sequenceable.prefixSum_snoc_last y x
    change Sequenceable.prefixSum (Fin.snoc y x) i'.castSucc =
        Sequenceable.prefixSum (Fin.snoc y x) (Fin.last (m + 1)) at hEq
    rw [hcast_eq, hlast_eq] at hEq
    by_cases hilast : i'.1 = m
    · have hi'_eq : i' = Fin.last m := Fin.ext hilast
      rw [hi'_eq] at hEq
      exact hx0 (add_left_cancel (hEq.symm.trans (add_zero _).symm))
    · have hi'_lt : i'.1 < m := by omega
      have hi'_ge : m + 1 - t ≤ i'.1 := by
        change (Fin.last (m + 1)).1 - i'.castSucc.1 ≤ t at hle
        simp only [Fin.val_last, Fin.val_castSucc] at hle
        omega
      exact hx i' hi'_lt hi'_ge (eq_neg_add_of_add_eq hEq.symm)
  · intro hij hle hEq
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
      (lt_of_lt_of_le hij (Fin.le_last j'.castSucc)).ne
    rw [Sequenceable.prefixSum_snoc_castSucc, Sequenceable.prefixSum_snoc_castSucc] at hEq
    exact (Sequenceable.hasTWeakPartialSum_iff t y).mp hy i' j' hij hle hEq

private lemma hasTWeakPartialSum_append_replicate {G : Type*} [AddGroup G] {t m k : ℕ}
    {y : Fin m → G} (hy : Sequenceable.HasTWeakPartialSum t y) {a : G}
    (ha_ord : ∀ μ : ℕ, 1 ≤ μ → μ ≤ t → μ • a ≠ 0)
    (hcross : ∀ i : Fin (m + 1), i.1 < m → m + 1 - t ≤ i.1 →
      ∀ μ : ℕ, 1 ≤ μ → μ < t →
        μ • a ≠ -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i) :
    Sequenceable.HasTWeakPartialSum t (Fin.append y (fun _ : Fin k ↦ a)) := by
  rw [Sequenceable.hasTWeakPartialSum_iff]
  intro i j hij hle hEq
  by_cases hj : j.1 ≤ m
  · have hi : i.1 ≤ m := by have : i.1 < j.1 := hij; omega
    let i' : Fin (m + 1) := ⟨i.1, Nat.lt_succ_of_le hi⟩
    let j' : Fin (m + 1) := ⟨j.1, Nat.lt_succ_of_le hj⟩
    have hpi := Sequenceable.prefixSum_append_left y (fun _ : Fin k ↦ a) i'
    have hpj := Sequenceable.prefixSum_append_left y (fun _ : Fin k ↦ a) j'
    have hi_eq : (⟨i'.1, Nat.lt_of_lt_of_le i'.2
        (Nat.add_le_add_right (Nat.le_add_right m k) 1)⟩ : Fin (m + k + 1)) = i := rfl
    have hj_eq : (⟨j'.1, Nat.lt_of_lt_of_le j'.2
        (Nat.add_le_add_right (Nat.le_add_right m k) 1)⟩ : Fin (m + k + 1)) = j := rfl
    rw [hi_eq] at hpi
    rw [hj_eq] at hpj
    rw [hpi, hpj] at hEq
    exact (Sequenceable.hasTWeakPartialSum_iff t y).mp hy i' j' hij hle hEq
  · have hmj : m < j.1 := Nat.lt_of_not_le hj
    by_cases hi : m ≤ i.1
    · let r₁ : Fin (k + 1) := ⟨i.1 - m, by omega⟩
      let r₂ : Fin (k + 1) := ⟨j.1 - m, by omega⟩
      have hpi := Sequenceable.prefixSum_append_right y (fun _ : Fin k ↦ a) r₁
      have hpj := Sequenceable.prefixSum_append_right y (fun _ : Fin k ↦ a) r₂
      have hi_eq : (⟨m + r₁.1, by omega⟩ : Fin (m + k + 1)) = i :=
        Fin.ext (by dsimp [r₁]; omega)
      have hj_eq : (⟨m + r₂.1, by omega⟩ : Fin (m + k + 1)) = j :=
        Fin.ext (by dsimp [r₂]; omega)
      rw [hi_eq] at hpi
      rw [hj_eq] at hpj
      rw [hpi, hpj, prefixSum_const, prefixSum_const] at hEq
      have hns : r₁.1 • a = r₂.1 • a := add_left_cancel hEq
      let μ := r₂.1 - r₁.1
      have hμ1 : 1 ≤ μ := by have : i.1 < j.1 := hij; dsimp [μ, r₁, r₂]; omega
      have hμt : μ ≤ t := by dsimp [μ, r₁, r₂]; omega
      have hr₂ : r₂.1 = r₁.1 + μ := by have : i.1 < j.1 := hij; dsimp [μ, r₁, r₂]; omega
      rw [hr₂, add_nsmul] at hns
      have hzero : 0 = μ • a := add_left_cancel (a := r₁.1 • a) (by simpa [add_zero] using hns)
      exact ha_ord μ hμ1 hμt hzero.symm
    · have him : i.1 < m := Nat.lt_of_not_le hi
      let i' : Fin (m + 1) := ⟨i.1, Nat.lt_succ_of_le him.le⟩
      let μ := j.1 - m
      have hμ1 : 1 ≤ μ := by omega
      have hμt : μ < t := by omega
      have hige : m + 1 - t ≤ i'.1 := by dsimp [i']; omega
      have hpi := Sequenceable.prefixSum_append_left y (fun _ : Fin k ↦ a) i'
      have hi_eq : (⟨i'.1, Nat.lt_of_lt_of_le i'.2
          (Nat.add_le_add_right (Nat.le_add_right m k) 1)⟩ : Fin (m + k + 1)) = i := rfl
      rw [hi_eq] at hpi
      let r : Fin (k + 1) := ⟨μ, by omega⟩
      have hpj := Sequenceable.prefixSum_append_right y (fun _ : Fin k ↦ a) r
      have hj_eq : (⟨m + r.1, by omega⟩ : Fin (m + k + 1)) = j :=
        Fin.ext (by dsimp [r, μ]; omega)
      rw [hj_eq] at hpj
      rw [hpi, hpj, prefixSum_const] at hEq
      exact hcross i' him hige μ hμ1 hμt (eq_neg_add_of_add_eq hEq.symm)

private def restrictMultiset {G : Type*} [DecidableEq G] (M : Multiset G) (S : Finset G) :
    Multiset G :=
  ∑ a ∈ S, Multiset.replicate (M.count a) a

private lemma count_restrictMultiset {G : Type*} [DecidableEq G] (M : Multiset G) (S : Finset G)
    (x : G) : (restrictMultiset M S).count x = if x ∈ S then M.count x else 0 := by
  induction S using Finset.induction with
  | empty => simp [restrictMultiset]
  | insert a s ha ih =>
    rw [restrictMultiset, Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate,
      ← restrictMultiset, ih]
    by_cases hx : x = a
    · subst hx
      simp [ha]
    · have hne : a ≠ x := Ne.symm hx
      simp [hne, hx]

private lemma restrictMultiset_empty {G : Type*} [DecidableEq G] (M : Multiset G) :
    restrictMultiset M ∅ = 0 := by
  simp [restrictMultiset]

private lemma restrictMultiset_toFinset {G : Type*} [DecidableEq G] (M : Multiset G) :
    restrictMultiset M M.toFinset = M := by
  ext x
  rw [count_restrictMultiset]
  by_cases hx : x ∈ M.toFinset
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    exact (Multiset.count_eq_zero.mpr (by simpa using hx)).symm

private lemma restrictMultiset_sdiff_erase {G : Type*} [DecidableEq G] (M : Multiset G)
    {R : Finset G} (hR : R ⊆ M.toFinset) {a : G} (ha : a ∈ R) :
    restrictMultiset M (M.toFinset \ R.erase a) =
      restrictMultiset M (M.toFinset \ R) + Multiset.replicate (M.count a) a := by
  ext x
  rw [Multiset.count_add, count_restrictMultiset, count_restrictMultiset,
    Multiset.count_replicate]
  by_cases hx : x = a
  · rw [hx]
    have haM : a ∈ M.toFinset := hR ha
    have ha_not : a ∉ M.toFinset \ R := fun h ↦ (Finset.mem_sdiff.mp h).2 ha
    have ha_in : a ∈ M.toFinset \ R.erase a :=
      Finset.mem_sdiff.mpr ⟨haM, Finset.notMem_erase a R⟩
    simp [ha_not, ha_in]
  · have hne : a ≠ x := Ne.symm hx
    have hmem : x ∈ M.toFinset \ R.erase a ↔ x ∈ M.toFinset \ R := by
      simp [Finset.mem_sdiff, Finset.mem_erase, hx]
    simp [hne, hmem]

private lemma val_le_of_subset_toFinset {G : Type*} [DecidableEq G] {used : Finset G}
    {M₂ : Multiset G} (hused : used ⊆ M₂.toFinset) : used.val ≤ M₂ := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ used
  · have hx2 : x ∈ M₂ := Multiset.mem_toFinset.mp (hused hx)
    have h1 : used.val.count x = 1 := Multiset.count_eq_one_of_mem used.nodup hx
    have h2 : 1 ≤ M₂.count x := Multiset.count_pos.mpr hx2
    omega
  · have h0 : used.val.count x = 0 := Multiset.count_eq_zero.mpr (by simpa using hx)
    omega

private lemma prop_fix1_stage1 {G : Type*} [AddGroup G] [Finite G] [DecidableEq G] {t : ℕ}
    (ht : 1 ≤ t) (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t < p)
    {M₁ : Multiset G} (hM₁ : (0 : G) ∉ M₁) :
    ∀ n : ℕ, ∀ R : Finset G, R.card = n → R ⊆ M₁.toFinset →
      ∀ (m : ℕ) (y : Fin m → G),
        Sequenceable.IsAddTWeakMultisetSequencing t
          (restrictMultiset M₁ (M₁.toFinset \ R)) y →
        ∃ R' : Finset G, R' ⊆ M₁.toFinset ∧ R'.card ≤ t ^ 2 ∧
          ∃ (m' : ℕ) (y' : Fin m' → G),
            Sequenceable.IsAddTWeakMultisetSequencing t
              (restrictMultiset M₁ (M₁.toFinset \ R')) y' := by
  intro n
  induction n with
  | zero =>
    intro R hRcard hRsub m y hy
    exact ⟨R, hRsub, by omega, m, y, hy⟩
  | succ n ih =>
    intro R hRcard hRsub m y hy
    by_cases hle : R.card ≤ t ^ 2
    · exact ⟨R, hRsub, hle, m, y, hy⟩
    · have hgt : t ^ 2 < R.card := Nat.lt_of_not_ge hle
      let idxSet : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun i : Fin (m + 1) ↦ m + 1 - t ≤ i.1 ∧ i.1 < m)
      let muSet : Finset ℕ := Finset.Ico 1 t
      let bad : Finset G :=
        (idxSet ×ˢ muSet).biUnion fun p ↦
          R.filter (fun a ↦
            p.2 • a = -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y p.1)
      have hidx_card : idxSet.card ≤ t - 1 := by
        have hsub : idxSet.image Fin.val ⊆ Finset.Ico (m + 1 - t) m := by
          intro k hk
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          have hcond := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Ico.mpr hcond
        calc idxSet.card = (idxSet.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico (m + 1 - t) m).card := Finset.card_le_card hsub
          _ = m - (m + 1 - t) := Nat.card_Ico _ _
          _ ≤ t - 1 := by omega
      have hmu_card : muSet.card = t - 1 := Nat.card_Ico 1 t
      have hbad_card : bad.card < t ^ 2 := by
        have hle1 : bad.card ≤ ∑ p ∈ idxSet ×ˢ muSet,
            (R.filter (fun a ↦
              p.2 • a = -(Sequenceable.prefixSum y (Fin.last m)) +
                Sequenceable.prefixSum y p.1)).card :=
          Finset.card_biUnion_le
        have hle2 : ∑ p ∈ idxSet ×ˢ muSet,
            (R.filter (fun a ↦
              p.2 • a = -(Sequenceable.prefixSum y (Fin.last m)) +
                Sequenceable.prefixSum y p.1)).card ≤ ∑ _p ∈ idxSet ×ˢ muSet, 1 := by
          refine Finset.sum_le_sum fun p hp_mem ↦ Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
          have hp_mu := Finset.mem_Ico.mp (Finset.mem_product.mp hp_mem).2
          have hinj := nsmul_injective_of_prime_dvd_gt hp hp_mu.1 (by omega)
          have h1 := (Finset.mem_filter.mp ha₁).2
          have h2 := (Finset.mem_filter.mp ha₂).2
          exact hinj (h1.trans h2.symm)
        have hsum1 : (∑ _p ∈ idxSet ×ˢ muSet, 1) = idxSet.card * muSet.card := by
          simp [Finset.card_product]
        have hprod_le : idxSet.card * muSet.card ≤ (t - 1) * (t - 1) :=
          Nat.mul_le_mul hidx_card hmu_card.le
        have hlt_sq : (t - 1) * (t - 1) < t ^ 2 := by
          have h1 : t - 1 < t := by omega
          have h2 : t - 1 ≤ t := by omega
          calc (t - 1) * (t - 1) ≤ (t - 1) * t := Nat.mul_le_mul_left _ h2
            _ < t * t := Nat.mul_lt_mul_of_pos_right h1 ht
            _ = t ^ 2 := (sq t).symm
        omega
      have hrem : 0 < (R \ bad).card := by
        have hsub_le := Finset.card_le_card_sdiff_add_card (s := R) (t := bad)
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hrem
      have haR : a ∈ R := (Finset.mem_sdiff.mp ha).1
      have habad : a ∉ bad := (Finset.mem_sdiff.mp ha).2
      have ha0 : a ≠ 0 := fun h0 ↦ hM₁ (h0 ▸ Multiset.mem_toFinset.mp (hRsub haR))
      have ha_ord : ∀ μ : ℕ, 1 ≤ μ → μ ≤ t → μ • a ≠ 0 :=
        fun _ h1 ht' ↦ nsmul_ne_zero_of_prime_dvd_gt hp ha0 h1 ht'
      have hcross : ∀ i : Fin (m + 1), i.1 < m → m + 1 - t ≤ i.1 →
          ∀ μ : ℕ, 1 ≤ μ → μ < t →
            μ • a ≠ -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i := by
        intro i him hige μ hμ1 hμt heq
        have hi_mem : i ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hige, him⟩
        have hμ_mem : μ ∈ muSet := Finset.mem_Ico.mpr ⟨hμ1, hμt⟩
        have ha_mem : a ∈ R.filter (fun x ↦
            μ • x = -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i) :=
          Finset.mem_filter.mpr ⟨haR, heq⟩
        exact habad (Finset.mem_biUnion.mpr
          ⟨(i, μ), Finset.mem_product.mpr ⟨hi_mem, hμ_mem⟩, ha_mem⟩)
      have hy'_weak : Sequenceable.HasTWeakPartialSum t
          (Fin.append y (fun _ : Fin (M₁.count a) ↦ a)) :=
        hasTWeakPartialSum_append_replicate hy.hasTWeakPartialSum ha_ord hcross
      have hy'_ms : Multiset.ofList (List.ofFn (Fin.append y (fun _ : Fin (M₁.count a) ↦ a))) =
          restrictMultiset M₁ (M₁.toFinset \ R.erase a) := by
        rw [multiset_ofFn_append_replicate, hy.multiset_eq,
          restrictMultiset_sdiff_erase M₁ hRsub haR]
      have herase_card : (R.erase a).card = n := by
        rw [Finset.card_erase_of_mem haR, hRcard, Nat.add_sub_cancel]
      exact ih (R.erase a) herase_card ((Finset.erase_subset a R).trans hRsub)
        (m + M₁.count a) (Fin.append y (fun _ : Fin (M₁.count a) ↦ a))
        ((Sequenceable.isAddTWeakMultisetSequencing_iff _ _ _).mpr ⟨hy'_ms, hy'_weak⟩)

private lemma prop_fix1_stage2 {G : Type*} [AddGroup G] [Finite G] [DecidableEq G] {t : ℕ}
    (ht : 1 ≤ t) (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t < p)
    {M₁ M₂ : Multiset G} (hM₁ : (0 : G) ∉ M₁) (hM₂ : (0 : G) ∉ M₂)
    (hcard : 2 * t ^ 2 < M₂.toFinset.card) :
    ∀ n : ℕ, ∀ R used : Finset G, R.card = n → R ⊆ M₁.toFinset → used ⊆ M₂.toFinset →
      used.card + R.card ≤ t ^ 2 →
      ∀ (m : ℕ) (y : Fin m → G),
        Sequenceable.IsAddTWeakMultisetSequencing t
          (used.val + restrictMultiset M₁ (M₁.toFinset \ R)) y →
        ∃ used' : Finset G, used' ⊆ M₂.toFinset ∧ used'.card ≤ t ^ 2 ∧
          Sequenceable.IsAddTWeakMultisetSequenceable t (M₁ + used'.val) := by
  intro n
  induction n with
  | zero =>
    intro R used hRcard _ hused hsum m y hy
    have hR0 : R = ∅ := Finset.card_eq_zero.mp hRcard
    subst hR0
    rw [Finset.sdiff_empty, restrictMultiset_toFinset, add_comm] at hy
    exact ⟨used, hused, by omega,
      (Sequenceable.isAddTWeakMultisetSequenceable_iff t _).mpr ⟨m, y, hy⟩⟩
  | succ n ih =>
    intro R used hRcard hRsub hused hsum m y hy
    obtain ⟨b, hbR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    let idxSet1 : Finset (Fin (m + 1)) :=
      Finset.univ.filter (fun i : Fin (m + 1) ↦ m + 1 - t ≤ i.1 ∧ i.1 < m)
    let bad1 : Finset G :=
      idxSet1.image fun i ↦
        -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i
    let idxSet2 : Finset (Fin (m + 1)) :=
      Finset.univ.filter (fun i : Fin (m + 1) ↦ m + 1 - t ≤ i.1)
    let muSet : Finset ℕ := Finset.Ico 1 t
    let bad2 : Finset G :=
      (idxSet2 ×ˢ muSet).image fun p ↦
        (-(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y p.1) - p.2 • b
    have hidx1_card : idxSet1.card ≤ t - 1 := by
      have hsub : idxSet1.image Fin.val ⊆ Finset.Ico (m + 1 - t) m := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
      calc idxSet1.card = (idxSet1.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Ico (m + 1 - t) m).card := Finset.card_le_card hsub
        _ = m - (m + 1 - t) := Nat.card_Ico _ _
        _ ≤ t - 1 := by omega
    have hbad1_card : bad1.card ≤ t - 1 := Finset.card_image_le.trans hidx1_card
    have hidx2_card : idxSet2.card ≤ t := by
      have hsub : idxSet2.image Fin.val ⊆ Finset.Ico (m + 1 - t) (m + 1) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
      calc idxSet2.card = (idxSet2.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Ico (m + 1 - t) (m + 1)).card := Finset.card_le_card hsub
        _ = (m + 1) - (m + 1 - t) := Nat.card_Ico _ _
        _ ≤ t := by omega
    have hmu_card : muSet.card = t - 1 := Nat.card_Ico 1 t
    have hbad2_card : bad2.card ≤ t * (t - 1) := by
      calc bad2.card ≤ (idxSet2 ×ˢ muSet).card := Finset.card_image_le
        _ = idxSet2.card * muSet.card := Finset.card_product _ _
        _ ≤ t * (t - 1) := Nat.mul_le_mul hidx2_card hmu_card.le
    let avoid : Finset G := used ∪ bad1 ∪ bad2
    have havoid_card : avoid.card < 2 * t ^ 2 := by
      have hunion : avoid.card ≤ used.card + bad1.card + bad2.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hused_le : used.card ≤ t ^ 2 - 1 := by omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hsq : u.succ ^ 2 = u ^ 2 + 2 * u + 1 := by
        change (u + 1) ^ 2 = u ^ 2 + 2 * u + 1
        nlinarith
      have hsq_sub : u.succ ^ 2 - 1 = u ^ 2 + 2 * u := by omega
      have hsub : u.succ - 1 = u := by omega
      have hmul : u.succ * u = u ^ 2 + u := by
        change (u + 1) * u = u ^ 2 + u
        nlinarith
      have h2sq : 2 * u.succ ^ 2 = 2 * u ^ 2 + 4 * u + 2 := by omega
      rw [hsq_sub] at hused_le
      rw [hsub] at hbad1_card hbad2_card
      rw [hmul] at hbad2_card
      omega
    have hrem : 0 < (M₂.toFinset \ avoid).card := by
      have hsub_le := Finset.card_le_card_sdiff_add_card (s := M₂.toFinset) (t := avoid)
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hrem
    have hxM₂ : x ∈ M₂.toFinset := (Finset.mem_sdiff.mp hx).1
    have hx_av : x ∉ avoid := (Finset.mem_sdiff.mp hx).2
    have hx_used : x ∉ used := fun h ↦
      hx_av (Finset.mem_union_left bad2 (Finset.mem_union_left bad1 h))
    have hx_bad1 : x ∉ bad1 := fun h ↦
      hx_av (Finset.mem_union_left bad2 (Finset.mem_union_right used h))
    have hx_bad2 : x ∉ bad2 := fun h ↦ hx_av (Finset.mem_union_right (used ∪ bad1) h)
    have hx0 : x ≠ 0 := fun h0 ↦ hM₂ (h0 ▸ Multiset.mem_toFinset.mp hxM₂)
    let y₁ : Fin (m + 1) → G := Fin.snoc y x
    have hy₁_weak : Sequenceable.HasTWeakPartialSum t y₁ := by
      refine hasTWeakPartialSum_snoc hy.hasTWeakPartialSum hx0 fun i him hige heq ↦ ?_
      have hi_mem : i ∈ idxSet1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hige, him⟩
      exact hx_bad1 (Finset.mem_image.mpr ⟨i, hi_mem, heq.symm⟩)
    have hb0 : b ≠ 0 := fun h0 ↦ hM₁ (h0 ▸ Multiset.mem_toFinset.mp (hRsub hbR))
    have hb_ord : ∀ μ : ℕ, 1 ≤ μ → μ ≤ t → μ • b ≠ 0 :=
      fun _ h1 ht' ↦ nsmul_ne_zero_of_prime_dvd_gt hp hb0 h1 ht'
    have hcross : ∀ i : Fin (m + 1 + 1), i.1 < m + 1 → (m + 1) + 1 - t ≤ i.1 →
        ∀ μ : ℕ, 1 ≤ μ → μ < t →
          μ • b ≠ -(Sequenceable.prefixSum y₁ (Fin.last (m + 1))) +
            Sequenceable.prefixSum y₁ i := by
      intro i him hige μ hμ1 hμt heq
      let i' : Fin (m + 1) := ⟨i.1, him⟩
      have hi_cast : i = i'.castSucc := rfl
      rw [hi_cast, Sequenceable.prefixSum_snoc_castSucc, Sequenceable.prefixSum_snoc_last] at heq
      rw [neg_add_rev, add_assoc] at heq
      have hx_eq : x + μ • b =
          -(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i' := by
        have h1 := congrArg (x + ·) heq
        simpa [add_assoc] using h1
      have hx_sol : x =
          (-(Sequenceable.prefixSum y (Fin.last m)) + Sequenceable.prefixSum y i') - μ • b :=
        eq_sub_of_add_eq hx_eq
      have hi'_mem : i' ∈ idxSet2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i', by dsimp [i']; omega⟩
      have hμ_mem : μ ∈ muSet := Finset.mem_Ico.mpr ⟨hμ1, hμt⟩
      exact hx_bad2 (Finset.mem_image.mpr
        ⟨(i', μ), Finset.mem_product.mpr ⟨hi'_mem, hμ_mem⟩, hx_sol.symm⟩)
    let y₂ : Fin (m + 1 + M₁.count b) → G := Fin.append y₁ (fun _ : Fin (M₁.count b) ↦ b)
    have hy₂_weak : Sequenceable.HasTWeakPartialSum t y₂ :=
      hasTWeakPartialSum_append_replicate hy₁_weak hb_ord hcross
    have hy₂_ms : Multiset.ofList (List.ofFn y₂) =
        (insert x used).val + restrictMultiset M₁ (M₁.toFinset \ R.erase b) := by
      rw [multiset_ofFn_append_replicate, multiset_ofFn_snoc, hy.multiset_eq,
        restrictMultiset_sdiff_erase M₁ hRsub hbR]
      have hins : (insert x used).val = used.val + {x} := by
        rw [Finset.insert_val_of_notMem hx_used, ← Multiset.singleton_add, add_comm]
      rw [hins, add_assoc used.val (restrictMultiset M₁ (M₁.toFinset \ R)) {x},
        add_comm (restrictMultiset M₁ (M₁.toFinset \ R)) {x},
        ← add_assoc used.val {x} (restrictMultiset M₁ (M₁.toFinset \ R)),
        add_assoc (used.val + {x}) (restrictMultiset M₁ (M₁.toFinset \ R))
          (Multiset.replicate (M₁.count b) b)]
    have herase_card : (R.erase b).card = n := by
      rw [Finset.card_erase_of_mem hbR, hRcard, Nat.add_sub_cancel]
    have hused'_sub : insert x used ⊆ M₂.toFinset := Finset.insert_subset_iff.mpr ⟨hxM₂, hused⟩
    have hused'_card : (insert x used).card + (R.erase b).card ≤ t ^ 2 := by
      rw [Finset.card_insert_of_notMem hx_used, herase_card]
      omega
    exact ih (R.erase b) (insert x used) herase_card ((Finset.erase_subset b R).trans hRsub)
      hused'_sub hused'_card (m + 1 + M₁.count b) y₂
      ((Sequenceable.isAddTWeakMultisetSequencing_iff _ _ _).mpr ⟨hy₂_ms, hy₂_weak⟩)

end Helpers

/-! ### 2. Main Propositions -/

section Propositions

/-- For any `t, l : ℕ`, there exists a threshold `K` such that every subset `S` of size
`K < S.card` in an arbitrary additive group `G` contains a subset `T ⊆ S` with `l ≤ T.card`
admitting no nonempty duplicate-free zero-sum list of length at most `t`. -/
theorem prop_ramsey (t l : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [AddGroup G] (S : Finset G), K < S.card →
      ∃ T ⊆ S, l ≤ T.card ∧
        ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
          1 ≤ L.length → L.length ≤ t → L.sum ≠ 0 :=
  Sequenceable.exists_subset_no_subsum_zero t l

/-- Let `M₁, M₂ : Multiset G` consist of nonzero elements of a finite additive group `G` whose
prime divisors all exceed `t`, with `2 * t ^ 2 < M₂.toFinset.card`. Then there is a $t$-weakly
sequenceable multiset `M₃` with `M₁ ≤ M₃ ≤ M₁ + M₂` and `(M₃ - M₁).card ≤ t ^ 2`. -/
theorem prop_fix1 {G : Type*} [AddGroup G] [Finite G] [DecidableEq G] {t : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t < p)
    (M₁ M₂ : Multiset G) (hM₁ : (0 : G) ∉ M₁) (hM₂ : (0 : G) ∉ M₂)
    (hcard : 2 * t ^ 2 < M₂.toFinset.card) :
    ∃ M₃ : Multiset G, M₁ ≤ M₃ ∧ M₃ ≤ M₁ + M₂ ∧ (M₃ - M₁).card ≤ t ^ 2 ∧
      Sequenceable.IsAddTWeakMultisetSequenceable t M₃ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨M₁, le_rfl, Multiset.le_add_right M₁ M₂, by simp, ?_⟩
    let l := M₁.toList
    refine (Sequenceable.isAddTWeakMultisetSequenceable_iff 0 M₁).mpr
      ⟨l.length, fun i ↦ l[i.1],
        (Sequenceable.isAddTWeakMultisetSequencing_iff 0 M₁ _).mpr
          ⟨?_, Sequenceable.hasTWeakPartialSum_zero _⟩⟩
    have hof : List.ofFn (fun i : Fin l.length ↦ l[i.1]) = l := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
    rw [hof]
    exact Multiset.coe_toList M₁
  · have hinit_weak : Sequenceable.HasTWeakPartialSum t (Fin.elim0 : Fin 0 → G) := by
      rw [Sequenceable.hasTWeakPartialSum_iff]
      intro i j hij
      have hle0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
      have hle1 : j.1 = 0 := Nat.lt_one_iff.mp j.2
      have hij_lt : i.1 < j.1 := hij
      omega
    have hinit_ms : Multiset.ofList (List.ofFn (Fin.elim0 : Fin 0 → G)) =
        restrictMultiset M₁ (M₁.toFinset \ M₁.toFinset) := by
      rw [Finset.sdiff_self, restrictMultiset_empty]
      simp
    obtain ⟨R', hR'sub, hR'card, m', y', hy'⟩ :=
      prop_fix1_stage1 ht hp hM₁ M₁.toFinset.card M₁.toFinset rfl Finset.Subset.rfl
        0 Fin.elim0
        ((Sequenceable.isAddTWeakMultisetSequencing_iff _ _ _).mpr ⟨hinit_ms, hinit_weak⟩)
    have hy'2 : Sequenceable.IsAddTWeakMultisetSequencing t
        ((∅ : Finset G).val + restrictMultiset M₁ (M₁.toFinset \ R')) y' := by
      simpa using hy'
    obtain ⟨used', hused'_sub, hused'_card, hseq⟩ :=
      prop_fix1_stage2 ht hp hM₁ hM₂ hcard R'.card R' ∅ rfl hR'sub (Finset.empty_subset _)
        (by simpa using hR'card) m' y' hy'2
    refine ⟨M₁ + used'.val, Multiset.le_add_right M₁ used'.val,
      add_le_add_right (val_le_of_subset_toFinset hused'_sub) M₁, ?_, hseq⟩
    simpa [add_tsub_cancel_left] using hused'_card

/-- Given a $t$-weak multiset sequencing `y : Fin m → G` of `M`, a subset `S` of nonzero elements
of `G`, and `h + (t - 1) ≤ S.card`, we can extend `y` by `h` distinct elements of `S` to get a
$t$-weak multiset sequencing of `M + U.val` for some `U ⊆ S` with `U.card = h`. -/
theorem prop_fix2 {G : Type*} [AddGroup G] {t m h : ℕ} {M : Multiset G} {y : Fin m → G}
    (hy : Sequenceable.IsAddTWeakMultisetSequencing t M y)
    {S : Finset G} (hS : (0 : G) ∉ S) (hh : h + (t - 1) ≤ S.card) :
    ∃ (U : Finset G), U ⊆ S ∧ U.card = h ∧
      ∃ b : Fin h → G, Function.Injective b ∧ (∀ j, b j ∈ U) ∧
        Sequenceable.IsAddTWeakMultisetSequencing t (M + U.val) (Fin.append y b) := by
  classical
  obtain ⟨b, hbinj, hbS, hbweak⟩ := hy.hasTWeakPartialSum.exists_extend_inj hS hh
  let U : Finset G := Finset.univ.image b
  refine ⟨U, Finset.image_subset_iff.mpr fun j _ ↦ hbS j, ?_, b, hbinj,
    fun j ↦ Finset.mem_image_of_mem b (Finset.mem_univ j), ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ hbinj, Finset.card_fin]
  · rw [Sequenceable.isAddTWeakMultisetSequencing_iff]
    refine ⟨?_, hbweak⟩
    rw [list_ofFn_append, ← Multiset.coe_add, hy.multiset_eq]
    congr 1
    have hnd : (Multiset.ofList (List.ofFn b)).Nodup := by
      rw [Multiset.coe_nodup, List.nodup_ofFn]
      exact hbinj
    refine (Multiset.Nodup.ext hnd U.nodup).mpr fun x ↦ ?_
    simp [U]

end Propositions

end Papers.arxiv_2403_06781
