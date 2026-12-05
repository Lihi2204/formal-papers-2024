module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02198.ThreePartitionDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the 3DM → Unary 3-Partition Reduction

Proves that any valid 3-partition of `threeDMToThreePart I` yields an exact 3-dimensional matching
of `I`.
-/

public section

namespace Papers.arxiv_2403_02198

open Finset

private lemma s0 {K : ℕ} : 2 * K * K < 16 * K * K + 1 := by
  simp only [Nat.mul_assoc]; omega

private lemma sm1 {K a : ℕ} : 2 * K * K - a < 16 * K * K + 1 := by
  simp only [Nat.mul_assoc]; omega

private lemma s1 {K a : ℕ} (h : a ≤ K) : 2 * K * K + a * a < 16 * K * K + 1 := by
  have := Nat.mul_le_mul h h; simp only [Nat.mul_assoc]; omega

private lemma s2 {K a : ℕ} (h : a ≤ K) : 2 * K * K + 2 * a * a < 16 * K * K + 1 := by
  have := Nat.mul_le_mul h h; simp only [Nat.mul_assoc]; omega

private lemma e_tri1 {I : ThreeDMInstance} (hI : I.IsValid) (r : Fin I.triples.length) :
    I.numElts + I.triples[r].1 < 8 * I.numElts + 1 := by
  have := (hI.2.1 _ (List.getElem_mem r.2)).1; simp only [Fin.getElem_fin]; omega

private lemma e_tri2 {I : ThreeDMInstance} (hI : I.IsValid) (r : Fin I.triples.length) :
    I.numElts + I.triples[r].2.1 < 8 * I.numElts + 1 := by
  have := (hI.2.1 _ (List.getElem_mem r.2)).2.1; simp only [Fin.getElem_fin]; omega

private lemma e_tri3 {I : ThreeDMInstance} (hI : I.IsValid) (r : Fin I.triples.length) :
    I.numElts + I.triples[r].2.2 < 8 * I.numElts + 1 := by
  have := (hI.2.1 _ (List.getElem_mem r.2)).2.2; simp only [Fin.getElem_fin]; omega

private lemma peq {q K t₁ s₁ l₁ e₁ b₁ t₂ s₂ l₂ e₂ b₂ : ℕ}
    (h : pack3Part q K t₁ s₁ l₁ e₁ b₁ = pack3Part q K t₂ s₂ l₂ e₂ b₂)
    (hb1 : b₁ < 16 := by omega) (hb2 : b₂ < 16 := by omega)
    (he1 : e₁ < 8 * q + 1 := by
      first | omega | (apply e_tri1; assumption) | (apply e_tri2; assumption)
            | (apply e_tri3; assumption))
    (he2 : e₂ < 8 * q + 1 := by
      first | omega | (apply e_tri1; assumption) | (apply e_tri2; assumption)
            | (apply e_tri3; assumption))
    (hl1 : l₁ < 16 * K + 1 := by first | omega | (dsimp only; omega))
    (hl2 : l₂ < 16 * K + 1 := by first | omega | (dsimp only; omega))
    (hs1 : s₁ < 16 * K * K + 1 := by
      first | apply s0 | apply sm1 | (apply s1; omega) | (apply s2; omega) | omega)
    (hs2 : s₂ < 16 * K * K + 1 := by
      first | apply s0 | apply sm1 | (apply s1; omega) | (apply s2; omega) | omega) :
    t₁ = t₂ ∧ s₁ = s₂ ∧ l₁ = l₂ ∧ e₁ = e₂ ∧ b₁ = b₂ :=
  (pack3Part_eq_iff hb1 hb2 he1 he2 hl1 hl2 hs1 hs2).mp h


private lemma list_sum_range_nat (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma count_elemItems_eq_zero {I : ThreeDMInstance} (_hI : I.IsValid)
    {t s l e b : ℕ} (ht1 : t ≠ 342) (ht2 : t ≠ 308) (ht3 : t ≠ 330)
    (hs : s ≤ 4 * I.triples.length * I.triples.length)
    (hl : l ≤ 4 * I.triples.length) (he : e ≤ 2 * I.numElts) (hb : b ≤ 4) :
    let q := I.numElts
    let K := I.triples.length
    ((List.range q).map fun i =>
      ((pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 1 ::
          List.replicate ((I.triples.filter fun t => decide (t.1 = i)).length - 1)
            (pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 2)) ++
        (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 1 ::
          List.replicate ((I.triples.filter fun t => decide (t.2.1 = i)).length - 1)
            (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 2)) ++
        (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 4 ::
          List.replicate ((I.triples.filter fun t => decide (t.2.2 = i)).length - 1)
            (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 2))).count
        (pack3Part q K t s l e b)).sum = 0 := by
  intro q K
  apply List.sum_eq_zero; intro c hc
  simp only [List.mem_map, List.mem_range] at hc; rcases hc with ⟨i, hi, rfl⟩
  rw [List.count_eq_zero]; intro hm
  simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hm
  rcases hm with ((h | ⟨_, h⟩) | (h | ⟨_, h⟩)) | (h | ⟨_, h⟩) <;>
    have := peq h (hs1 := by nlinarith) <;> omega

private lemma count_triple_item_eq_one {I : ThreeDMInstance} (hI : I.IsValid)
    (r : Fin I.triples.length) {tag s l e : ℕ}
    (ht : (tag = 312 ∧ s = 2 * I.triples.length * I.triples.length - r.1 * r.1 ∧
            l = 2 * I.triples.length - r.1 ∧ e = I.numElts - I.triples[r].1) ∨
          (tag = 343 ∧ s = 2 * I.triples.length * I.triples.length - r.1 * r.1 ∧
            l = 2 * I.triples.length - r.1 ∧ e = I.numElts - I.triples[r].2.1) ∨
          (tag = 303 ∧ s = 2 * I.triples.length * I.triples.length + 2 * r.1 * r.1 ∧
            l = 2 * I.triples.length + 2 * r.1 ∧ e = I.numElts - I.triples[r].2.2)) :
    (threeDMToThreePart I).items.count
      (pack3Part I.numElts I.triples.length tag s l e 2) = 1 := by
  let q := I.numElts; let K := I.triples.length; let P := threeDMToThreePart I
  have htr := hI.2.1 _ (List.getElem_mem r.2)
  have hrlt : r.1 < K := r.2
  change P.items.count (pack3Part q K tag s l e 2) = 1
  simp only [P, threeDMToThreePart_eq, List.count_append, count_flatMap]
  have he0 := count_elemItems_eq_zero hI (t := tag) (s := s) (l := l) (e := e) (b := 2)
    (by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
    (by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
    (by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
    (by rcases ht with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact le_trans (Nat.sub_le _ _) (by nlinarith)
        · exact le_trans (Nat.sub_le _ _) (by nlinarith)
        · nlinarith)
    (by rcases ht with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
    (by rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> omega)
    (by omega)
  simp only [List.count_append] at he0
  dsimp only [q, K] at he0 ⊢
  rw [he0, Nat.zero_add, list_sum_range_nat, Finset.sum_eq_single r.1]
  · rw [List.getD_eq_getElem _ _ r.2]
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    · simp only [List.count_cons, List.count_nil, Fin.getElem_fin, beq_iff_eq, ite_true, zero_add]
      repeat (rw [ite_eq_right (fun h => by exfalso; have := peq h; omega)])
  · intro r' hr' hne
    have hr'' := Finset.mem_range.mp hr'
    rw [List.count_eq_zero]; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases ht with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hm with h | h | h | h | h | h | h | h | h <;>
        have := peq h <;> omega
  · intro h; exact absurd (Finset.mem_range.mpr r.2) h

private lemma count_OW {I : ThreeDMInstance} (hI : I.IsValid) (r : Fin I.triples.length) :
    (threeDMToThreePart I).items.count
      (pack3Part I.numElts I.triples.length 312
        (2 * I.triples.length * I.triples.length - r.1 * r.1) (2 * I.triples.length - r.1)
        (I.numElts - I.triples[r].1) 2) = 1 :=
  count_triple_item_eq_one hI r (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

private lemma count_OX {I : ThreeDMInstance} (hI : I.IsValid) (r : Fin I.triples.length) :
    (threeDMToThreePart I).items.count
      (pack3Part I.numElts I.triples.length 343
        (2 * I.triples.length * I.triples.length - r.1 * r.1) (2 * I.triples.length - r.1)
        (I.numElts - I.triples[r].2.1) 2) = 1 :=
  count_triple_item_eq_one hI r (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

private lemma count_OY {I : ThreeDMInstance} (hI : I.IsValid) (r : Fin I.triples.length) :
    (threeDMToThreePart I).items.count
      (pack3Part I.numElts I.triples.length 303
        (2 * I.triples.length * I.triples.length + 2 * r.1 * r.1) (2 * I.triples.length + 2 * r.1)
        (I.numElts - I.triples[r].2.2) 2) = 1 :=
  count_triple_item_eq_one hI r (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

private lemma ne_bin_of_same_tag {I : ThreeDMInstance} (hI : I.IsValid) {m : ℕ}
    (hlen3 : (threeDMToThreePart I).items.length = 3 * m)
    {assign : Fin (threeDMToThreePart I).items.length → Fin m}
    (hassign : ∀ b : Fin m,
      (Finset.univ.filter fun i => assign i = b).card = 3 ∧
      (∑ i ∈ Finset.univ.filter fun i => assign i = b, (threeDMToThreePart I).items[i]) =
        (threeDMToThreePart I).target)
    {a b : Fin (threeDMToThreePart I).items.length} {tag sa la ea ba sb lb eb bb : ℕ}
    (ha : (threeDMToThreePart I).items[a] = pack3Part I.numElts I.triples.length tag sa la ea ba)
    (hb : (threeDMToThreePart I).items[b] = pack3Part I.numElts I.triples.length tag sb lb eb bb)
    (hab : a ≠ b)
    (hsa : sa < 16 * I.triples.length * I.triples.length + 1)
    (hsb : sb < 16 * I.triples.length * I.triples.length + 1)
    (hla : la < 16 * I.triples.length + 1) (hlb : lb < 16 * I.triples.length + 1)
    (hea : ea < 8 * I.numElts + 1) (heb : eb < 8 * I.numElts + 1)
    (hba : ba < 16) (hbb : bb < 16) : assign a ≠ assign b := by
  have hbin_shape := threeDMToThreePart_bin_shape hI hlen3 hassign
  intro heq_as
  obtain ⟨i₁, i₂, i₃, hset, h12, h13, h23, hcase⟩ := hbin_shape (assign a)
  have hma : a ∈ ({i₁, i₂, i₃} : Finset _) := by
    rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hmb : b ∈ ({i₁, i₂, i₃} : Finset _) := by
    rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_as.symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
  have h3tags : ∀ {t1 s1 l1 e1 b1 t2 s2 l2 e2 b2 t3 s3 l3 e3 b3 : ℕ},
      (threeDMToThreePart I).items[i₁] = pack3Part I.numElts I.triples.length t1 s1 l1 e1 b1 →
      (threeDMToThreePart I).items[i₂] = pack3Part I.numElts I.triples.length t2 s2 l2 e2 b2 →
      (threeDMToThreePart I).items[i₃] = pack3Part I.numElts I.triples.length t3 s3 l3 e3 b3 →
      s1 < 16 * I.triples.length * I.triples.length + 1 →
      s2 < 16 * I.triples.length * I.triples.length + 1 →
      s3 < 16 * I.triples.length * I.triples.length + 1 →
      l1 < 16 * I.triples.length + 1 → l2 < 16 * I.triples.length + 1 →
      l3 < 16 * I.triples.length + 1 →
      e1 < 8 * I.numElts + 1 → e2 < 8 * I.numElts + 1 → e3 < 8 * I.numElts + 1 →
      b1 < 16 → b2 < 16 → b3 < 16 →
      t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 → False := by
    intro t1 s1 l1 e1 b1 t2 s2 l2 e2 b2 t3 s3 l3 e3 b3 h1 h2 h3
      hs1 hs2 hs3 hl1 hl2 hl3 he1 he2 he3 hb1 hb2 hb3 h12t h13t h23t
    have hta : tag = t1 ∧ a = i₁ ∨ tag = t2 ∧ a = i₂ ∨ tag = t3 ∧ a = i₃ := by
      rcases hma with rfl | rfl | rfl
      · left; exact ⟨(peq (ha.symm.trans h1) (hb1 := hba) (hb2 := hb1) (he1 := hea) (he2 := he1)
          (hl1 := hla) (hl2 := hl1) (hs1 := hsa) (hs2 := hs1)).1, rfl⟩
      · right; left; exact ⟨(peq (ha.symm.trans h2) (hb1 := hba) (hb2 := hb2) (he1 := hea)
          (he2 := he2) (hl1 := hla) (hl2 := hl2) (hs1 := hsa) (hs2 := hs2)).1, rfl⟩
      · right; right; exact ⟨(peq (ha.symm.trans h3) (hb1 := hba) (hb2 := hb3) (he1 := hea)
          (he2 := he3) (hl1 := hla) (hl2 := hl3) (hs1 := hsa) (hs2 := hs3)).1, rfl⟩
    have htb : tag = t1 ∧ b = i₁ ∨ tag = t2 ∧ b = i₂ ∨ tag = t3 ∧ b = i₃ := by
      rcases hmb with rfl | rfl | rfl
      · left; exact ⟨(peq (hb.symm.trans h1) (hb1 := hbb) (hb2 := hb1) (he1 := heb) (he2 := he1)
          (hl1 := hlb) (hl2 := hl1) (hs1 := hsb) (hs2 := hs1)).1, rfl⟩
      · right; left; exact ⟨(peq (hb.symm.trans h2) (hb1 := hbb) (hb2 := hb2) (he1 := heb)
          (he2 := he2) (hl1 := hlb) (hl2 := hl2) (hs1 := hsb) (hs2 := hs2)).1, rfl⟩
      · right; right; exact ⟨(peq (hb.symm.trans h3) (hb1 := hbb) (hb2 := hb3) (he1 := heb)
          (he2 := he3) (hl1 := hlb) (hl2 := hl3) (hs1 := hsb) (hs2 := hs3)).1, rfl⟩
    rcases hta with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ <;>
      rcases htb with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ <;>
      first
      | exact hab rfl
      | exact absurd (ht1.symm.trans ht2) h12t
      | exact absurd (ht1.symm.trans ht2) h13t
      | exact absurd (ht1.symm.trans ht2) h23t
      | exact absurd (ht2.symm.trans ht1) h12t
      | exact absurd (ht2.symm.trans ht1) h13t
      | exact absurd (ht2.symm.trans ht1) h23t
  rcases hcase with ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩ |
    ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩
  · exact h3tags h1 h2 h3 s0 sm1 (s1 (by omega)) (by omega) (by omega) (by omega)
      (e_tri1 hI r') (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  · exact h3tags h1 h2 h3 s0 sm1 (s1 (by omega)) (by omega) (by omega) (by omega)
      (e_tri2 hI r') (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  · exact h3tags h1 h2 h3 s0 (s2 (by omega)) sm1 (by omega) (by omega) (by omega)
      (e_tri3 hI r') (by omega) (by omega) (by have := b'.2; omega) (by omega) (by omega)
      (by decide) (by decide) (by decide)
  · exact h3tags h1 h2 h3 (s1 (by omega)) (s1 (by omega)) sm1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide)


private lemma bad_bin_pair {I : ThreeDMInstance} (hI : I.IsValid) {m : ℕ}
    (hlen3 : (threeDMToThreePart I).items.length = 3 * m)
    {assign : Fin (threeDMToThreePart I).items.length → Fin m}
    (hassign : ∀ b : Fin m,
      (Finset.univ.filter fun i => assign i = b).card = 3 ∧
      (∑ i ∈ Finset.univ.filter fun i => assign i = b, (threeDMToThreePart I).items[i]) =
        (threeDMToThreePart I).target)
    {a b : Fin (threeDMToThreePart I).items.length} {ta sa la ea ba tb sb lb eb bb : ℕ}
    (has : assign a = assign b)
    (ha : (threeDMToThreePart I).items[a] = pack3Part I.numElts I.triples.length ta sa la ea ba)
    (hb : (threeDMToThreePart I).items[b] = pack3Part I.numElts I.triples.length tb sb lb eb bb)
    (hsa : sa < 16 * I.triples.length * I.triples.length + 1)
    (hsb : sb < 16 * I.triples.length * I.triples.length + 1)
    (hla : la < 16 * I.triples.length + 1) (hlb : lb < 16 * I.triples.length + 1)
    (hea : ea < 8 * I.numElts + 1) (heb : eb < 8 * I.numElts + 1)
    (hba : ba < 16) (hbb : bb < 16)
    (hforbid : ∀ t1 t2 t3,
      ((t1 = 342 ∧ t2 = 312 ∧ t3 = 315) ∨ (t1 = 308 ∧ t2 = 343 ∧ t3 = 318) ∨
       (t1 = 330 ∧ t2 = 303 ∧ t3 = 336) ∨ (t1 = 315 ∧ t2 = 318 ∧ t3 = 336)) →
      ¬ ((ta = t1 ∨ ta = t2 ∨ ta = t3) ∧ (tb = t1 ∨ tb = t2 ∨ tb = t3))) : False := by
  have hbin_shape := threeDMToThreePart_bin_shape hI hlen3 hassign
  obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign a)
  have hma : a ∈ ({i₁, i₂, i₃} : Finset _) := by
    rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hmb : b ∈ ({i₁, i₂, i₃} : Finset _) := by
    rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, has.symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
  have hcheck : ∀ {t1 s1 l1 e1 b1 t2 s2 l2 e2 b2 t3 s3 l3 e3 b3 : ℕ},
      (threeDMToThreePart I).items[i₁] = pack3Part I.numElts I.triples.length t1 s1 l1 e1 b1 →
      (threeDMToThreePart I).items[i₂] = pack3Part I.numElts I.triples.length t2 s2 l2 e2 b2 →
      (threeDMToThreePart I).items[i₃] = pack3Part I.numElts I.triples.length t3 s3 l3 e3 b3 →
      s1 < 16 * I.triples.length * I.triples.length + 1 →
      s2 < 16 * I.triples.length * I.triples.length + 1 →
      s3 < 16 * I.triples.length * I.triples.length + 1 →
      l1 < 16 * I.triples.length + 1 → l2 < 16 * I.triples.length + 1 →
      l3 < 16 * I.triples.length + 1 →
      e1 < 8 * I.numElts + 1 → e2 < 8 * I.numElts + 1 → e3 < 8 * I.numElts + 1 →
      b1 < 16 → b2 < 16 → b3 < 16 →
      ((t1 = 342 ∧ t2 = 312 ∧ t3 = 315) ∨ (t1 = 308 ∧ t2 = 343 ∧ t3 = 318) ∨
       (t1 = 330 ∧ t2 = 303 ∧ t3 = 336) ∨ (t1 = 315 ∧ t2 = 318 ∧ t3 = 336)) → False := by
    intro t1 s1 l1 e1 b1 t2 s2 l2 e2 b2 t3 s3 l3 e3 b3 h1 h2 h3
      hs1 hs2 hs3 hl1 hl2 hl3 he1 he2 he3 hb1 hb2 hb3 ht
    refine hforbid t1 t2 t3 ht ⟨?_, ?_⟩
    · rcases hma with rfl | rfl | rfl
      · left; exact (peq (ha.symm.trans h1) (hb1 := hba) (hb2 := hb1) (he1 := hea) (he2 := he1)
          (hl1 := hla) (hl2 := hl1) (hs1 := hsa) (hs2 := hs1)).1
      · right; left; exact (peq (ha.symm.trans h2) (hb1 := hba) (hb2 := hb2) (he1 := hea)
          (he2 := he2) (hl1 := hla) (hl2 := hl2) (hs1 := hsa) (hs2 := hs2)).1
      · right; right; exact (peq (ha.symm.trans h3) (hb1 := hba) (hb2 := hb3) (he1 := hea)
          (he2 := he3) (hl1 := hla) (hl2 := hl3) (hs1 := hsa) (hs2 := hs3)).1
    · rcases hmb with rfl | rfl | rfl
      · left; exact (peq (hb.symm.trans h1) (hb1 := hbb) (hb2 := hb1) (he1 := heb) (he2 := he1)
          (hl1 := hlb) (hl2 := hl1) (hs1 := hsb) (hs2 := hs1)).1
      · right; left; exact (peq (hb.symm.trans h2) (hb1 := hbb) (hb2 := hb2) (he1 := heb)
          (he2 := he2) (hl1 := hlb) (hl2 := hl2) (hs1 := hsb) (hs2 := hs2)).1
      · right; right; exact (peq (hb.symm.trans h3) (hb1 := hbb) (hb2 := hb3) (he1 := heb)
          (he2 := he3) (hl1 := hlb) (hl2 := hl3) (hs1 := hsb) (hs2 := hs3)).1
  rcases hcase with ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩ |
    ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩
  · exact hcheck h1 h2 h3 s0 sm1 (s1 (by omega)) (by omega) (by omega) (by omega)
      (e_tri1 hI r') (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact hcheck h1 h2 h3 s0 sm1 (s1 (by omega)) (by omega) (by omega) (by omega)
      (e_tri2 hI r') (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact hcheck h1 h2 h3 s0 (s2 (by omega)) sm1 (by omega) (by omega) (by omega)
      (e_tri3 hI r') (by omega) (by omega) (by have := b'.2; omega) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · exact hcheck h1 h2 h3 (s1 (by omega)) (s1 (by omega)) sm1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))

private lemma bin_wxy_dich {I : ThreeDMInstance} (hI : I.IsValid) {m : ℕ}
    (hlen3 : (threeDMToThreePart I).items.length = 3 * m)
    {assign : Fin (threeDMToThreePart I).items.length → Fin m}
    (hassign : ∀ b : Fin m,
      (Finset.univ.filter fun i => assign i = b).card = 3 ∧
      (∑ i ∈ Finset.univ.filter fun i => assign i = b, (threeDMToThreePart I).items[i]) =
        (threeDMToThreePart I).target)
    (r : Fin I.triples.length)
    {ow ox oy : Fin (threeDMToThreePart I).items.length}
    (howu : ∀ y, (threeDMToThreePart I).items[y] =
      pack3Part I.numElts I.triples.length 312
        (2 * I.triples.length * I.triples.length - r.1 * r.1) (2 * I.triples.length - r.1)
        (I.numElts - I.triples[r].1) 2 → y = ow)
    (hoxu : ∀ y, (threeDMToThreePart I).items[y] =
      pack3Part I.numElts I.triples.length 343
        (2 * I.triples.length * I.triples.length - r.1 * r.1) (2 * I.triples.length - r.1)
        (I.numElts - I.triples[r].2.1) 2 → y = ox)
    (hoyu : ∀ y, (threeDMToThreePart I).items[y] =
      pack3Part I.numElts I.triples.length 303
        (2 * I.triples.length * I.triples.length + 2 * r.1 * r.1) (2 * I.triples.length + 2 * r.1)
        (I.numElts - I.triples[r].2.2) 2 → y = oy) :
    let q := I.numElts
    let K := I.triples.length
    let P := threeDMToThreePart I
    (∀ (c : Fin 2) (wi : Fin P.items.length),
      P.items[wi] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) →
      (assign wi = assign ow ∧
        ∃ j, assign j = assign wi ∧
          P.items[j] = pack3Part q K 342 (2 * K * K) (2 * K) (q + I.triples[r].1) (2 - c.1)) ∨
      (∃ xi yi, assign xi = assign wi ∧ assign yi = assign wi ∧
        P.items[xi] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) ∧
        P.items[yi] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 -
          2 * c.1))) ∧
    (∀ (c : Fin 2) (xi : Fin P.items.length),
      P.items[xi] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) →
      (assign xi = assign ox ∧
        ∃ j, assign j = assign xi ∧
          P.items[j] = pack3Part q K 308 (2 * K * K) (2 * K) (q + I.triples[r].2.1) (2 - c.1)) ∨
      (∃ wi yi, assign wi = assign xi ∧ assign yi = assign xi ∧
        P.items[wi] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) ∧
        P.items[yi] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 -
          2 * c.1))) ∧
    (∀ (c : Fin 2) (yi : Fin P.items.length),
      P.items[yi] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 -
        2 * c.1) →
      (assign yi = assign oy ∧
        ∃ j, assign j = assign yi ∧
          P.items[j] = pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) (2 +
            2 * c.1)) ∨
      (∃ wi xi, assign wi = assign yi ∧ assign xi = assign yi ∧
        P.items[wi] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) ∧
        P.items[xi] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1))) := by
  intro q K P
  have hbin_shape := threeDMToThreePart_bin_shape hI hlen3 hassign
  have hbin_w : ∀ (c : Fin 2) (wi : Fin P.items.length),
      P.items[wi] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) →
      (assign wi = assign ow ∧
        ∃ j, assign j = assign wi ∧
          P.items[j] = pack3Part q K 342 (2 * K * K) (2 * K) (q + I.triples[r].1) (2 - c.1)) ∨
      (∃ xi yi, assign xi = assign wi ∧ assign yi = assign wi ∧
        P.items[xi] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) ∧
        P.items[yi] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 -
          2 * c.1)) := by
    intro c wi hwi
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign wi)
    have hmem : wi ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hcase with ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩ |
      ⟨r', b', h1, h2, h3⟩ | ⟨r', c', h1, h2, h3⟩
    · have hi3 : wi = i₃ := by
        rcases hmem with rfl | rfl | rfl
        · rw [hwi] at h1; have := peq h1; omega
        · rw [hwi] at h2; have := peq h2; omega
        · rfl
      subst hi3; rw [hwi] at h3
      have heq := peq h3
      have hr' : r' = r := Fin.ext (by omega)
      have hb' : b' = c := Fin.ext (by omega)
      subst hr'; subst hb'
      have hi2_ow : i₂ = ow := howu i₂ h2
      have hi2_as : assign i₂ = assign wi := by
        have : i₂ ∈ Finset.univ.filter fun i => assign i = assign wi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      have hi1_as : assign i₁ = assign wi := by
        have : i₁ ∈ Finset.univ.filter fun i => assign i = assign wi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      left; exact ⟨hi2_ow ▸ hi2_as.symm, i₁, hi1_as, h1⟩
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [hwi] at h1; have := peq h1; omega
      · rw [hwi] at h2; have := peq h2; omega
      · rw [hwi] at h3; have := peq h3; omega
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [hwi] at h1; have := peq h1; omega
      · rw [hwi] at h2; have := peq h2; omega
      · rw [hwi] at h3; have := peq h3; omega
    · have hi1 : wi = i₁ := by
        rcases hmem with rfl | rfl | rfl
        · rfl
        · rw [hwi] at h2; have := peq h2; omega
        · rw [hwi] at h3; have := peq h3; omega
      subst hi1; rw [hwi] at h1
      have heq := peq h1
      have hr' : r' = r := Fin.ext (by omega)
      have hc' : c' = c := Fin.ext (by omega)
      subst hr'; subst hc'
      have hi2_as : assign i₂ = assign wi := by
        have : i₂ ∈ Finset.univ.filter fun i => assign i = assign wi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      have hi3_as : assign i₃ = assign wi := by
        have : i₃ ∈ Finset.univ.filter fun i => assign i = assign wi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      right; exact ⟨i₂, i₃, hi2_as, hi3_as, h2, h3⟩
  -- Same for X and Y: an `SW_X(r, c)` is either in an X-selector bin with `ox` or in a Triple
  -- bin!
  have hbin_x : ∀ (c : Fin 2) (xi : Fin P.items.length),
      P.items[xi] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) →
      (assign xi = assign ox ∧
        ∃ j, assign j = assign xi ∧
          P.items[j] = pack3Part q K 308 (2 * K * K) (2 * K) (q + I.triples[r].2.1) (2 - c.1)) ∨
      (∃ wi yi, assign wi = assign xi ∧ assign yi = assign xi ∧
        P.items[wi] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) ∧
        P.items[yi] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 -
          2 * c.1)) := by
    intro c xi hxi
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign xi)
    have hmem : xi ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hcase with ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩ |
      ⟨r', b', h1, h2, h3⟩ | ⟨r', c', h1, h2, h3⟩
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [hxi] at h1; have := peq h1; omega
      · rw [hxi] at h2; have := peq h2; omega
      · rw [hxi] at h3; have := peq h3; omega
    · have hi3 : xi = i₃ := by
        rcases hmem with rfl | rfl | rfl
        · rw [hxi] at h1; have := peq h1; omega
        · rw [hxi] at h2; have := peq h2; omega
        · rfl
      subst hi3; rw [hxi] at h3
      have heq := peq h3
      have hr' : r' = r := Fin.ext (by omega)
      have hb' : b' = c := Fin.ext (by omega)
      subst hr'; subst hb'
      have hi2_ox : i₂ = ox := hoxu i₂ h2
      have hi2_as : assign i₂ = assign xi := by
        have : i₂ ∈ Finset.univ.filter fun i => assign i = assign xi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      have hi1_as : assign i₁ = assign xi := by
        have : i₁ ∈ Finset.univ.filter fun i => assign i = assign xi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      left; exact ⟨hi2_ox ▸ hi2_as.symm, i₁, hi1_as, h1⟩
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [hxi] at h1; have := peq h1; omega
      · rw [hxi] at h2; have := peq h2; omega
      · rw [hxi] at h3; have := peq h3; omega
    · have hi2 : xi = i₂ := by
        rcases hmem with rfl | rfl | rfl
        · rw [hxi] at h1; have := peq h1; omega
        · rfl
        · rw [hxi] at h3; have := peq h3; omega
      subst hi2; rw [hxi] at h2
      have heq := peq h2
      have hr' : r' = r := Fin.ext (by omega)
      have hc' : c' = c := Fin.ext (by omega)
      subst hr'; subst hc'
      have hi1_as : assign i₁ = assign xi := by
        have : i₁ ∈ Finset.univ.filter fun i => assign i = assign xi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      have hi3_as : assign i₃ = assign xi := by
        have : i₃ ∈ Finset.univ.filter fun i => assign i = assign xi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      right; exact ⟨i₁, i₃, hi1_as, hi3_as, h1, h3⟩
  have hbin_y : ∀ (c : Fin 2) (yi : Fin P.items.length),
      P.items[yi] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q (2 -
        2 * c.1) →
      (assign yi = assign oy ∧
        ∃ j, assign j = assign yi ∧
          P.items[j] = pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) (2 +
            2 * c.1)) ∨
      (∃ wi xi, assign wi = assign yi ∧ assign xi = assign yi ∧
        P.items[wi] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1) ∧
        P.items[xi] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q (2 + c.1)) := by
    intro c yi hyi
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign yi)
    have hmem : yi ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hcase with ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩ |
      ⟨r', b', h1, h2, h3⟩ | ⟨r', c', h1, h2, h3⟩
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [hyi] at h1; have := peq h1; omega
      · rw [hyi] at h2; have := peq h2; omega
      · rw [hyi] at h3; have := peq h3; omega
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [hyi] at h1; have := peq h1; omega
      · rw [hyi] at h2; have := peq h2; omega
      · rw [hyi] at h3; have := peq h3; omega
    · have hi3 : yi = i₃ := by
        rcases hmem with rfl | rfl | rfl
        · rw [hyi] at h1; have := peq h1; omega
        · rw [hyi] at h2; have := peq h2; omega
        · rfl
      subst hi3; rw [hyi] at h3
      have heq := peq h3
      have hr' : r' = r := Fin.ext (by omega)
      have hb' : b' = c := Fin.ext (by omega)
      subst hr'; subst hb'
      have hi2_oy : i₂ = oy := hoyu i₂ h2
      have hi2_as : assign i₂ = assign yi := by
        have : i₂ ∈ Finset.univ.filter fun i => assign i = assign yi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      have hi1_as : assign i₁ = assign yi := by
        have : i₁ ∈ Finset.univ.filter fun i => assign i = assign yi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      left; exact ⟨hi2_oy ▸ hi2_as.symm, i₁, hi1_as, h1⟩
    · have hi3 : yi = i₃ := by
        rcases hmem with rfl | rfl | rfl
        · rw [hyi] at h1; have := peq h1; omega
        · rw [hyi] at h2; have := peq h2; omega
        · rfl
      subst hi3; rw [hyi] at h3
      have heq := peq h3
      have hr' : r' = r := Fin.ext (by omega)
      have hc' : c' = c := Fin.ext (by omega)
      subst hr'; subst hc'
      have hi1_as : assign i₁ = assign yi := by
        have : i₁ ∈ Finset.univ.filter fun i => assign i = assign yi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      have hi2_as : assign i₂ = assign yi := by
        have : i₂ ∈ Finset.univ.filter fun i => assign i = assign yi := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      right; exact ⟨i₁, i₂, hi1_as, hi2_as, h1, h2⟩
  -- Also `w0` and `w1` cannot be in the SAME bin (`assign w0 ≠ assign w1`, since no bin has two
  -- tag-315 items!).
  exact ⟨hbin_w, hbin_x, hbin_y⟩

private lemma sw_dichotomy {I : ThreeDMInstance} (hI : I.IsValid) {m : ℕ}
    (hlen3 : (threeDMToThreePart I).items.length = 3 * m)
    {assign : Fin (threeDMToThreePart I).items.length → Fin m}
    (hassign : ∀ b : Fin m,
      (Finset.univ.filter fun i => assign i = b).card = 3 ∧
      (∑ i ∈ Finset.univ.filter fun i => assign i = b, (threeDMToThreePart I).items[i]) =
        (threeDMToThreePart I).target)
    (r : Fin I.triples.length) :
    let q := I.numElts
    let K := I.triples.length
    let P := threeDMToThreePart I
    let S : Finset (Fin K) :=
      Finset.univ.filter fun r =>
        ∃ i : Fin P.items.length,
          P.items[i] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 3 ∧
          ∃ j : Fin P.items.length, assign j = assign i ∧
            P.items[j] = pack3Part q K 342 (2 * K * K) (2 * K) (q + I.triples[r].1) 1
    (r ∈ S ↔
      ∃ j : Fin P.items.length,
        P.items[j] = pack3Part q K 308 (2 * K * K) (2 * K) (q + I.triples[r].2.1) 1 ∧
        ∃ k : Fin P.items.length, assign k = assign j ∧
          P.items[k] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 3) ∧
    (r ∈ S ↔
      ∃ j : Fin P.items.length,
        P.items[j] = pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) 4 ∧
        ∃ k : Fin P.items.length, assign k = assign j ∧
          P.items[k] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q 0) := by
  intro q K P S
  have hbin_shape := threeDMToThreePart_bin_shape hI hlen3 hassign
  have hcount_in_P := threeDMToThreePart_count_in_P P
  have hcount_SW := threeDMToThreePart_count_SW hI
  have huniq_idx : ∀ (x : ℕ), P.items.count x = 1 →
      ∃! idx : Fin P.items.length, P.items[idx] = x := by
    intro x hx
    rw [← hcount_in_P x, Finset.card_eq_one] at hx
    obtain ⟨idx, hidx⟩ := hx
    refine ⟨idx, ?_, fun j hj => ?_⟩
    · have : idx ∈ Finset.univ.filter fun i : Fin P.items.length => P.items[i] = x := by
        rw [hidx]; simp
      exact (Finset.mem_filter.mp this).2
    · have : j ∈ Finset.univ.filter fun i : Fin P.items.length => P.items[i] = x := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hidx, Finset.mem_singleton] at this; exact this
  have hcount_OW := count_OW hI r
  have hcount_OX := count_OX hI r
  have hcount_OY := count_OY hI r
  obtain ⟨w0, hw0, hw0u⟩ :=
    huniq_idx _ (hcount_SW r 315 _ _ 2 (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩))
  obtain ⟨w1, hw1, hw1u⟩ :=
    huniq_idx _ (hcount_SW r 315 _ _ 3 (Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩))
  obtain ⟨x0, hx0, hx0u⟩ :=
    huniq_idx _ (hcount_SW r 318 _ _ 2 (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩)))
  obtain ⟨x1, hx1, hx1u⟩ :=
    huniq_idx _ (hcount_SW r 318 _ _ 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩)))
  obtain ⟨y0, hy0, hy0u⟩ :=
    huniq_idx _ (hcount_SW r 336 _ _ 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inl rfl⟩)))
  obtain ⟨y1, hy1, hy1u⟩ :=
    huniq_idx _ (hcount_SW r 336 _ _ 0 (Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inr rfl⟩)))
  obtain ⟨ow, how, howu⟩ := huniq_idx _ hcount_OW
  obtain ⟨ox, hox, hoxu⟩ := huniq_idx _ hcount_OX
  obtain ⟨oy, hoy, hoyu⟩ := huniq_idx _ hcount_OY
  -- Helper: analyze the bin containing `ow` (must be W-selector with `w0` or `w1`!).
  have how_bin : assign w1 = assign ow ∨ assign w0 = assign ow := by
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign ow)
    have hmem : ow ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hcase with ⟨r', b', h1, h2, h3⟩ | ⟨r', b', h1, h2, h3⟩ |
      ⟨r', b', h1, h2, h3⟩ | ⟨r', c', h1, h2, h3⟩
    · have hi2 : ow = i₂ := by
        rcases hmem with rfl | rfl | rfl
        · rw [how] at h1; have := peq h1; omega
        · rfl
        · rw [how] at h3; have := peq h3; omega
      subst hi2; rw [how] at h2
      have hr_eq : r' = r := Fin.ext (by
        have := peq h2
        omega)
      subst hr_eq
      have hi3_as : assign i₃ = assign ow := by
        have : i₃ ∈ Finset.univ.filter fun i => assign i = assign ow := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      fin_cases b'
      · right; rw [← hw0u i₃ (by simpa using h3)]; exact hi3_as
      · left; rw [← hw1u i₃ (by simpa using h3)]; exact hi3_as
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [how] at h1; have := peq h1; omega
      · rw [how] at h2; have := peq h2; omega
      · rw [how] at h3; have := peq h3; omega
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [how] at h1; have := peq h1; omega
      · rw [how] at h2; have := peq h2; omega
      · rw [how] at h3; have := peq h3; omega
    · exfalso; rcases hmem with rfl | rfl | rfl
      · rw [how] at h1; have := peq h1; omega
      · rw [how] at h2; have := peq h2; omega
      · rw [how] at h3; have := peq h3; omega
  -- Similarly for `w0` and `w1`: whichever one is NOT with `ow` must be in a Triple bin with
  -- the matching `(x0, y0)` or `(x1, y1)`!
  obtain ⟨hbin_w, hbin_x, hbin_y⟩ := bin_wxy_dich hI hlen3 hassign r howu hoxu hoyu
  have hne_bin := @ne_bin_of_same_tag I hI m hlen3 assign hassign
  have hw01_ne : w0 ≠ w1 := fun h => by
    rw [h, hw1] at hw0
    have := peq hw0
    omega
  have hx01_ne : x0 ≠ x1 := fun h => by
    rw [h, hx1] at hx0
    have := peq hx0
    omega
  have hy01_ne : y0 ≠ y1 := fun h => by
    rw [h, hy1] at hy0
    have := peq hy0
    omega
  have hw_diff : assign w0 ≠ assign w1 :=
    hne_bin hw0 hw1 hw01_ne (s1 (by omega)) (s1 (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hx_diff : assign x0 ≠ assign x1 :=
    hne_bin hx0 hx1 hx01_ne (s1 (by omega)) (s1 (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hy_diff : assign y0 ≠ assign y1 :=
    hne_bin hy0 hy1 hy01_ne sm1 sm1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  -- Now derive both equivalences cleanly!
  have hbad := @bad_bin_pair I hI m hlen3 assign hassign
  have hrS_iff_w1ow : r ∈ S ↔ assign w1 = assign ow := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, j, hji, hj⟩
      have hi_eq : i = w1 := hw1u i hi; rw [hi_eq] at hji
      rcases hbin_w ⟨1, by omega⟩ w1 hw1 with ⟨h1, _⟩ | ⟨xi, _, hxi, _, hxp, _⟩
      · exact h1
      · exact False.elim (hbad (hji.trans hxi.symm) hj hxp s0 (s1 (by omega)) (by omega) (by omega)
          (e_tri1 hI r) (by omega) (by omega) (by omega) (by omega))
    · intro h1ow
      rcases hbin_w ⟨1, by omega⟩ w1 hw1 with ⟨_, j, hji, hj⟩ | ⟨xi, _, hxi, _, hxp, _⟩
      · exact ⟨w1, hw1, j, hji, hj⟩
      · exact False.elim (hbad (h1ow.symm.trans hxi.symm) how hxp sm1 (s1 (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hwx : assign w1 = assign ow → assign x1 = assign ox ∧ assign y1 = assign oy := by
    intro h1ow
    have hw0_not_ow : assign w0 ≠ assign ow := fun h => hw_diff (h.trans h1ow.symm)
    rcases hbin_w ⟨0, by omega⟩ w0 hw0 with ⟨h0ow, _⟩ | ⟨xi, yi, hxi, hyi, hxp, hyp⟩
    · exact absurd h0ow hw0_not_ow
    · have hxi_eq : xi = x0 := hx0u xi hxp; have hyi_eq : yi = y0 := hy0u yi hyp
      subst hxi_eq; subst hyi_eq
      constructor
      · rcases hbin_x ⟨1, by omega⟩ x1 hx1 with ⟨h1ox, _⟩ | ⟨wi', _, hwi', _, hwp', _⟩
        · exact h1ox
        · have hwi'_eq : wi' = w1 := hw1u wi' hwp'; rw [hwi'_eq] at hwi'
          exact False.elim (hbad (h1ow.symm.trans hwi') how hx1 sm1 (s1 (by omega))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · rcases hbin_y ⟨1, by omega⟩ y1 hy1 with ⟨h1oy, _⟩ | ⟨wi', _, hwi', _, hwp', _⟩
        · exact h1oy
        · have hwi'_eq : wi' = w1 := hw1u wi' hwp'; rw [hwi'_eq] at hwi'
          exact False.elim (hbad (h1ow.symm.trans hwi') how hy1 sm1 sm1
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hxw : assign x1 = assign ox → assign w1 = assign ow := by
    intro h1ox
    rcases how_bin with h | h0ow
    · exact h
    · have hw1_not : assign w1 ≠ assign ow := fun h => hw_diff (h0ow.trans h.symm)
      rcases hbin_w ⟨1, by omega⟩ w1 hw1 with ⟨h1ow, _⟩ | ⟨xi, _, hxi, _, hxp, _⟩
      · exact absurd h1ow hw1_not
      · have hxi_eq : xi = x1 := hx1u xi hxp; rw [hxi_eq] at hxi
        exact False.elim (hbad (h1ox.symm.trans hxi) hox hw1 sm1 (s1 (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hyw : assign y1 = assign oy → assign w1 = assign ow := by
    intro h1oy
    rcases how_bin with h | h0ow
    · exact h
    · have hw1_not : assign w1 ≠ assign ow := fun h => hw_diff (h0ow.trans h.symm)
      rcases hbin_w ⟨1, by omega⟩ w1 hw1 with ⟨h1ow, _⟩ | ⟨_, yi, _, hyi, _, hyp⟩
      · exact absurd h1ow hw1_not
      · have hyi_eq : yi = y1 := hy1u yi hyp; rw [hyi_eq] at hyi
        exact False.elim (hbad (h1oy.symm.trans hyi) hoy hw1 (s2 (by omega)) (s1 (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  constructor
  · rw [hrS_iff_w1ow]
    constructor
    · intro h1ow
      have h1ox := (hwx h1ow).1
      rcases hbin_x ⟨1, by omega⟩ x1 hx1 with ⟨_, j, hjx, hj⟩ | ⟨wi', _, hwi', _, hwp', _⟩
      · exact ⟨j, hj, x1, hjx.symm, hx1⟩
      · have hwi'w : wi' = w1 := hw1u wi' hwp'; rw [hwi'w] at hwi'
        exact False.elim (hbad (h1ox.symm.trans hwi'.symm) hox hw1 sm1 (s1 (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · rintro ⟨j, hj, k, hkj, hk⟩
      have hk_eq : k = x1 := hx1u k hk; rw [hk_eq] at hkj
      rcases hbin_x ⟨1, by omega⟩ x1 hx1 with ⟨h1ox, _⟩ | ⟨wi', _, hwi', _, hwp', _⟩
      · exact hxw h1ox
      · exact False.elim (hbad (hkj.symm.trans hwi'.symm) hj hwp' s0 (s1 (by omega))
          (by omega) (by omega) (e_tri2 hI r) (by omega) (by omega) (by omega) (by omega))
  · rw [hrS_iff_w1ow]
    constructor
    · intro h1ow
      have h1oy := (hwx h1ow).2
      rcases hbin_y ⟨1, by omega⟩ y1 hy1 with ⟨_, j, hjy, hj⟩ | ⟨wi', _, hwi', _, hwp', _⟩
      · exact ⟨j, hj, y1, hjy.symm, hy1⟩
      · have hwi'w : wi' = w1 := hw1u wi' hwp'; rw [hwi'w] at hwi'
        exact False.elim (hbad (h1oy.symm.trans hwi'.symm) hoy hw1 (s2 (by omega)) (s1 (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · rintro ⟨j, hj, k, hkj, hk⟩
      have hk_eq : k = y1 := hy1u k hk; rw [hk_eq] at hkj
      rcases hbin_y ⟨1, by omega⟩ y1 hy1 with ⟨h1oy, _⟩ | ⟨wi', _, hwi', _, hwp', _⟩
      · exact hyw h1oy
      · exact False.elim (hbad (hkj.symm.trans hwi'.symm) hj hwp' s0 (s1 (by omega))
          (by omega) (by omega) (e_tri3 hI r) (by omega) (by omega) (by omega) (by omega))

lemma threeDMToThreePart_sound {I : ThreeDMInstance} (hI : I.IsValid)
    (hmem : threeDMToThreePart I ∈ ThreePartition) : I ∈ ThreeDM := by
  set q := I.numElts
  set K := I.triples.length
  set P := threeDMToThreePart I
  have hKpos : 1 ≤ K := by
    have h0 := (hI.2.2 0 hI.1).1
    have hle := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 = 0)) I.triples
    omega
  obtain ⟨hPlen, hPbounds⟩ := threeDMToThreePart_len_and_bounds hI
  rcases hmem with ⟨m, _, hlen3, _, assign, hassign⟩
  have hm4K : m = 4 * K := by rw [hPlen] at hlen3; dsimp only [K]; omega
  refine ⟨hI, ?_⟩
  have hbin_shape := threeDMToThreePart_bin_shape hI hlen3 hassign
  have hcount_in_P := threeDMToThreePart_count_in_P P
  have hcount_EW1 := threeDMToThreePart_count_EW1 hI
  have hcount_EX1 := threeDMToThreePart_count_EX1 hI
  have hcount_EY1 := threeDMToThreePart_count_EY1 hI
  have hcount_SW := threeDMToThreePart_count_SW hI
  -- Define the matching set `S`: all `r : Fin K` whose `SW_W(r, 1)` item (`bit = 3`) is in a
  -- W-selector bin!
  let S : Finset (Fin K) :=
    Finset.univ.filter fun r =>
      ∃ i : Fin P.items.length,
        P.items[i] = pack3Part q K 315 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 3 ∧
        ∃ j : Fin P.items.length, assign j = assign i ∧
          P.items[j] = pack3Part q K 342 (2 * K * K) (2 * K) (q + I.triples[r].1) 1
  -- For every `r : Fin K`, its `SW_W(r, 1)` (`bit = 3`) and `SW_W(r, 0)` (`bit = 2`) are
  -- split: one goes to a W-selector bin (with `O_W(r)` and `E_W(w_r, b)`), the other to a
  -- Triple-consistency bin `{SW_W(r, c), SW_X(r, c), SW_Y(r, c)}`!
  -- Therefore: `r ∈ S ↔` `SW_W(r, 0)` is in a Triple-consistency bin with `c = 0`
  -- `↔` `SW_X(r, 0)` is in that same Triple-consistency bin `↔` `SW_X(r, 1)` is in an X-selector
  -- bin with `E_X(x_r, 1)` `↔` `SW_Y(r, 1)` is in a Y-selector bin with `E_Y(y_r, 1)`!
  have huniq_idx : ∀ (x : ℕ), P.items.count x = 1 →
      ∃! idx : Fin P.items.length, P.items[idx] = x := by
    intro x hx
    rw [← hcount_in_P x, Finset.card_eq_one] at hx
    obtain ⟨idx, hidx⟩ := hx
    refine ⟨idx, ?_, fun j hj => ?_⟩
    · have : idx ∈ Finset.univ.filter fun i : Fin P.items.length => P.items[i] = x := by
        rw [hidx]; simp
      exact (Finset.mem_filter.mp this).2
    · have : j ∈ Finset.univ.filter fun i : Fin P.items.length => P.items[i] = x := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hidx, Finset.mem_singleton] at this; exact this
  have hSW_dich : ∀ (r : Fin K),
      (r ∈ S ↔
        ∃ j : Fin P.items.length,
          P.items[j] = pack3Part q K 308 (2 * K * K) (2 * K) (q + I.triples[r].2.1) 1 ∧
          ∃ k : Fin P.items.length, assign k = assign j ∧
            P.items[k] = pack3Part q K 318 (2 * K * K + r.1 * r.1) (2 * K + r.1) q 3) ∧
      (r ∈ S ↔
        ∃ j : Fin P.items.length,
          P.items[j] = pack3Part q K 330 (2 * K * K) (2 * K) (q + I.triples[r].2.2) 4 ∧
          ∃ k : Fin P.items.length, assign k = assign j ∧
            P.items[k] = pack3Part q K 336 (2 * K * K - 2 * r.1 * r.1) (2 * K - 2 * r.1) q 0) :=
    fun r => sw_dichotomy hI hlen3 hassign r
  -- Finally, each `i < q` has a unique `E_W(i, 1)`, `E_X(i, 1)`, `E_Y(i, 1)` token, which pins
  -- down a unique `r ∈ S` covering `i` in `W`, `X`, and `Y` respectively!
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨ew, hew, hewu⟩ := huniq_idx _ (hcount_EW1 i hi)
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign ew)
    have hmew : ew ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmew
    rcases hcase with ⟨r0, b0, h1, h2, h3⟩ | ⟨_, _, h1, h2, h3⟩ |
      ⟨_, _, h1, h2, h3⟩ | ⟨_, _, h1, h2, h3⟩
    · have hew1 : ew = i₁ := by
        rcases hmew with rfl | rfl | rfl
        · rfl
        · rw [hew] at h2; have := peq h2; omega
        · rw [hew] at h3; have := peq h3; omega
      subst hew1; rw [hew] at h1
      have heq1 := peq h1
      have htr0 : I.triples[r0].1 = i := by omega
      have hb0 : b0 = ⟨1, by decide⟩ := by
        have h1' := heq1.2.2.2.2
        rcases b0 with ⟨v, hv⟩
        interval_cases v <;> simp at h1' ⊢
      subst hb0
      have hi3_as : assign i₃ = assign ew := by
        have : i₃ ∈ Finset.univ.filter fun x => assign x = assign ew := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      rw [Finset.card_eq_one]
      refine ⟨r0, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, S, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨wi, hwi, j, hji, hj⟩, hrw⟩
        rw [hrw] at hj
        have hj_eq : j = ew := hewu j hj
        rw [hj_eq] at hji
        have hwi_mem : wi ∈ ({ew, i₂, i₃} : Finset _) := by rw [← hset]; simp [hji]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwi_mem
        rcases hwi_mem with rfl | rfl | rfl
        · rw [hew] at hwi; have :=
          peq hwi; omega
        · rw [h2] at hwi; have :=
          peq hwi; omega
        · rw [h3] at hwi; have :=
          peq hwi
          exact Fin.ext (by omega)
      · rintro rfl
        exact ⟨⟨i₃, by simpa using h3, ew, hi3_as.symm, by rw [htr0]; exact hew⟩, htr0⟩
    · exfalso; rcases hmew with rfl | rfl | rfl
      · rw [hew] at h1; have := peq h1; omega
      · rw [hew] at h2; have := peq h2; omega
      · rw [hew] at h3; have := peq h3; omega
    · exfalso; rcases hmew with rfl | rfl | rfl
      · rw [hew] at h1; have := peq h1; omega
      · rw [hew] at h2; have := peq h2; omega
      · rw [hew] at h3; have := peq h3; omega
    · exfalso; rcases hmew with rfl | rfl | rfl
      · rw [hew] at h1; have := peq h1; omega
      · rw [hew] at h2; have := peq h2; omega
      · rw [hew] at h3; have := peq h3; omega
  · intro i hi
    obtain ⟨ex, hex, hexu⟩ := huniq_idx _ (hcount_EX1 i hi)
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign ex)
    have hmex : ex ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmex
    rcases hcase with ⟨_, _, h1, h2, h3⟩ | ⟨r0, b0, h1, h2, h3⟩ |
      ⟨_, _, h1, h2, h3⟩ | ⟨_, _, h1, h2, h3⟩
    · exfalso; rcases hmex with rfl | rfl | rfl
      · rw [hex] at h1; have := peq h1; omega
      · rw [hex] at h2; have := peq h2; omega
      · rw [hex] at h3; have := peq h3; omega
    · have hex1 : ex = i₁ := by
        rcases hmex with rfl | rfl | rfl
        · rfl
        · rw [hex] at h2; have := peq h2; omega
        · rw [hex] at h3; have := peq h3; omega
      subst hex1; rw [hex] at h1
      have heq1 := peq h1
      have htr0 : I.triples[r0].2.1 = i := by omega
      have hb0 : b0 = ⟨1, by decide⟩ := by
        have h1' := heq1.2.2.2.2
        rcases b0 with ⟨v, hv⟩
        interval_cases v <;> simp at h1' ⊢
      subst hb0
      have hi3_as : assign i₃ = assign ex := by
        have : i₃ ∈ Finset.univ.filter fun x => assign x = assign ex := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      rw [Finset.card_eq_one]
      refine ⟨r0, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      rw [(hSW_dich r).1]
      constructor
      · rintro ⟨⟨j, hj, xi, hxij, hxi⟩, hrx⟩
        rw [hrx] at hj
        have hj_eq : j = ex := hexu j hj
        rw [hj_eq] at hxij
        have hxi_mem : xi ∈ ({ex, i₂, i₃} : Finset _) := by rw [← hset]; simp [hxij]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxi_mem
        rcases hxi_mem with rfl | rfl | rfl
        · rw [hex] at hxi; have :=
          peq hxi; omega
        · rw [h2] at hxi; have :=
          peq hxi; omega
        · rw [h3] at hxi; have :=
          peq hxi
          exact Fin.ext (by omega)
      · rintro rfl
        exact ⟨⟨ex, by rw [htr0]; exact hex, i₃, hi3_as, by simpa using h3⟩, htr0⟩
    · exfalso; rcases hmex with rfl | rfl | rfl
      · rw [hex] at h1; have := peq h1; omega
      · rw [hex] at h2; have := peq h2; omega
      · rw [hex] at h3; have := peq h3; omega
    · exfalso; rcases hmex with rfl | rfl | rfl
      · rw [hex] at h1; have := peq h1; omega
      · rw [hex] at h2; have := peq h2; omega
      · rw [hex] at h3; have := peq h3; omega
  · intro i hi
    obtain ⟨ey, hey, heyu⟩ := huniq_idx _ (hcount_EY1 i hi)
    obtain ⟨i₁, i₂, i₃, hset, _, _, _, hcase⟩ := hbin_shape (assign ey)
    have hmey : ey ∈ ({i₁, i₂, i₃} : Finset _) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmey
    rcases hcase with ⟨_, _, h1, h2, h3⟩ | ⟨_, _, h1, h2, h3⟩ |
      ⟨r0, b0, h1, h2, h3⟩ | ⟨_, _, h1, h2, h3⟩
    · exfalso; rcases hmey with rfl | rfl | rfl
      · rw [hey] at h1; have := peq h1; omega
      · rw [hey] at h2; have := peq h2; omega
      · rw [hey] at h3; have := peq h3; omega
    · exfalso; rcases hmey with rfl | rfl | rfl
      · rw [hey] at h1; have := peq h1; omega
      · rw [hey] at h2; have := peq h2; omega
      · rw [hey] at h3; have := peq h3; omega
    · have hey1 : ey = i₁ := by
        rcases hmey with rfl | rfl | rfl
        · rfl
        · rw [hey] at h2; have := peq h2; omega
        · rw [hey] at h3; have := peq h3; omega
      subst hey1; rw [hey] at h1
      have heq1 := peq h1
      have htr0 : I.triples[r0].2.2 = i := by omega
      have hb0 : b0 = ⟨1, by decide⟩ := by
        have h1' := heq1.2.2.2.2
        rcases b0 with ⟨v, hv⟩
        interval_cases v <;> simp at h1' ⊢
      subst hb0
      have hi3_as : assign i₃ = assign ey := by
        have : i₃ ∈ Finset.univ.filter fun x => assign x = assign ey := by rw [hset]; simp
        exact (Finset.mem_filter.mp this).2
      rw [Finset.card_eq_one]
      refine ⟨r0, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      rw [(hSW_dich r).2]
      constructor
      · rintro ⟨⟨j, hj, yi, hyij, hyi⟩, hry⟩
        rw [hry] at hj
        have hj_eq : j = ey := heyu j hj
        rw [hj_eq] at hyij
        have hyi_mem : yi ∈ ({ey, i₂, i₃} : Finset _) := by rw [← hset]; simp [hyij]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyi_mem
        rcases hyi_mem with rfl | rfl | rfl
        · rw [hey] at hyi; have :=
          peq hyi; omega
        · rw [h2] at hyi; have :=
          peq hyi; omega
        · rw [h3] at hyi; have :=
          peq hyi
          exact Fin.ext (by omega)
      · rintro rfl
        exact ⟨⟨ey, by rw [htr0]; exact hey, i₃, hi3_as, by simpa using h3⟩, htr0⟩
    · exfalso; rcases hmey with rfl | rfl | rfl
      · rw [hey] at h1; have := peq h1; omega
      · rw [hey] at h2; have := peq h2; omega
      · rw [hey] at h3; have := peq h3; omega

end Papers.arxiv_2403_02198
