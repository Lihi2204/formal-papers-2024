module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.SubsetSumAnalysis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cardinality Scaling Bound and Binary Recursion Tree (Section 4.4)

Formalizes the combinatorial cardinality scaling bound (`main.tex:697`) and the deterministic
binary-split recursion tree (`main.tex:699-705`) used to eliminate the prior size estimate $s$
in Section 4.4:
- **`scaling_card_bound` / `scaling_card_bound_of_ge_two`**:
  $|\mathcal{S}(X_1 \sqcup X_2, t)| \le |\mathcal{S}(X_1, t/2)|^{4d} \cdot
  |\mathcal{S}(X_2, t/2)|^{4d} \cdot |X|^{4d}$ for $|X| \ge 2$ (and with $(|X| + 1)^{4d}$
  unconditionally).
- **`scaleTreeLevels`, `scaleTreeNodes`**: deterministic binary-tree level partitions, depth
  bound $\lceil \log_2 |X| \rceil$, and node count bound $\le |X| - 1$.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Section 4.4 cardinality scaling bound (`main.tex:697`) -/

private theorem multiset_le_add_split {α : Type*} {M A B : Multiset α}
    (h : M ≤ A + B) : ∃ M₁ M₂ : Multiset α, M₁ ≤ A ∧ M₂ ≤ B ∧ M = M₁ + M₂ := by
  classical
  refine ⟨M ∩ A, M - A, Multiset.inter_le_right, ?_, ?_⟩
  · rw [Multiset.le_iff_count]
    intro a
    have ha := Multiset.le_iff_count.1 h a
    rw [Multiset.count_add] at ha
    rw [Multiset.count_sub]
    omega
  · ext a
    rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega

private theorem heavy_multiset_card_le {d : ℕ} (t : ℕ) (M : Multiset (Fin d → ℕ))
    (hsum : M.sum ∈ box d t) (hheavy : ∀ x ∈ M, x ∉ box d (t / 4)) :
    M.card ≤ 3 * d := by
  have hcover : M.card ≤ ∑ j : Fin d, (M.filter fun x ↦ t / 4 + 1 ≤ x j).card := by
    clear hsum
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x S ih =>
      have hx : x ∉ box d (t / 4) := hheavy x (Multiset.mem_cons_self x S)
      have hex : ∃ j : Fin d, t / 4 + 1 ≤ x j := by
        by_contra h
        push Not at h
        exact hx (mem_box_iff.2 fun j ↦ by have := h j; omega)
      obtain ⟨j₀, hj₀⟩ := hex
      have ih' := ih fun y hy ↦ hheavy y (Multiset.mem_cons_of_mem hy)
      have hsum_step : ∑ j : Fin d, ((x ::ₘ S).filter fun y ↦ t / 4 + 1 ≤ y j).card =
          ∑ j : Fin d, (S.filter fun y ↦ t / 4 + 1 ≤ y j).card +
          ∑ j : Fin d, if t / 4 + 1 ≤ x j then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Multiset.filter_cons]
        split_ifs <;> simp [add_comm]
      have hpos : 1 ≤ ∑ j : Fin d, if t / 4 + 1 ≤ x j then 1 else 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin d ↦ if t / 4 + 1 ≤ x j then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        simpa [hj₀] using hle
      rw [Multiset.card_cons, hsum_step]
      omega
  have hcoord : ∀ j : Fin d, (M.filter fun x ↦ t / 4 + 1 ≤ x j).card ≤ 3 := by
    intro j
    have hmul : (M.filter fun x ↦ t / 4 + 1 ≤ x j).card * (t / 4 + 1) ≤ M.sum j := by
      have h1 : ∀ S : Multiset (Fin d → ℕ),
          (S.filter fun x ↦ t / 4 + 1 ≤ x j).card * (t / 4 + 1) ≤ S.sum j := by
        intro S
        induction S using Multiset.induction_on with
        | empty => simp
        | cons x S ih =>
          rw [Multiset.filter_cons, Multiset.sum_cons, Pi.add_apply]
          split_ifs with hxj
          · rw [Multiset.card_add, Multiset.card_singleton, add_comm 1, Nat.succ_mul]
            omega
          · simp only [zero_add]
            omega
      exact h1 M
    have hle_t : M.sum j ≤ t := mem_box_iff.1 hsum j
    have h4 : t < 4 * (t / 4 + 1) := by omega
    nlinarith
  calc
    M.card ≤ ∑ j : Fin d, (M.filter fun x ↦ t / 4 + 1 ≤ x j).card := hcover
    _ ≤ ∑ _j : Fin d, 3 := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 3 * d := by simp [Finset.sum_const, mul_comm]

private theorem greedy_split_quarter_aux {d : ℕ} (t : ℕ) :
    ∀ L : List (Fin d → ℕ), (∀ x ∈ L, x ∈ box d (t / 4)) →
      ∃ (chunks : List (List (Fin d → ℕ))) (rem : List (Fin d → ℕ)),
        (chunks ++ [rem]).flatten = L ∧
        rem.sum ∈ box d (t / 2) ∧
        (∀ C ∈ chunks, C.sum ∈ box d (t / 2) ∧ ∃ j : Fin d, t / 2 + 1 - t / 4 ≤ C.sum j) := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    intro hL
    by_cases hfit : L.sum ∈ box d (t / 2)
    · exact ⟨[], L, by simp, hfit, by simp⟩
    · have hex : ∃ k : ℕ, k ≤ L.length ∧ (L.take k).sum ∉ box d (t / 2) :=
        ⟨L.length, le_rfl, by simpa using hfit⟩
      classical
      let k := Nat.find hex
      have hk_spec : k ≤ L.length ∧ (L.take k).sum ∉ box d (t / 2) := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hzero : (L.take k).sum ∈ box d (t / 2) := by
          rw [hk0, List.take_zero, List.sum_nil]; exact zero_mem_box d (t / 2)
        exact hk_spec.2 hzero
      set k' := k - 1
      have hk_eq : k = k' + 1 := by omega
      have hk'_lt : k' < L.length := by omega
      set C := L.take k'
      have hC_box : C.sum ∈ box d (t / 2) := by
        by_contra hnot
        exact Nat.find_min hex (by omega : k' < k) ⟨by omega, hnot⟩
      have htake_succ : L.take k = C ++ [L[k']'hk'_lt] := by
        rw [hk_eq]
        exact List.take_succ_eq_append_getElem hk'_lt
      have hC_heavy : ∃ j : Fin d, t / 2 + 1 - t / 4 ≤ C.sum j := by
        have hnot : (C ++ [L[k']'hk'_lt]).sum ∉ box d (t / 2) := by
          rw [← htake_succ]; exact hk_spec.2
        have hexj : ∃ j : Fin d, t / 2 < (C ++ [L[k']'hk'_lt]).sum j := by
          by_contra h
          push Not at h
          exact hnot (mem_box_iff.2 h)
        obtain ⟨j, hj⟩ := hexj
        have hsum_eq : (C ++ [L[k']'hk'_lt]).sum j = C.sum j + (L[k']'hk'_lt) j := by
          simp [List.sum_append]
        have hy_le : (L[k']'hk'_lt) j ≤ t / 4 :=
          mem_box_iff.1 (hL _ (List.getElem_mem hk'_lt)) j
        exact ⟨j, by omega⟩
      have hk'_pos : 1 ≤ k' := by
        by_contra h0
        have hk0 : k' = 0 := by omega
        obtain ⟨j, hj⟩ := hC_heavy
        have hC0 : C.sum j = 0 := by
          dsimp only [C]; rw [hk0, List.take_zero, List.sum_nil]; rfl
        omega
      set R := L.drop k'
      have hR_len : R.length < n := by
        dsimp only [R]; rw [List.length_drop]; omega
      have hR_small : ∀ x ∈ R, x ∈ box d (t / 4) := fun x hx ↦
        hL x (List.mem_of_mem_drop hx)
      obtain ⟨chunks', rem, hflat', hrem', hch'⟩ := ih R.length hR_len R rfl hR_small
      refine ⟨C :: chunks', rem, ?_, hrem', ?_⟩
      · simp only [List.cons_append, List.flatten_cons, hflat']
        exact List.take_append_drop k' L
      · intro W hW
        rcases List.mem_cons.1 hW with rfl | hW'
        · exact ⟨hC_box, hC_heavy⟩
        · exact hch' W hW'

private theorem heavy_chunks_length_le {d : ℕ} (t : ℕ) (chunks : List (List (Fin d → ℕ)))
    (hsum : (chunks.map List.sum).sum ∈ box d t)
    (hheavy : ∀ C ∈ chunks, ∃ j : Fin d, t / 2 + 1 - t / 4 ≤ C.sum j) :
    chunks.length ≤ 3 * d := by
  have hcover : chunks.length ≤
      ∑ j : Fin d, (chunks.filter fun C ↦ decide (t / 2 + 1 - t / 4 ≤ C.sum j)).length := by
    clear hsum
    induction chunks with
    | nil => simp
    | cons C Cs ih =>
      obtain ⟨j₀, hj₀⟩ := hheavy C (List.mem_cons_self ..)
      have ih' := ih (fun W hW ↦ hheavy W (List.mem_cons_of_mem C hW))
      have hstep : ∑ j : Fin d,
          ((C :: Cs).filter fun W ↦ decide (t / 2 + 1 - t / 4 ≤ W.sum j)).length =
          ∑ j : Fin d, (Cs.filter fun W ↦ decide (t / 2 + 1 - t / 4 ≤ W.sum j)).length +
          ∑ j : Fin d, if t / 2 + 1 - t / 4 ≤ C.sum j then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [List.filter_cons]
        by_cases hj : t / 2 + 1 - t / 4 ≤ C.sum j
        · simp [hj]
        · simp [hj]
      have hpos : 1 ≤ ∑ j : Fin d, if t / 2 + 1 - t / 4 ≤ C.sum j then 1 else 0 := by
        have hle := Finset.single_le_sum
          (f := fun j : Fin d ↦ if t / 2 + 1 - t / 4 ≤ C.sum j then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        simpa [hj₀] using hle
      rw [List.length_cons, hstep]
      omega
  have hcoord : ∀ j : Fin d,
      (chunks.filter fun C ↦ decide (t / 2 + 1 - t / 4 ≤ C.sum j)).length ≤ 3 := by
    intro j
    have hmul : (chunks.filter fun C ↦ decide (t / 2 + 1 - t / 4 ≤ C.sum j)).length *
        (t / 2 + 1 - t / 4) ≤ (chunks.map List.sum).sum j := by
      have h1 : ∀ cs : List (List (Fin d → ℕ)),
          (cs.filter fun C ↦ decide (t / 2 + 1 - t / 4 ≤ C.sum j)).length *
            (t / 2 + 1 - t / 4) ≤ (cs.map List.sum).sum j := by
        intro cs
        induction cs with
        | nil => simp
        | cons C Cs ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons, Pi.add_apply]
          by_cases hC : t / 2 + 1 - t / 4 ≤ C.sum j
          · simp only [decide_eq_true hC, ↓reduceIte, List.length_cons, Nat.succ_mul]
            omega
          · simp only [decide_eq_false hC, Bool.false_eq_true, ↓reduceIte]
            omega
      exact h1 chunks
    have hle_t : (chunks.map List.sum).sum j ≤ t := mem_box_iff.1 hsum j
    have h4 : t < 4 * (t / 2 + 1 - t / 4) := by omega
    nlinarith
  calc
    chunks.length
      ≤ ∑ j : Fin d, (chunks.filter fun C ↦ decide (t / 2 + 1 - t / 4 ≤ C.sum j)).length := hcover
    _ ≤ ∑ _j : Fin d, 3 := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 3 * d := by simp [Finset.sum_const, mul_comm]

private theorem mem_sum_fin_const {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {A : Finset α} (h0 : (0 : α) ∈ A) :
    ∀ (m : ℕ) (l : List α), l.length ≤ m → (∀ a ∈ l, a ∈ A) → l.sum ∈ ∑ _ : Fin m, A
  | 0, [], _, _ => by simp
  | 0, _ :: _, hlen, _ => by simp at hlen
  | m + 1, [], _, _ => by
    rw [Fin.sum_univ_castSucc]
    have hih := mem_sum_fin_const h0 m [] (Nat.zero_le m) (by simp)
    simpa using Finset.add_mem_add hih h0
  | m + 1, a :: as, hlen, hall => by
    rw [Fin.sum_univ_castSucc, List.sum_cons, add_comm a as.sum]
    have hih := mem_sum_fin_const h0 m as (by simp at hlen; omega)
      (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))
    have ha : a ∈ A := hall a (List.mem_cons_self ..)
    exact Finset.add_mem_add hih ha

private theorem card_sum_fin_const_le {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) : ∀ m : ℕ, (∑ _ : Fin m, A).card ≤ A.card ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, pow_succ]
    exact Finset.card_add_le.trans (Nat.mul_le_mul_right A.card (card_sum_fin_const_le A m))

private theorem geom_sum_le_succ_pow (n : ℕ) :
    ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), n ^ k ≤ (n + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    have hih := geom_sum_le_succ_pow n m
    have hnp : n ^ (m + 1) ≤ (n + 1) ^ m * n := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) m)
    rw [Finset.sum_range_succ, pow_succ (n + 1) m]
    nlinarith

private theorem geom_sum_le_pow_of_ge_two {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (3 * d + 1), n ^ k ≤ n ^ (4 * d) := by
  have hgeom : ∀ m : ℕ, (n - 1) * ∑ k ∈ Finset.range (m + 1), n ^ k + 1 = n ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp; omega
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, add_right_comm, ih]
      have h1 : n ^ (m + 1) + (n - 1) * n ^ (m + 1) = n * n ^ (m + 1) := by
        have : 1 + (n - 1) = n := by omega
        calc
          n ^ (m + 1) + (n - 1) * n ^ (m + 1) = (1 + (n - 1)) * n ^ (m + 1) := by ring
          _ = n * n ^ (m + 1) := by rw [this]
      rw [pow_succ' n (m + 1)]
      exact h1
  have h1 := hgeom (3 * d)
  have h2 : n ≤ 2 * (n - 1) := by omega
  have h3 : 2 ≤ n ^ d := by
    calc
      2 ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ d := Nat.pow_le_pow_right (by omega) hd
  have h4 : (n - 1) * ∑ k ∈ Finset.range (3 * d + 1), n ^ k ≤ (n - 1) * n ^ (4 * d) := by
    calc
      (n - 1) * ∑ k ∈ Finset.range (3 * d + 1), n ^ k
        ≤ n ^ (3 * d + 1) := by omega
      _ = n * n ^ (3 * d) := pow_succ' n (3 * d)
      _ ≤ (2 * (n - 1)) * n ^ (3 * d) := Nat.mul_le_mul_right _ h2
      _ = (n - 1) * (2 * n ^ (3 * d)) := by ring
      _ ≤ (n - 1) * (n ^ d * n ^ (3 * d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (n - 1) * n ^ (4 * d) := by rw [← pow_add, show d + 3 * d = 4 * d by omega]
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

private def heavySubsums {d : ℕ} (X : List (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  (Finset.range (3 * d + 1)).biUnion fun k ↦
    (Finset.univ : Finset (Fin k → Fin X.length)).image fun g ↦
      ∑ r : Fin k, X[(g r).val]'(g r).isLt

private theorem card_heavySubsums_le_geom {d : ℕ} (X : List (Fin d → ℕ)) :
    (heavySubsums X).card ≤ ∑ k ∈ Finset.range (3 * d + 1), X.length ^ k := by
  calc
    (heavySubsums X).card ≤ ∑ k ∈ Finset.range (3 * d + 1),
        ((Finset.univ : Finset (Fin k → Fin X.length)).image fun g ↦
          ∑ r : Fin k, X[(g r).val]'(g r).isLt).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (3 * d + 1), X.length ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.card_image_le.trans ?_
        simp [Fintype.card_pi, Fintype.card_fin]

private theorem scaling_subset_decomposition {d : ℕ} (hd : 1 ≤ d)
    (X₁ X₂ : List (Fin d → ℕ)) (t : ℕ) :
    let X := X₁ ++ X₂
    subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ⊆
      heavySubsums X + (∑ _ : Fin (4 * d), subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)) +
          (∑ _ : Fin (4 * d), subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)) := by
  dsimp only
  set X := X₁ ++ X₂
  set H : Finset (Fin d → ℕ) := heavySubsums X
  intro z hz
  obtain ⟨hzs, hzbox⟩ := mem_subsetSumsUpTo_iff.1 hz
  obtain ⟨Y, hYle, rfl⟩ := mem_subsetSums_iff.1 hzs
  set Y_H := Y.filter fun x ↦ !decide (x ∈ box d (t / 4))
  set Y_L := Y.filter fun x ↦ decide (x ∈ box d (t / 4))
  have hYsplit : Y = Y_H + Y_L := by
    have h1 := Multiset.filter_add_not (fun x ↦ decide (x ∈ box d (t / 4))) Y
    simpa [Y_H, Y_L, add_comm] using h1.symm
  have hYH_box : Y_H.sum ∈ box d t := mem_box_iff.2 fun i ↦ by
    have hle : Y_H.sum i ≤ Y.sum i := by
      conv_rhs => rw [hYsplit, Multiset.sum_add, Pi.add_apply]
      exact Nat.le_add_right _ _
    exact hle.trans (hzbox i)
  have hYL_box : Y_L.sum ∈ box d t := mem_box_iff.2 fun i ↦ by
    have hle : Y_L.sum i ≤ Y.sum i := by
      conv_rhs => rw [hYsplit, Multiset.sum_add, Pi.add_apply]
      exact Nat.le_add_left _ _
    exact hle.trans (hzbox i)
  have hYH_card : Y_H.card ≤ 3 * d :=
    heavy_multiset_card_le t Y_H hYH_box fun x hx ↦ by
      have h1 := (Multiset.mem_filter.1 hx).2
      simpa using h1
  have hYH_mem : Y_H.sum ∈ H := by
    obtain ⟨L_H, hLH⟩ := Quotient.exists_rep Y_H
    have hLH_eq : (L_H : Multiset (Fin d → ℕ)) = Y_H := hLH
    have hLH_len : L_H.length ≤ 3 * d := by
      rw [← Multiset.coe_card, hLH_eq]; exact hYH_card
    have hLH_mem_X : ∀ r : Fin L_H.length, ∃ idx : Fin X.length, X[idx.val]'idx.isLt =
        L_H[r.val]'r.isLt := by
      intro r
      have hmemY : L_H[r.val]'r.isLt ∈ Y_H := by
        rw [← hLH_eq]; exact Multiset.mem_coe.2 (List.getElem_mem r.isLt)
      have hmemX : L_H[r.val]'r.isLt ∈ X :=
        Multiset.mem_coe.1 (Multiset.subset_of_le ((Multiset.filter_le _ _).trans hYle) hmemY)
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmemX
      exact ⟨⟨i, hi⟩, hget⟩
    choose g hg using hLH_mem_X
    refine Finset.mem_biUnion.2 ⟨L_H.length, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨g, Finset.mem_univ g, ?_⟩⟩
    have hsum_eq : (∑ r : Fin L_H.length, X[(g r).val]'(g r).isLt) = L_H.sum := by
      simp_rw [hg]
      rw [← list_sum_map_finRange]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hsum_eq, ← Multiset.sum_coe, hLH_eq]
  have hYL_le_add : Y_L ≤ (X₁ : Multiset (Fin d → ℕ)) + (X₂ : Multiset (Fin d → ℕ)) := by
    have h1 : Y_L ≤ (X : Multiset (Fin d → ℕ)) := (Multiset.filter_le _ _).trans hYle
    simpa [X, Multiset.coe_add] using h1
  obtain ⟨M₁, M₂, hM₁_le, hM₂_le, hYL_split⟩ := multiset_le_add_split hYL_le_add
  have hsplit_piece : ∀ (A : List (Fin d → ℕ)) (M : Multiset (Fin d → ℕ)),
      M ≤ (A : Multiset (Fin d → ℕ)) →
      M ≤ Y_L →
      M.sum ∈ box d t →
      M.sum ∈ ∑ _ : Fin (4 * d), subsetSumsUpTo d (A : Multiset (Fin d → ℕ)) (t / 2) := by
    intro A M hMA hMYL hMbox
    obtain ⟨L, hL⟩ := Quotient.exists_rep M
    have hL_eq : (L : Multiset (Fin d → ℕ)) = M := hL
    have hL_small : ∀ x ∈ L, x ∈ box d (t / 4) := fun x hx ↦ by
      have hxYL : x ∈ Y_L := Multiset.subset_of_le hMYL (hL_eq ▸ Multiset.mem_coe.2 hx)
      exact of_decide_eq_true (Multiset.mem_filter.1 hxYL).2
    obtain ⟨chunks, rem, hflat, hrem_box, hch⟩ := greedy_split_quarter_aux t L hL_small
    have hch_sum_box : (chunks.map List.sum).sum ∈ box d t := mem_box_iff.2 fun i ↦ by
      have hLsum : L.sum = (chunks.map List.sum).sum + rem.sum := by
        rw [← hflat, List.flatten_append, List.sum_append, List.flatten_singleton, List.sum_flatten]
      have h1 : (chunks.map List.sum).sum i ≤ L.sum i := by
        rw [hLsum, Pi.add_apply]; exact Nat.le_add_right _ _
      have h2 : L.sum i ≤ t := by
        have : L.sum = M.sum := by rw [← Multiset.sum_coe, hL_eq]
        rw [this]; exact mem_box_iff.1 hMbox i
      exact h1.trans h2
    have hch_len : chunks.length ≤ 3 * d :=
      heavy_chunks_length_le t chunks hch_sum_box fun C hC ↦ (hch C hC).2
    set allC := chunks ++ [rem]
    have hallC_len : allC.length ≤ 4 * d := by
      dsimp only [allC]; rw [List.length_append, List.length_singleton]; omega
    have hpiece_mem : ∀ C ∈ allC,
        C.sum ∈ subsetSumsUpTo d (A : Multiset (Fin d → ℕ)) (t / 2) := by
      intro C hC
      have hC_sub_L : (C : Multiset (Fin d → ℕ)) ≤ (L : Multiset (Fin d → ℕ)) := by
        have hsub_gen : ∀ l : List (List (Fin d → ℕ)), ∀ W ∈ l,
            (W : Multiset (Fin d → ℕ)) ≤ (l.map Multiset.ofList).sum := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons W' Ws ih =>
            intro W hW
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.1 hW with rfl | hW'
            · exact le_add_of_nonneg_right (Multiset.zero_le _)
            · exact (ih W hW').trans (le_add_of_nonneg_left (Multiset.zero_le _))
        have heq_gen : ∀ l : List (List (Fin d → ℕ)),
            (l.map Multiset.ofList).sum = (l.flatten : Multiset (Fin d → ℕ)) := by
          intro l
          induction l with
          | nil => simp
          | cons W' Ws ih => simp [List.flatten_cons, Multiset.coe_add, ih]
        have hsub := hsub_gen allC C hC
        rw [heq_gen allC, hflat] at hsub
        exact hsub
      have hC_box : C.sum ∈ box d (t / 2) := by
        rcases List.mem_append.1 hC with h1 | h2
        · exact (hch C h1).1
        · rw [List.mem_singleton.1 h2]; exact hrem_box
      refine mem_subsetSumsUpTo_iff.2 ⟨mem_subsetSums_iff.2 ⟨(C : Multiset (Fin d → ℕ)),
        hC_sub_L.trans (hL_eq.le.trans hMA), Multiset.sum_coe C⟩, mem_box_iff.1 hC_box⟩
    have hMsum : M.sum = (allC.map List.sum).sum := by
      rw [← hL_eq, Multiset.sum_coe, ← hflat, List.sum_flatten]
    rw [hMsum]
    refine mem_sum_fin_const (zero_mem_subsetSumsUpTo d _ (t / 2)) (4 * d) (allC.map List.sum)
      (by simpa using hallC_len) fun v hv ↦ ?_
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hv
    exact hpiece_mem C hC
  have hM₁_box : M₁.sum ∈ box d t := mem_box_iff.2 fun i ↦ by
    have hle : M₁.sum i ≤ Y_L.sum i := by
      rw [hYL_split, Multiset.sum_add, Pi.add_apply]; exact Nat.le_add_right _ _
    exact hle.trans (mem_box_iff.1 hYL_box i)
  have hM₂_box : M₂.sum ∈ box d t := mem_box_iff.2 fun i ↦ by
    have hle : M₂.sum i ≤ Y_L.sum i := by
      rw [hYL_split, Multiset.sum_add, Pi.add_apply]; exact Nat.le_add_left _ _
    exact hle.trans (mem_box_iff.1 hYL_box i)
  have hM₁_mem := hsplit_piece X₁ M₁ hM₁_le
    (hYL_split ▸ le_add_of_nonneg_right (Multiset.zero_le _)) hM₁_box
  have hM₂_mem := hsplit_piece X₂ M₂ hM₂_le
    (hYL_split ▸ le_add_of_nonneg_left (Multiset.zero_le _)) hM₂_box
  have hYsum : Y.sum = Y_H.sum + M₁.sum + M₂.sum := by
    rw [hYsplit, hYL_split, Multiset.sum_add, Multiset.sum_add, add_assoc]
  rw [hYsum]
  exact Finset.add_mem_add (Finset.add_mem_add hYH_mem hM₁_mem) hM₂_mem

private theorem scaling_card_bound_of_heavy {d B : ℕ} (hd : 1 ≤ d)
    (X₁ X₂ : List (Fin d → ℕ)) (t : ℕ) (hB : (heavySubsums (X₁ ++ X₂)).card ≤ B) :
    (subsetSumsUpTo d ((X₁ ++ X₂ : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) t).card ≤
      (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
      (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) * B := by
  set X := X₁ ++ X₂
  have hsub := scaling_subset_decomposition hd X₁ X₂ t
  have hS1 := card_sum_fin_const_le (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)) (4 * d)
  have hS2 := card_sum_fin_const_le (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)) (4 * d)
  have htot : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤
      (heavySubsums X).card *
        (∑ _ : Fin (4 * d), subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card *
        (∑ _ : Fin (4 * d), subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card :=
    (Finset.card_le_card hsub).trans
      (Finset.card_add_le.trans (Nat.mul_le_mul_right _ Finset.card_add_le))
  calc
    (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card
      ≤ B * (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
          (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) :=
        htot.trans (Nat.mul_le_mul (Nat.mul_le_mul hB hS1) hS2)
    _ = (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
          (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) * B := by ring

/-- **Section 4.4 cardinality scaling bound (`main.tex:697`, unconditional padding form)**:
for all `d`, `X₁`, `X₂`, `t`,
`|S(X₁ ++ X₂, t)| ≤ |S(X₁, t/2)|^(4d) * |S(X₂, t/2)|^(4d) * (|X₁ ++ X₂| + 1)^(4d)`. -/
theorem scaling_card_bound {d : ℕ} (X₁ X₂ : List (Fin d → ℕ)) (t : ℕ) :
    (subsetSumsUpTo d ((X₁ ++ X₂ : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) t).card ≤
      (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
      (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
      ((X₁ ++ X₂).length + 1) ^ (4 * d) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hle1 : (subsetSumsUpTo 0 ((X₁ ++ X₂ : List (Fin 0 → ℕ)) : Multiset (Fin 0 → ℕ)) t).card ≤
        1 := (Finset.card_le_card (subsetSumsUpTo_subset_box ..)).trans_eq (by simp [card_box])
    simpa using hle1
  · have hd : 1 ≤ d := by omega
    exact scaling_card_bound_of_heavy hd X₁ X₂ t
      (((card_heavySubsums_le_geom (X₁ ++ X₂)).trans
        (geom_sum_le_succ_pow (X₁ ++ X₂).length (3 * d))).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Section 4.4 exact cardinality scaling bound (`main.tex:697`)**:
for `|X₁ ++ X₂| ≥ 2`,
`|S(X₁ ++ X₂, t)| ≤ |S(X₁, t/2)|^(4d) * |S(X₂, t/2)|^(4d) * |X₁ ++ X₂|^(4d)`. -/
theorem scaling_card_bound_of_ge_two {d : ℕ} (X₁ X₂ : List (Fin d → ℕ)) (t : ℕ)
    (hX : 2 ≤ (X₁ ++ X₂).length) :
    (subsetSumsUpTo d ((X₁ ++ X₂ : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) t).card ≤
      (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
      (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card ^ (4 * d) *
      (X₁ ++ X₂).length ^ (4 * d) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hle1 : (subsetSumsUpTo 0 ((X₁ ++ X₂ : List (Fin 0 → ℕ)) : Multiset (Fin 0 → ℕ)) t).card ≤
        1 := (Finset.card_le_card (subsetSumsUpTo_subset_box ..)).trans_eq (by simp [card_box])
    simpa using hle1
  · have hd : 1 ≤ d := by omega
    exact scaling_card_bound_of_heavy hd X₁ X₂ t
      ((card_heavySubsums_le_geom (X₁ ++ X₂)).trans (geom_sum_le_pow_of_ge_two hX hd))

/-! ### Deterministic binary scaling tree (`main.tex:699-705`) -/

/-- Deterministic binary-tree partition of `X` at recursion depth `ℓ` in Section 4.4. -/
def scaleTreeLevels {d : ℕ} (X : List (Fin d → ℕ)) (t : ℕ) : ℕ → List (List (Fin d → ℕ))
  | 0 => if X.isEmpty then [] else [X]
  | ℓ + 1 =>
    if X.length ≤ 1 ∨ t ≤ 1 then []
    else
      let X₁ := X.take (X.length / 2)
      let X₂ := X.drop (X.length / 2)
      scaleTreeLevels X₁ (t / 2) ℓ ++ scaleTreeLevels X₂ (t / 2) ℓ
termination_by X.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- Level-0 equation for `scaleTreeLevels`. -/
theorem scaleTreeLevels_zero {d : ℕ} (X : List (Fin d → ℕ)) (t : ℕ) :
    scaleTreeLevels X t 0 = if X.isEmpty then [] else [X] := by
  rw [scaleTreeLevels]

/-- Successor-level equation for `scaleTreeLevels`. -/
theorem scaleTreeLevels_succ {d : ℕ} (X : List (Fin d → ℕ)) (t ℓ : ℕ) :
    scaleTreeLevels X t (ℓ + 1) =
      if X.length ≤ 1 ∨ t ≤ 1 then []
      else scaleTreeLevels (X.take (X.length / 2)) (t / 2) ℓ ++
        scaleTreeLevels (X.drop (X.length / 2)) (t / 2) ℓ := by
  rw [scaleTreeLevels]

/-- Number of internal recursive calls (invocations of Algorithm 3) in the Section 4.4 tree. -/
def scaleTreeNodes {d : ℕ} (X : List (Fin d → ℕ)) (t : ℕ) : ℕ :=
  if X.length ≤ 1 ∨ t ≤ 1 then 0
  else
    let X₁ := X.take (X.length / 2)
    let X₂ := X.drop (X.length / 2)
    1 + scaleTreeNodes X₁ (t / 2) + scaleTreeNodes X₂ (t / 2)
termination_by X.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- Equation lemma for `scaleTreeNodes`. -/
theorem scaleTreeNodes_eq {d : ℕ} (X : List (Fin d → ℕ)) (t : ℕ) :
    scaleTreeNodes X t =
      if X.length ≤ 1 ∨ t ≤ 1 then 0
      else 1 + scaleTreeNodes (X.take (X.length / 2)) (t / 2) +
        scaleTreeNodes (X.drop (X.length / 2)) (t / 2) := by
  rw [scaleTreeNodes]

/-- The binary scaling tree has at most `|X| - 1` internal recursive calls. -/
theorem scaleTreeNodes_le_sub_one {d : ℕ} (X : List (Fin d → ℕ)) (t : ℕ) :
    scaleTreeNodes X t ≤ X.length - 1 := by
  induction hn : X.length using Nat.strong_induction_on generalizing X t with
  | ind n ih =>
    rw [scaleTreeNodes_eq]
    split_ifs with hbase
    · omega
    · set X₁ := X.take (X.length / 2)
      set X₂ := X.drop (X.length / 2)
      have h1_len : X₁.length = X.length / 2 := by
        dsimp only [X₁]; rw [List.length_take]; omega
      have h2_len : X₂.length = X.length - X.length / 2 := by
        dsimp only [X₂]; rw [List.length_drop]
      have ih1 := ih X₁.length (by omega) X₁ (t / 2) rfl
      have ih2 := ih X₂.length (by omega) X₂ (t / 2) rfl
      omega

/-- Level-by-level invariants of `scaleTreeLevels`: at most `2^ℓ` parts, disjoint sub-multisets
of `X`, all non-empty, and empty above depth `Nat.clog 2 |X|`. -/
theorem scaleTreeLevels_inv {d : ℕ} (X : List (Fin d → ℕ)) (t : ℕ) :
    ∀ ℓ : ℕ,
      (scaleTreeLevels X t ℓ).length ≤ 2 ^ ℓ ∧
      ((scaleTreeLevels X t ℓ).map Multiset.ofList).sum ≤ (X : Multiset (Fin d → ℕ)) ∧
      (∀ Y ∈ scaleTreeLevels X t ℓ, 1 ≤ Y.length) ∧
      (Nat.clog 2 X.length < ℓ → scaleTreeLevels X t ℓ = []) := by
  induction hn : X.length using Nat.strong_induction_on generalizing X t with
  | ind n ih =>
    intro ℓ
    cases ℓ with
    | zero =>
      rw [scaleTreeLevels_zero]
      split_ifs with hemp
      · simp
      · have hpos : 1 ≤ X.length := by
          cases X with
          | nil => simp at hemp
          | cons _ _ => simp
        refine ⟨by simp, by simp, fun Y hY ↦ by rw [List.mem_singleton.1 hY]; exact hpos,
          fun h ↦ by omega⟩
    | succ ℓ' =>
      rw [scaleTreeLevels_succ]
      split_ifs with hbase
      · simp
      · set X₁ := X.take (X.length / 2)
        set X₂ := X.drop (X.length / 2)
        have h1_len : X₁.length = X.length / 2 := by
          dsimp only [X₁]; rw [List.length_take]; omega
        have h2_len : X₂.length = X.length - X.length / 2 := by
          dsimp only [X₂]; rw [List.length_drop]
        have ih1 := ih X₁.length (by omega) X₁ (t / 2) rfl ℓ'
        have ih2 := ih X₂.length (by omega) X₂ (t / 2) rfl ℓ'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.length_append, pow_succ]
          omega
        · rw [List.map_append, List.sum_append]
          have hXeq : (X₁ : Multiset (Fin d → ℕ)) + (X₂ : Multiset (Fin d → ℕ)) =
              (X : Multiset (Fin d → ℕ)) := by
            conv_rhs => rw [← List.take_append_drop (X.length / 2) X]
            exact (Multiset.coe_add _ _).symm
          rw [← hXeq]
          exact add_le_add ih1.2.1 ih2.2.1
        · intro Y hY
          rcases List.mem_append.1 hY with h1 | h2
          · exact ih1.2.2.1 Y h1
          · exact ih2.2.2.1 Y h2
        · intro hgt
          rw [← hn] at hgt
          have hclog_step : ∀ m : ℕ, 2 ≤ m → m ≤ (X.length + 1) / 2 →
              Nat.clog 2 m + 1 ≤ Nat.clog 2 X.length := by
            intro m _ hm
            have hpow : X.length ≤ 2 ^ Nat.clog 2 X.length :=
              Nat.le_pow_clog (by omega) X.length
            have hcl_pos : 1 ≤ Nat.clog 2 X.length := by
              have hne : Nat.clog 2 X.length ≠ 0 := by
                intro h0
                rw [h0, pow_zero] at hpow
                omega
              omega
            have hm_le : m ≤ 2 ^ (Nat.clog 2 X.length - 1) := by
              have h2p : 2 ^ Nat.clog 2 X.length = 2 * 2 ^ (Nat.clog 2 X.length - 1) := by
                conv_lhs => rw [show Nat.clog 2 X.length = (Nat.clog 2 X.length - 1) + 1 by omega,
                  pow_succ']
              omega
            have hcl_m : Nat.clog 2 m ≤ Nat.clog 2 X.length - 1 :=
              (Nat.clog_le_iff_le_pow (by omega)).2 hm_le
            omega
          have hcl1 : Nat.clog 2 X₁.length < ℓ' := by
            by_cases h1le : X₁.length ≤ 1
            · have h0 : Nat.clog 2 X₁.length = 0 :=
                Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2
                  (by simpa using h1le))
              have hXcl : 1 ≤ Nat.clog 2 X.length := by
                have hpow := Nat.le_pow_clog (by omega : 1 < 2) X.length
                by_contra h0'; push Not at h0'
                have : Nat.clog 2 X.length = 0 := by omega
                rw [this, pow_zero] at hpow; omega
              omega
            · have := hclog_step X₁.length (by omega) (by omega)
              omega
          have hcl2 : Nat.clog 2 X₂.length < ℓ' := by
            by_cases h2le : X₂.length ≤ 1
            · have h0 : Nat.clog 2 X₂.length = 0 :=
                Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2
                  (by simpa using h2le))
              have hXcl : 1 ≤ Nat.clog 2 X.length := by
                have hpow := Nat.le_pow_clog (by omega : 1 < 2) X.length
                by_contra h0'; push Not at h0'
                have : Nat.clog 2 X.length = 0 := by omega
                rw [this, pow_zero] at hpow; omega
              omega
            · have := hclog_step X₂.length (by omega) (by omega)
              omega
          rw [ih1.2.2.2 hcl1, ih2.2.2.2 hcl2, List.append_nil]

end Papers.arxiv_2410_21942
