module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15058.LambdaPathComplete

/-!
# Extremal Remoteness of `2`- and `3`-Edge-Connected Graphs

Formalizes Theorem 4.3 (`\label{theo:3-edge-conn}`, including Claims 1–3 and
`\eqref{eq:3-edge-conn-theo-1}`) and Corollary 4.4(a)–(b)
(`\label{coro:bound-in-terms-of-order-and-lambda}`, upper bounds and sharpness) from Section 4 of
Dankelmann, Mafunda, and Mallu (`arXiv:2405.15058v1`), under standard Lean axioms.

## Main declarations

- **Domain bounds for non-complete edge-connected graphs**:
  `nontrivial_of_ne_top`, `order_ge_of_isEdgeConnected_of_ne_top`,
  `card_edgeFinset_le_choose_two_sub_one_of_ne_top`,
  `card_le_maxTransmission_of_connected_of_ne_top`.
- **Theorem 4.3 via Claims 1–3**:
  `exists_isLambdaPathComplete_remoteness_ge`, `remoteness_le_pkLambda_of_isEdgeConnected`.
- **Corollary 4.4(a) and (b)**:
  `remoteness_le_of_isEdgeConnected_two`, `exists_isEdgeConnected_two_remoteness_eq`,
  `remoteness_le_of_isEdgeConnected_three`, `exists_isEdgeConnected_three_remoteness_eq`.
- **Concrete joint witness**: `thm_4_3_and_cor_4_4_fin_six_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.15058v1`):
- `\label{theo:3-edge-conn}` and `\label{eq:3-edge-conn-theo-1}` (lines 623–748):
  `exists_isLambdaPathComplete_remoteness_ge`, `remoteness_le_pkLambda_of_isEdgeConnected`.
- `\label{coro:bound-in-terms-of-order-and-lambda}` (lines 763–776):
  `remoteness_le_of_isEdgeConnected_two`, `exists_isEdgeConnected_two_remoteness_eq`,
  `remoteness_le_of_isEdgeConnected_three`, `exists_isEdgeConnected_three_remoteness_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

/-! ### 1. Domain Bounds from Edge-Connectivity and Non-Completeness -/

private lemma exists_ne_not_adj_of_ne_top {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra! hall
  apply hne; ext u v
  simp only [top_adj]
  exact ⟨Adj.ne, hall u v⟩

private lemma card_edgeFinset_eq_natCard {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = Nat.card H.edgeSet := by
  rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- Any non-complete simple graph `G ≠ ⊤` has at least two distinct vertices. -/
theorem nontrivial_of_ne_top {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊤) : Nontrivial V := by
  obtain ⟨u, v, huv, _⟩ := exists_ne_not_adj_of_ne_top hne
  exact ⟨⟨u, v, huv⟩⟩

/-- Any non-complete `lam`-edge-connected finite graph has order at least `lam + 2`. -/
theorem order_ge_of_isEdgeConnected_of_ne_top {lam : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.IsEdgeConnected lam) (hne : G ≠ ⊤) :
    lam + 2 ≤ Fintype.card V := by
  classical
  obtain ⟨u, v, huv, hnadj⟩ := exists_ne_not_adj_of_ne_top hne
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hlam_deg : lam ≤ G.degree u := Nat.cast_le.mp (hconn.le_degree (u := u))
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := fun w hw ↦ by
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    exact Finset.mem_erase.mpr ⟨fun hwv ↦ hnadj (hwv ▸ hadj),
      Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ w⟩⟩
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hdeg_le : G.degree u ≤ ((Finset.univ.erase u).erase v).card :=
    (G.card_neighborFinset_eq_degree u) ▸ Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ] at hdeg_le
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  omega

/-- Any non-complete finite simple graph has at most `(Fintype.card V).choose 2 - 1` edges. -/
theorem card_edgeFinset_le_choose_two_sub_one_of_ne_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊤) :
    G.edgeFinset.card ≤ (Fintype.card V).choose 2 - 1 := by
  rw [card_edgeFinset_eq_natCard G]
  classical
  obtain ⟨u, v, huv, hnadj⟩ := exists_ne_not_adj_of_ne_top hne
  have hssub : G.edgeFinset ⊂ (⊤ : SimpleGraph V).edgeFinset := by
    rw [Finset.ssubset_iff_of_subset (fun e he ↦ by
      simp only [mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono le_top he)]
    exact ⟨s(u, v), by simp [huv], by simp [hnadj]⟩
  have hlt : G.edgeFinset.card < (Fintype.card V).choose 2 :=
    (Finset.card_lt_card hssub).trans_eq card_edgeFinset_top_eq_card_choose_two
  rw [card_edgeFinset_eq_natCard G] at hlt
  omega

/-- Any connected non-complete finite simple graph has maximum transmission at least its order. -/
theorem card_le_maxTransmission_of_connected_of_ne_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : G ≠ ⊤) :
    Fintype.card V ≤ G.maxTransmission := by
  classical
  obtain ⟨u, v, huv, hnadj⟩ := exists_ne_not_adj_of_ne_top hne
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have htr_u : G.transmission u = G.dist u v +
      ∑ x ∈ (Finset.univ.erase u).erase v, G.dist u x := by
    rw [transmission_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      dist_self, zero_add, ← Finset.add_sum_erase _ _ hv_mem]
  have hdv : 2 ≤ G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
  have hrest : ((Finset.univ.erase u).erase v).card ≤
      ∑ x ∈ (Finset.univ.erase u).erase v, G.dist u x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx ↦
      hconn.pos_dist_of_ne (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1)
  rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ] at hrest
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hle := G.transmission_le_maxTransmission u
  omega

/-! ### 2. Block-List Invariants and Local Surgery Identities -/

private lemma exists_argmax_bdd {α : Type*} {P : α → Prop} (f : α → ℕ) :
    ∀ B, (∃ x, P x) → (∀ x, P x → f x ≤ B) → ∃ x, P x ∧ ∀ y, P y → f y ≤ f x
  | 0, ⟨x, hx⟩, hB => ⟨x, hx, fun y hy ↦ by have := hB y hy; omega⟩
  | B + 1, hex, hB => by
    by_cases htop : ∃ x, P x ∧ f x = B + 1
    · obtain ⟨x, hx, _⟩ := htop; exact ⟨x, hx, fun y hy ↦ by have := hB y hy; omega⟩
    · exact exists_argmax_bdd f B hex fun x hx ↦ by
        have := hB x hx; have : f x ≠ B + 1 := fun h ↦ htop ⟨x, hx, h⟩; omega

private def listEdges : List ℕ → ℕ
  | [] => 0
  | [a] => a.choose 2
  | a :: b :: rest => a.choose 2 + a * b + listEdges (b :: rest)

private def listTr0 : List ℕ → ℕ
  | [] => 0
  | _ :: rest => rest.sum + listTr0 rest

private def adjGe (lam : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => lam ≤ a * b ∧ adjGe lam (b :: rest)

private def altLen (lam : ℕ) : List ℕ → ℕ
  | [] => 0
  | [x] => if x = 1 then 1 else 0
  | x :: y :: rest => if x = 1 then (if y = lam then 2 + altLen lam rest else 1) else 0

private def nextBlock (lam : ℕ) (L : List ℕ) : ℕ := L.getD (altLen lam L) 0

private lemma listEdges_append_cons :
    ∀ (A : List ℕ) (s : ℕ) (B : List ℕ),
      listEdges (A ++ (s :: B)) + s.choose 2 = listEdges (A ++ [s]) + listEdges (s :: B)
  | [], _, _ => by simp [listEdges]; omega
  | [_], _, _ => by simp [listEdges]; omega
  | _ :: y :: A, s, B => by
    have ih := listEdges_append_cons (y :: A) s B
    simp only [List.cons_append, listEdges] at ih ⊢; omega

private lemma listEdges_le_sum_choose_two : ∀ L : List ℕ, listEdges L ≤ L.sum.choose 2
  | [] => by simp [listEdges]
  | [_] => by simp [listEdges]
  | a :: b :: rest => by
    have ih := listEdges_le_sum_choose_two (b :: rest)
    have hmul : a * b ≤ a * (b :: rest).sum := Nat.mul_le_mul_left a (by simp)
    have hch := choose_two_add a (b :: rest).sum
    simp only [listEdges, List.sum_cons] at ih hmul hch ⊢; omega

private lemma card_edgeFinset_cliqueListSeqSum_eq_listEdges :
    ∀ (L : List ℕ) [DecidableRel (cliqueListSeqSum L).Adj],
      (cliqueListSeqSum L).edgeFinset.card = listEdges L
  | [], _ => by rw [card_edgeFinset_cliqueListSeqSum]; simp [listEdges]
  | [_], _ => by rw [card_edgeFinset_cliqueListSeqSum]; simp [listEdges]
  | a :: b :: rest, _ => by
    classical
    rw [card_edgeFinset_eq_natCard,
      ← card_edgeFinset_eq_natCard (cliqueListSeqSum (a :: b :: rest)),
      card_edgeFinset_cliqueListSeqSum]
    have h1 : ∑ i : Fin (a :: b :: rest).length, (a :: b :: rest)[i].choose 2 =
        a.choose 2 + ∑ i : Fin (b :: rest).length, (b :: rest)[i].choose 2 := by
      simpa using Fin.sum_univ_succ
        (fun i : Fin (rest.length + 2) ↦ (a :: b :: rest)[i].choose 2)
    have h2 : ∑ i : Fin ((a :: b :: rest).length - 1),
        (a :: b :: rest)[i.val] * (a :: b :: rest)[i.val + 1] =
        a * b +
          ∑ i : Fin ((b :: rest).length - 1), (b :: rest)[i.val] * (b :: rest)[i.val + 1] := by
      simpa using Fin.sum_univ_succ (fun i : Fin (rest.length + 1) ↦
        (a :: b :: rest)[i.val]'(by simp) * (a :: b :: rest)[i.val + 1]'(by simp; omega))
    have ih := card_edgeFinset_cliqueListSeqSum_eq_listEdges (b :: rest)
    rw [card_edgeFinset_cliqueListSeqSum] at ih
    simp only [listEdges]; omega

private lemma listTr0_append :
    ∀ (A B : List ℕ), listTr0 (A ++ B) = listTr0 A + A.length * B.sum + listTr0 B
  | [], _ => by simp [listTr0]
  | _ :: A, B => by
    simp only [List.cons_append, listTr0, List.sum_append, List.length_cons,
      listTr0_append A B]
    ring

private lemma listTr0_le_length_mul_sum : ∀ L : List ℕ, listTr0 L ≤ L.length * L.sum
  | [] => by simp [listTr0]
  | _ :: rest => by
    have ih := listTr0_le_length_mul_sum rest
    simp only [listTr0, List.length_cons, List.sum_cons]; nlinarith

private lemma weighted_sum_eq_listTr0 :
    ∀ L : List ℕ, (∑ j : Fin L.length, j.val * L[j]) = listTr0 L
  | [] => by simp [listTr0]
  | x :: L => by
    have hstep : ∑ j : Fin (x :: L).length, j.val * (x :: L)[j] =
        ∑ j : Fin L.length, (j.val + 1) * L[j] := by
      simpa using Fin.sum_univ_succ (fun j : Fin (L.length + 1) ↦ j.val * (x :: L)[j])
    have hsplit : ∀ j : Fin L.length, (j.val + 1) * L[j] = L[j] + j.val * L[j] := fun _ ↦ by ring
    have hsum0 : (∑ j : Fin L.length, L[j]) = L.sum := by simp [Fin.sum_univ_getElem]
    rw [hstep]; simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsum0, weighted_sum_eq_listTr0 L, listTr0]

private lemma transmission_zero_cliqueListSeqSum {L : List ℕ} (hlen : 1 ≤ L.length)
    (hpos : ∀ x ∈ L, 0 < x) (hhead : L.head? = some 1) :
    (cliqueListSeqSum L).transmission
      ⟨⟨0, hlen⟩, ⟨0, hpos _ (List.getElem_mem _)⟩⟩ = listTr0 L := by
  have hpos' : ∀ i : Fin L.length, 0 < L[i] := fun i ↦ hpos _ (List.getElem_mem i.isLt)
  have h0 : L[(⟨0, hlen⟩ : Fin L.length)] = 1 := by
    rcases L with _ | ⟨x, _⟩; · simp at hlen
    simp at hhead; simp [hhead]
  rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos', h0, Nat.sub_self, zero_add,
    ← weighted_sum_eq_listTr0]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma adjGe_append_cons {lam : ℕ} :
    ∀ (A : List ℕ) (s : ℕ) (B : List ℕ),
      adjGe lam (A ++ (s :: B)) ↔ adjGe lam (A ++ [s]) ∧ adjGe lam (s :: B)
  | [], _, _ => by simp [adjGe]
  | [_], _, _ => by simp [adjGe]
  | _ :: y :: A, s, B => by
    have ih := adjGe_append_cons (lam := lam) (y :: A) s B
    simp only [List.cons_append, adjGe] at ih ⊢; rw [ih, and_assoc]

private lemma adjGe_iff_forall {lam : ℕ} :
    ∀ L : List ℕ, adjGe lam L ↔ ∀ i : Fin (L.length - 1), lam ≤ L[i.val] * L[i.val + 1]
  | [] => by simp [adjGe]
  | [_] => by simp [adjGe]
  | a :: b :: rest => by
    simp only [adjGe, adjGe_iff_forall (b :: rest), List.length_cons]
    refine ⟨fun ⟨h0, hs⟩ i ↦ ?_, fun h ↦ ⟨h ⟨0, by simp⟩, fun j ↦ h ⟨j.val + 1, by simp⟩⟩⟩
    rcases i with ⟨_ | m, hm⟩
    · exact h0
    · exact hs ⟨m, by simp at hm ⊢; omega⟩

private lemma length_le_sum_of_pos : ∀ {L : List ℕ}, (∀ x ∈ L, 0 < x) → L.length ≤ L.sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx : 1 ≤ x := h x List.mem_cons_self
    have hxs := length_le_sum_of_pos fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.sum_cons]; omega

private lemma mem_le_sum : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.sum
  | _ :: _, _, hy => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · omega
    · have := mem_le_sum hmem; omega

/-! ### 3. Alternating `(1, lam)`-Prefix Decomposition, Score, and Surgery Lemmas -/

private lemma repeatBlocks_pair_succ (lam k : ℕ) :
    repeatBlocks [1, lam] (k + 1) = 1 :: lam :: repeatBlocks [1, lam] k := by
  simp [repeatBlocks_def, List.replicate_succ]

private lemma repeatBlocks_pair_snoc_succ (lam : ℕ) :
    ∀ m : ℕ, repeatBlocks [1, lam] (m + 1) = repeatBlocks [1, lam] m ++ [1, lam]
  | 0 => by simp [repeatBlocks_def]
  | t + 1 =>
    calc repeatBlocks [1, lam] (t + 2)
        = 1 :: lam :: repeatBlocks [1, lam] (t + 1) := repeatBlocks_pair_succ lam (t + 1)
      _ = 1 :: lam :: (repeatBlocks [1, lam] t ++ [1, lam]) := by
          rw [repeatBlocks_pair_snoc_succ lam t]
      _ = repeatBlocks [1, lam] (t + 1) ++ [1, lam] := by simp [repeatBlocks_pair_succ]

private lemma repeatBlocks_pair_snoc (lam k : ℕ) (hk : 1 ≤ k) :
    repeatBlocks [1, lam] k = repeatBlocks [1, lam] (k - 1) ++ [1, lam] := by
  cases k with | zero => omega | succ m => exact repeatBlocks_pair_snoc_succ lam m

private lemma head?_repeatBlocks_append {lam k : ℕ} {tail : List ℕ} (hk : 1 ≤ k) :
    (repeatBlocks [1, lam] k ++ tail).head? = some 1 := by
  cases k with | zero => omega | succ _ => simp [repeatBlocks_pair_succ]

private lemma altLen_le_length (lam : ℕ) : ∀ L : List ℕ, altLen lam L ≤ L.length
  | [] => by simp [altLen]
  | [_] => by simp only [altLen, List.length_singleton]; split_ifs <;> omega
  | _ :: _ :: rest => by
    have ih := altLen_le_length lam rest
    simp only [altLen, List.length_cons]; split_ifs <;> omega

private lemma altLen_repeatBlocks_append (lam : ℕ) :
    ∀ (k : ℕ) (tail : List ℕ),
      altLen lam (repeatBlocks [1, lam] k ++ tail) = 2 * k + altLen lam tail
  | 0, tail => by simp [repeatBlocks_def]
  | k + 1, tail => by
    rw [repeatBlocks_pair_succ, List.cons_append, List.cons_append, altLen]
    simp only [↓reduceIte, altLen_repeatBlocks_append lam k tail]; omega

private lemma nextBlock_repeatBlocks_cons {lam k p : ℕ} {rest : List ℕ} (hp : p ≠ 1) :
    nextBlock lam (repeatBlocks [1, lam] k ++ (p :: rest)) = p := by
  have halt : altLen lam (p :: rest) = 0 := by cases rest <;> simp [altLen, hp]
  simp only [nextBlock, altLen_repeatBlocks_append, halt, add_zero]
  have hlen : (repeatBlocks [1, lam] k).length = 2 * k := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hlen]

private lemma eq_repeatBlocks_of_two_mul_le_altLen (lam : ℕ) :
    ∀ (k : ℕ) (L : List ℕ), 2 * k ≤ altLen lam L →
      ∃ tail, L = repeatBlocks [1, lam] k ++ tail
  | 0, L, _ => ⟨L, by simp [repeatBlocks_def]⟩
  | _ + 1, [], h => by simp [altLen] at h
  | _ + 1, [_], h => by simp only [altLen] at h; split_ifs at h <;> omega
  | k + 1, x :: y :: rest, h => by
    simp only [altLen] at h
    by_cases hx : x = 1
    · by_cases hy : y = lam
      · simp only [hx, hy, ↓reduceIte] at h
        obtain ⟨tail, rfl⟩ := eq_repeatBlocks_of_two_mul_le_altLen lam k rest (by omega)
        exact ⟨tail, by simp [hx, hy, repeatBlocks_pair_succ]⟩
      · simp only [hx, hy, ↓reduceIte] at h; omega
    · simp only [hx, ↓reduceIte] at h; omega

private lemma eq_repeatBlocks_cons_one_of_odd_le_altLen (lam : ℕ) :
    ∀ (k : ℕ) (L : List ℕ), 2 * k + 1 ≤ altLen lam L →
      ∃ tail, L = repeatBlocks [1, lam] k ++ (1 :: tail)
  | 0, [], h => by simp [altLen] at h
  | 0, [x], h => by
    simp only [altLen] at h; split_ifs at h with hx
    · exact ⟨[], by simp [hx, repeatBlocks_def]⟩
    · omega
  | 0, x :: y :: rest, h => by
    simp only [altLen] at h
    by_cases hx : x = 1
    · exact ⟨y :: rest, by simp [hx, repeatBlocks_def]⟩
    · simp only [hx, ↓reduceIte] at h; omega
  | _ + 1, [], h => by simp [altLen] at h
  | _ + 1, [_], h => by simp only [altLen] at h; split_ifs at h <;> omega
  | k + 1, x :: y :: rest, h => by
    simp only [altLen] at h
    by_cases hx : x = 1
    · by_cases hy : y = lam
      · simp only [hx, hy, ↓reduceIte] at h
        obtain ⟨tail, rfl⟩ := eq_repeatBlocks_cons_one_of_odd_le_altLen lam k rest (by omega)
        exact ⟨tail, by simp [hx, hy, repeatBlocks_pair_succ]⟩
      · simp only [hx, hy, ↓reduceIte] at h; omega
    · simp only [hx, ↓reduceIte] at h; omega

private def ValidBlocks (lam n m : ℕ) (L : List ℕ) : Prop :=
  3 ≤ L.length ∧ (∀ x ∈ L, 0 < x) ∧ L.head? = some 1 ∧
    L.sum = n ∧ adjGe lam L ∧ m ≤ listEdges L

private def scoreBase (n : ℕ) : ℕ := n * n + n + 2

private def blockScore (lam n : ℕ) (L : List ℕ) : ℕ :=
  let B := scoreBase n
  (((listTr0 L * B + listEdges L) * B + altLen lam L) * B) + (n - nextBlock lam L)

private lemma mul_add_lt_of_lt {B a₁ a₂ b₁ b₂ : ℕ} (hb : b₁ < B) (ha : a₁ < a₂) :
    a₁ * B + b₁ < a₂ * B + b₂ := by
  have h1 : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B ha
  linarith [add_mul a₁ 1 B]

private lemma coords_lt_scoreBase {lam n m : ℕ} {L : List ℕ} (hv : ValidBlocks lam n m L) :
    listTr0 L < scoreBase n ∧ listEdges L < scoreBase n ∧
      altLen lam L < scoreBase n ∧ n - nextBlock lam L < scoreBase n := by
  obtain ⟨_, hpos, _, hsum, _, _⟩ := hv
  have hlen : L.length ≤ n := hsum ▸ length_le_sum_of_pos hpos
  have htr : listTr0 L ≤ n * n :=
    (listTr0_le_length_mul_sum L).trans (hsum ▸ Nat.mul_le_mul_right n hlen)
  have hed : listEdges L ≤ n * n := by
    have hch : L.sum.choose 2 ≤ n * n := by
      rw [hsum, Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    exact (listEdges_le_sum_choose_two L).trans hch
  have halt : altLen lam L ≤ n := (altLen_le_length lam L).trans hlen
  dsimp only [scoreBase]; exact ⟨by omega, by omega, by omega, by omega⟩

private lemma blockScore_le_bound {lam n m : ℕ} {L : List ℕ} (hv : ValidBlocks lam n m L) :
    blockScore lam n L ≤ (scoreBase n) ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := coords_lt_scoreBase hv
  set B := scoreBase n
  have hs1 : listTr0 L * B + listEdges L < B ^ 2 := by
    have := Nat.mul_le_mul_right B h1; nlinarith [sq B]
  have hs2 : (listTr0 L * B + listEdges L) * B + altLen lam L < B ^ 3 := by
    have := Nat.mul_le_mul_right B hs1; nlinarith [pow_succ B 2]
  have hs3 : ((listTr0 L * B + listEdges L) * B + altLen lam L) * B + (n - nextBlock lam L) <
      B ^ 4 := by
    have := Nat.mul_le_mul_right B hs2; nlinarith [pow_succ B 3]
  exact hs3.le

private lemma blockScore_lt_of_lex {lam n m : ℕ} {L L' : List ℕ} (hv : ValidBlocks lam n m L)
    (hlex : listTr0 L < listTr0 L' ∨
      (listTr0 L = listTr0 L' ∧ listEdges L < listEdges L') ∨
      (listTr0 L = listTr0 L' ∧ listEdges L = listEdges L' ∧ altLen lam L < altLen lam L') ∨
      (listTr0 L = listTr0 L' ∧ listEdges L = listEdges L' ∧ altLen lam L = altLen lam L' ∧
        n - nextBlock lam L < n - nextBlock lam L')) :
    blockScore lam n L < blockScore lam n L' := by
  obtain ⟨_, hed, halt, hnnext⟩ := coords_lt_scoreBase hv
  dsimp only [blockScore]
  rcases hlex with htr | ⟨htr, hed'⟩ | ⟨htr, hed', halt'⟩ | ⟨htr, hed', halt', _⟩
  · exact mul_add_lt_of_lt hnnext (mul_add_lt_of_lt halt (mul_add_lt_of_lt hed htr))
  · exact mul_add_lt_of_lt hnnext (mul_add_lt_of_lt halt (by rw [htr]; omega))
  · exact mul_add_lt_of_lt hnnext (by rw [htr, hed']; omega)
  · rw [htr, hed', halt']; omega

private lemma replace_mid_spec {lam : ℕ} (pre M₁ M₂ suf : List ℕ) (r s : ℕ)
    (hsum : M₁.sum = M₂.sum) (hlen : M₁.length = M₂.length)
    (hpos : ∀ x ∈ pre ++ (r :: (M₁ ++ (s :: suf))), 0 < x) (hM₂ : ∀ x ∈ M₂, 0 < x)
    (hadj : adjGe lam (pre ++ (r :: (M₁ ++ (s :: suf)))))
    (hadj_mid : adjGe lam (r :: (M₂ ++ [s]))) :
    let L := pre ++ (r :: (M₁ ++ (s :: suf)))
    let L' := pre ++ (r :: (M₂ ++ (s :: suf)))
    L'.length = L.length ∧ (∀ x ∈ L', 0 < x) ∧ L'.sum = L.sum ∧ adjGe lam L' ∧
      listEdges L' + listEdges (r :: (M₁ ++ [s])) = listEdges L + listEdges (r :: (M₂ ++ [s])) ∧
      listTr0 L' + listTr0 M₁ = listTr0 L + listTr0 M₂ := by
  intro L L'
  have hpos' : ∀ x ∈ L', 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · exact hpos x (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h1
      · exact hpos x (List.mem_append_right _ List.mem_cons_self)
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact hM₂ x h2
        · exact hpos x
            (List.mem_append_right _ (List.mem_cons_of_mem r (List.mem_append_right _ h2)))
  have hadj1 := (adjGe_append_cons pre r (M₁ ++ (s :: suf))).mp hadj
  have hadj2 := (adjGe_append_cons (r :: M₁) s suf).mp hadj1.2
  have hadj' : adjGe lam L' := (adjGe_append_cons pre r (M₂ ++ (s :: suf))).mpr
    ⟨hadj1.1, (adjGe_append_cons (r :: M₂) s suf).mpr ⟨hadj_mid, hadj2.2⟩⟩
  have he1 := listEdges_append_cons pre r (M₁ ++ (s :: suf))
  have he2 := listEdges_append_cons (r :: M₁) s suf
  have he3 := listEdges_append_cons pre r (M₂ ++ (s :: suf))
  have he4 := listEdges_append_cons (r :: M₂) s suf
  simp only [List.cons_append] at he2 he4
  have ht1 : L = (pre ++ [r]) ++ (M₁ ++ (s :: suf)) := by simp [L]
  have ht2 : L' = (pre ++ [r]) ++ (M₂ ++ (s :: suf)) := by simp [L']
  have htr : listTr0 L' + listTr0 M₁ = listTr0 L + listTr0 M₂ := by
    rw [ht1, ht2, listTr0_append (pre ++ [r]), listTr0_append (pre ++ [r]),
      listTr0_append M₁, listTr0_append M₂, List.sum_append, List.sum_append, hsum, hlen]
    omega
  exact ⟨by simp [L, L', hlen], hpos', by simp [L, L', hsum], hadj',
    by dsimp only [L, L']; omega, htr⟩

private lemma replace_tail_spec {lam : ℕ} (pre M₁ M₂ : List ℕ) (r : ℕ)
    (hsum : M₁.sum = M₂.sum)
    (hpos : ∀ x ∈ pre ++ (r :: M₁), 0 < x) (hM₂ : ∀ x ∈ M₂, 0 < x)
    (hadj : adjGe lam (pre ++ (r :: M₁)))
    (hadj_tail : adjGe lam (r :: M₂)) :
    let L := pre ++ (r :: M₁)
    let L' := pre ++ (r :: M₂)
    (∀ x ∈ L', 0 < x) ∧ L'.sum = L.sum ∧ adjGe lam L' ∧
      listEdges L' + listEdges (r :: M₁) = listEdges L + listEdges (r :: M₂) ∧
      listTr0 L' + listTr0 M₁ = listTr0 L + listTr0 M₂ := by
  intro L L'
  have hpos' : ∀ x ∈ L', 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · exact hpos x (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h1
      · exact hpos x (List.mem_append_right _ List.mem_cons_self)
      · exact hM₂ x h1
  have hadj1 := (adjGe_append_cons pre r M₁).mp hadj
  have hadj' : adjGe lam L' := (adjGe_append_cons pre r M₂).mpr ⟨hadj1.1, hadj_tail⟩
  have he1 := listEdges_append_cons pre r M₁
  have he2 := listEdges_append_cons pre r M₂
  have ht1 : L = (pre ++ [r]) ++ M₁ := by simp [L]
  have ht2 : L' = (pre ++ [r]) ++ M₂ := by simp [L']
  have htr : listTr0 L' + listTr0 M₁ = listTr0 L + listTr0 M₂ := by
    rw [ht1, ht2, listTr0_append (pre ++ [r]) M₂, listTr0_append (pre ++ [r]) M₁, hsum]
    omega
  exact ⟨hpos', by simp [L, L', hsum], hadj', by dsimp only [L, L']; omega, htr⟩

private lemma not_valid_mid_of_max {lam n m : ℕ} {L : List ℕ}
    (hv : ValidBlocks lam n m L)
    (hmax : ∀ L', ValidBlocks lam n m L' → blockScore lam n L' ≤ blockScore lam n L)
    (pre M₁ M₂ suf : List ℕ) (r s : ℕ)
    (hL : L = pre ++ (r :: (M₁ ++ (s :: suf))))
    (hhead : (pre ++ (r :: (M₂ ++ (s :: suf)))).head? = some 1)
    (hsum : M₁.sum = M₂.sum) (hlen : M₁.length = M₂.length) (hM₂ : ∀ x ∈ M₂, 0 < x)
    (hadj_mid : adjGe lam (r :: (M₂ ++ [s])))
    (hed_le : listEdges (r :: (M₁ ++ [s])) ≤ listEdges (r :: (M₂ ++ [s])))
    (htr_lt : listTr0 M₁ < listTr0 M₂) : False := by
  have hsp := replace_mid_spec (lam := lam) pre M₁ M₂ suf r s hsum hlen
    (hL ▸ hv.2.1) hM₂ (hL ▸ hv.2.2.2.2.1) hadj_mid
  dsimp only at hsp
  have hv' : ValidBlocks lam n m (pre ++ (r :: (M₂ ++ (s :: suf)))) :=
    ⟨by rw [hsp.1, ← hL]; exact hv.1, hsp.2.1, hhead,
      hsp.2.2.1.trans (hL ▸ hv.2.2.2.1), hsp.2.2.2.1,
      (hL ▸ hv.2.2.2.2.2).trans (by omega)⟩
  have hlt := blockScore_lt_of_lex hv
    (Or.inl (show listTr0 L < listTr0 (pre ++ (r :: (M₂ ++ (s :: suf)))) by rw [hL]; omega))
  have hsc := hmax _ hv'
  omega

/-! ### 4. Proof of Theorem 4.3 via Claims 1–3 -/

private lemma mul_succ_ge_of_le_three {lam p' q : ℕ} (hlam : lam ≤ 3)
    (hq : 1 ≤ q) (hpq : lam ≤ (p' + 2) * q) : lam ≤ (p' + 1) * (q + 1) := by
  rcases p' with _ | p''
  · omega
  · have : 2 * 2 ≤ (p'' + 1 + 1) * (q + 1) := Nat.mul_le_mul (by omega) (by omega); omega

private lemma listEdges_shift_four (r p' q s : ℕ) :
    listEdges [r, p' + 2, q, s] + s = listEdges [r, p' + 1, q + 1, s] + r := by
  have hc1 := choose_two_add (p' + 2) q
  have hc2 := choose_two_add (p' + 1) (q + 1)
  rw [show p' + 1 + (q + 1) = p' + 2 + q by omega] at hc2
  simp only [listEdges]; linarith

private lemma short_suffix_pathComplete {lam : ℕ} {L : List ℕ}
    (hlen3 : 3 ≤ L.length) (hpos : ∀ x ∈ L, 0 < x) (hadj : adjGe lam L)
    (hshort : L.length ≤ altLen lam L + 2) :
    IsLambdaPathComplete lam (cliqueListSeqSum L) := by
  rcases Nat.even_or_odd L.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · let k := m - 1
    have hk1 : 1 ≤ k := by omega
    have hlen_eq : L.length = 2 * k + 2 := by omega
    obtain ⟨tail, hL⟩ := eq_repeatBlocks_of_two_mul_le_altLen lam k L (by omega)
    have htail_len : tail.length = 2 := by
      have h := congrArg List.length hL; rw [hlen_eq] at h; simp at h; omega
    obtain ⟨a, b, rfl⟩ : ∃ a b, tail = [a, b] := by
      rcases tail with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
    have ha : 1 ≤ a := hpos a (by rw [hL]; simp)
    have hb : 1 ≤ b := hpos b (by rw [hL]; simp)
    have hab : lam ≤ a * b := by
      rw [hL] at hadj
      simpa [adjGe] using ((adjGe_append_cons (repeatBlocks [1, lam] k) a [b]).mp hadj).2
    rw [hL, ← g1Blocks_def, isLambdaPathComplete_def]
    exact Or.inl ⟨k, a, b, hk1, ha, hb, hab, ⟨Iso.refl⟩⟩
  · let k := m - 1
    have hlen_eq : L.length = 2 * k + 3 := by omega
    obtain ⟨tail, hL⟩ := eq_repeatBlocks_cons_one_of_odd_le_altLen lam k L (by omega)
    have htail_len : tail.length = 2 := by
      have h := congrArg List.length hL; rw [hlen_eq] at h; simp at h; omega
    obtain ⟨a, b, rfl⟩ : ∃ a b, tail = [a, b] := by
      rcases tail with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
    have hb : 1 ≤ b := hpos b (by rw [hL]; simp)
    have ha : lam ≤ a := by
      rw [hL] at hadj
      have h1 := ((adjGe_append_cons (repeatBlocks [1, lam] k) 1 [a, b]).mp hadj).2
      exact (by simpa [adjGe] using h1 : lam ≤ a ∧ lam ≤ a * b).1
    rw [hL, ← g2Blocks_def, isLambdaPathComplete_def]
    exact Or.inr (Or.inl ⟨k, a, b, ha, hb, ⟨Iso.refl⟩⟩)

private lemma claim1_even_altLen {lam n m : ℕ} {L : List ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hv : ValidBlocks lam n m L)
    (hmax : ∀ L', ValidBlocks lam n m L' → blockScore lam n L' ≤ blockScore lam n L)
    (hlong : altLen lam L + 3 ≤ L.length) :
    Even (altLen lam L) := by
  have hlam2 : 2 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  rcases Nat.even_or_odd (altLen lam L) with heven | ⟨k, hk⟩
  · exact heven
  · exfalso
    obtain ⟨tail, hL⟩ := eq_repeatBlocks_cons_one_of_odd_le_altLen lam k L (by omega)
    have htail_len : 3 ≤ tail.length := by
      have h := congrArg List.length hL; simp at h; omega
    obtain ⟨p, q, s, rest, rfl⟩ : ∃ p q s rest, tail = p :: q :: s :: rest := by
      rcases tail with _ | ⟨p, _ | ⟨q, _ | ⟨s, rest⟩⟩⟩ <;> simp_all
    have hp_ne_lam : p ≠ lam := fun hp_eq ↦ by
      have halt := altLen_repeatBlocks_append lam k (1 :: p :: q :: s :: rest)
      rw [← hL] at halt; simp only [altLen, hp_eq, ↓reduceIte] at halt; omega
    have hadj1 : adjGe lam (1 :: p :: q :: s :: rest) :=
      ((adjGe_append_cons (repeatBlocks [1, lam] k) 1 (p :: q :: s :: rest)).mp
        (hL ▸ hv.2.2.2.2.1)).2
    have hp_ge : lam ≤ p := by simp only [adjGe, one_mul] at hadj1; exact hadj1.1
    have hqs : lam ≤ q * s := by simp only [adjGe] at hadj1; exact hadj1.2.2.1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
    have hq1 : 1 ≤ q := hv.2.1 q (by rw [hL]; simp)
    have hs1 : 1 ≤ s := hv.2.1 s (by rw [hL]; simp)
    have hed_sh := listEdges_shift_four 1 p' q s
    exact not_valid_mid_of_max hv hmax (repeatBlocks [1, lam] k) [p' + 2, q] [p' + 1, q + 1]
      rest 1 s hL
      (by cases k with
          | zero => simp [repeatBlocks_def]
          | succ _ => simp [repeatBlocks_pair_succ])
      (by simp; omega) rfl
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega)
      (by simp only [List.cons_append, List.nil_append, adjGe, and_true]
          exact ⟨by omega, by nlinarith, hqs.trans (Nat.mul_le_mul_right s (by omega))⟩)
      (by simp only [List.cons_append, List.nil_append]; omega)
      (by simp [listTr0])

private lemma exists_snoc_one : ∀ {T : List ℕ}, T ≠ [] → ∃ init u, T = init ++ [u]
  | [], h => absurd rfl h
  | [u], _ => ⟨[], u, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init, u, heq⟩ := exists_snoc_one (List.cons_ne_nil y rest)
    exact ⟨x :: init, u, by simp [heq]⟩

private lemma exists_snoc_two : ∀ {T : List ℕ}, 2 ≤ T.length → ∃ init v w, T = init ++ [v, w]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [v, w], _ => ⟨[], v, w, rfl⟩
  | x :: y :: z :: rest, _ => by
    obtain ⟨init, v, w, heq⟩ := exists_snoc_two (T := y :: z :: rest) (by simp)
    exact ⟨x :: init, v, w, by simp [heq]⟩

private lemma claim2_third_eq_one {lam n m k p' q s : ℕ} {rest : List ℕ}
    (hlam : lam ∈ ({2, 3} : Set ℕ)) (hk1 : 1 ≤ k)
    (hv : ValidBlocks lam n m (repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: s :: rest)))
    (hmax : ∀ L', ValidBlocks lam n m L' →
      blockScore lam n L' ≤
        blockScore lam n (repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: s :: rest))) :
    s = 1 := by
  set L := repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: s :: rest)
  have hlam3 : lam ≤ 3 := by rcases hlam with rfl | rfl <;> omega
  have hq1 : 1 ≤ q := hv.2.1 q (by simp [L])
  have hs1 : 1 ≤ s := hv.2.1 s (by simp [L])
  let pre := repeatBlocks [1, lam] (k - 1) ++ [1]
  have hL_sp : L = pre ++ (lam :: (p' + 2) :: q :: s :: rest) := by
    dsimp only [L, pre]; rw [repeatBlocks_pair_snoc lam k hk1]; simp [List.append_assoc]
  have hpre_hd : ∀ tail, (pre ++ (lam :: tail)).head? = some 1 := fun tail ↦ by
    have : pre ++ (lam :: tail) = repeatBlocks [1, lam] k ++ tail := by
      dsimp only [pre]; rw [repeatBlocks_pair_snoc lam k hk1]; simp [List.append_assoc]
    rw [this]; exact head?_repeatBlocks_append hk1
  have hadj_tail : adjGe lam (lam :: (p' + 2) :: q :: s :: rest) :=
    ((adjGe_append_cons pre lam ((p' + 2) :: q :: s :: rest)).mp (hL_sp ▸ hv.2.2.2.2.1)).2
  have hpq : lam ≤ (p' + 2) * q := by simp only [adjGe] at hadj_tail; exact hadj_tail.2.1
  have hqs : lam ≤ q * s := by simp only [adjGe] at hadj_tail; exact hadj_tail.2.2.1
  have hs_lt_lam : s < lam := by
    by_contra! hge
    have hed_sh := listEdges_shift_four lam p' q s
    exact not_valid_mid_of_max hv hmax pre [p' + 2, q] [p' + 1, q + 1] rest lam s hL_sp
      (hpre_hd _) (by simp; omega) rfl
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega)
      (by simp only [List.cons_append, List.nil_append, adjGe, and_true]
          exact ⟨Nat.le_mul_of_pos_right lam (by omega),
            mul_succ_ge_of_le_three hlam3 hq1 hpq,
            hqs.trans (Nat.mul_le_mul_right s (by omega))⟩)
      (by simp only [List.cons_append, List.nil_append]; omega)
      (by simp [listTr0])
  rcases hlam with rfl | rfl
  · omega
  · by_contra hs_ne1
    obtain rfl : s = 2 := by omega
    have hq2 : 2 ≤ q := by omega
    have halt_L : altLen 3 L = 2 * k := by
      dsimp only [L]; rw [altLen_repeatBlocks_append]; simp [altLen]
    rcases rest with _ | ⟨t, rest1⟩
    · -- Subcase 2b-i: `rest = []`
      have hsp := replace_tail_spec (lam := 3) pre [p' + 2, q, 2] [p' + 1, q + 2, 1] 3
        (by simp; omega) (hL_sp ▸ hv.2.1)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro x (rfl | rfl | rfl) <;> omega)
        (hL_sp ▸ hv.2.2.2.2.1)
        (by simp only [adjGe, and_true]; exact ⟨by omega, by nlinarith, by omega⟩)
      dsimp only at hsp
      have hed_mid : listEdges [3, p' + 1, q + 2, 1] = listEdges [3, p' + 2, q, 2] + p' := by
        have hc1 := choose_two_add (p' + 2) q
        have hc2 := choose_two_add (p' + 1) (q + 2)
        have hc3 := choose_two_add (p' + 2 + q) 1
        rw [show p' + 1 + (q + 2) = p' + 2 + q + 1 by omega] at hc2
        simp only [listEdges, show (2 : ℕ).choose 2 = 1 by decide,
          show (1 : ℕ).choose 2 = 0 by decide] at hc3 ⊢
        linarith
      simp only [listTr0, List.sum_cons, List.sum_nil] at hsp
      let L' := pre ++ [3, p' + 1, q + 2, 1]
      have hL'_rep : L' = repeatBlocks [1, 3] k ++ [p' + 1, q + 2, 1] := by
        dsimp only [L', pre]; rw [repeatBlocks_pair_snoc 3 k hk1]
        simp [List.append_assoc]
      have hed_eq : listEdges L' = listEdges L + p' := by dsimp only [L']; rw [hL_sp]; omega
      have htr_eq : listTr0 L = listTr0 L' := by dsimp only [L']; rw [hL_sp]; omega
      have hv' : ValidBlocks 3 n m L' :=
        ⟨by rw [hL'_rep]; simp, hsp.1, hpre_hd _,
          hsp.2.1.trans (hL_sp ▸ hv.2.2.2.1), hsp.2.2.1,
          hv.2.2.2.2.2.trans (by omega)⟩
      have hsc := hmax L' hv'
      rcases p' with _ | p''
      · have halt' : altLen 3 L < altLen 3 L' := by
          rw [halt_L, hL'_rep, altLen_repeatBlocks_append]
          simp only [zero_add, altLen, ↓reduceIte]; split_ifs <;> omega
        have hlt := blockScore_lt_of_lex hv (Or.inr (Or.inr (Or.inl
          ⟨htr_eq, by omega, halt'⟩)))
        omega
      · have hlt := blockScore_lt_of_lex hv (Or.inr (Or.inl ⟨htr_eq, by omega⟩))
        omega
    · rcases rest1 with _ | ⟨b, rest2⟩
      · -- Subcase 2b-ii: `rest = [t]`
        have h2t : 3 ≤ 2 * t := by simp only [adjGe, and_true] at hadj_tail; exact hadj_tail.2.2.2
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
        have hsp := replace_tail_spec (lam := 3) pre [p' + 2, q, 2, t' + 2]
          [p' + 1, q + 1, 3, t' + 1] 3 (by simp; omega) (hL_sp ▸ hv.2.1)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl | rfl | rfl) <;> omega)
          (hL_sp ▸ hv.2.2.2.2.1) (by
            simp only [adjGe, and_true]
            exact ⟨by omega, mul_succ_ge_of_le_three (by omega) hq1 hpq, by omega, by omega⟩)
        dsimp only at hsp
        have hed_mid : listEdges [3, p' + 1, q + 1, 3, t' + 1] =
            listEdges [3, p' + 2, q, 2, t' + 2] + q := by
          have hc1 := choose_two_add (p' + 2) q
          have hc2 := choose_two_add (p' + 1) (q + 1)
          rw [show p' + 1 + (q + 1) = p' + 2 + q by omega] at hc2
          have hc3 := choose_two_add 2 (t' + 2)
          have hc4 := choose_two_add 3 (t' + 1)
          rw [show 3 + (t' + 1) = 2 + (t' + 2) by omega] at hc4
          simp only [listEdges, show (2 : ℕ).choose 2 = 1 by decide,
            show (3 : ℕ).choose 2 = 3 by decide] at hc3 hc4 ⊢
          linarith
        simp only [listTr0, List.sum_cons, List.sum_nil] at hsp
        let L' := pre ++ [3, p' + 1, q + 1, 3, t' + 1]
        have hed_eq : listEdges L' = listEdges L + q := by dsimp only [L']; rw [hL_sp]; omega
        have htr_eq : listTr0 L = listTr0 L' := by dsimp only [L']; rw [hL_sp]; omega
        have hv' : ValidBlocks 3 n m L' :=
          ⟨by dsimp only [L', pre]; simp, hsp.1, hpre_hd _,
            hsp.2.1.trans (hL_sp ▸ hv.2.2.2.1), hsp.2.2.1,
            hv.2.2.2.2.2.trans (by omega)⟩
        have hlt := blockScore_lt_of_lex hv (Or.inr (Or.inl ⟨htr_eq, by omega⟩))
        have hsc := hmax L' hv'
        omega
      · -- Subcase 2b-iii: `2 :: t :: b :: rest2` has length `≥ 3`
        obtain ⟨mid1, v, w, htb⟩ := exists_snoc_two (T := t :: b :: rest2) (by simp)
        obtain ⟨mid0, u, h2m⟩ := exists_snoc_one (List.cons_ne_nil 2 mid1)
        have h2tail : (2 :: t :: b :: rest2 : List ℕ) = mid0 ++ [u, v, w] := by
          rw [htb, ← List.cons_append, h2m]; simp [List.append_assoc]
        have hu1 : 1 ≤ u := hv.2.1 u (by simp [L, h2tail])
        have hv1 : 1 ≤ v := hv.2.1 v (by simp [L, h2tail])
        have hw1 : 1 ≤ w := hv.2.1 w (by simp [L, h2tail])
        have hsp1 := replace_mid_spec (lam := 3) pre [p' + 2, q] [p' + 1, q + 1]
          (t :: b :: rest2) 3 2 (by simp; omega) rfl (hL_sp ▸ hv.2.1)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl) <;> omega)
          (hL_sp ▸ hv.2.2.2.2.1) (by
            simp only [List.cons_append, List.nil_append, adjGe, and_true]
            exact ⟨by omega, mul_succ_ge_of_le_three (by omega) hq1 hpq, by omega⟩)
        dsimp only [List.cons_append, List.nil_append] at hsp1
        have hed_sh1 := listEdges_shift_four 3 p' q 2
        simp only [listTr0, List.sum_cons, List.sum_nil] at hsp1
        set L1 := pre ++ (3 :: (p' + 1) :: (q + 1) :: 2 :: t :: b :: rest2)
        let P := repeatBlocks [1, 3] k ++ ((p' + 1) :: (q + 1) :: mid0)
        have hL1_P : L1 = P ++ [u, v, w] := by
          dsimp only [L1, P, pre]
          rw [repeatBlocks_pair_snoc 3 k hk1, h2tail]; simp [List.append_assoc]
        have hadj_uvw : 3 ≤ u * v ∧ 3 ≤ v * w := by
          have h := hsp1.2.2.2.1; rw [hL1_P] at h
          simpa [adjGe] using ((adjGe_append_cons P u [v, w]).mp h).2
        let endBlocks : List ℕ := if 2 ≤ w then [v + 1, w - 1] else [v + 1]
        have hsum_end : endBlocks.sum = v + w := by
          dsimp only [endBlocks]; split_ifs <;> simp <;> omega
        have hpos_end : ∀ x ∈ endBlocks, 0 < x := by
          dsimp only [endBlocks]; split_ifs with hw2 <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega)
        have hadj_end : adjGe 3 (u :: endBlocks) := by
          dsimp only [endBlocks]; split_ifs with hw2
          · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
            rw [show w' + 2 - 1 = w' + 1 by omega]
            simp only [adjGe, and_true]
            refine ⟨hadj_uvw.1.trans (Nat.mul_le_mul_left u (by omega)), ?_⟩
            have hvw := mul_succ_ge_of_le_three (lam := 3) (p' := w') (q := v) (by omega) hv1
              (by rw [mul_comm]; exact hadj_uvw.2)
            rwa [mul_comm] at hvw
          · simp only [adjGe, and_true]
            exact hadj_uvw.1.trans (Nat.mul_le_mul_left u (by omega))
        have hed_end : listEdges (u :: endBlocks) = listEdges [u, v, w] + u := by
          dsimp only [endBlocks]; split_ifs with hw2
          · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
            rw [show w' + 2 - 1 = w' + 1 by omega]
            have hc1 := choose_two_add v (w' + 2)
            have hc2 := choose_two_add (v + 1) (w' + 1)
            rw [show v + 1 + (w' + 1) = v + (w' + 2) by omega] at hc2
            simp only [listEdges]; linarith
          · obtain rfl : w = 1 := by omega
            have hc1 := choose_two_add v 1
            simp only [listEdges, show (1 : ℕ).choose 2 = 0 by decide] at hc1 ⊢; linarith
        have htr_end : listTr0 endBlocks + 1 = listTr0 [v, w] := by
          dsimp only [endBlocks]; split_ifs <;> simp [listTr0] <;> omega
        have hsp2 := replace_tail_spec (lam := 3) P [v, w] endBlocks u hsum_end.symm
          (hL1_P ▸ hsp1.2.1) hpos_end (hL1_P ▸ hsp1.2.2.2.1) hadj_end
        dsimp only at hsp2
        set L' := P ++ (u :: endBlocks)
        have hL'_form : L' = repeatBlocks [1, 3] k ++
            ((p' + 1) :: ((q + 1) :: (mid0 ++ (u :: endBlocks)))) := by
          dsimp only [L', P]; simp [List.append_assoc]
        have hed_tot : listEdges L' = listEdges L + u - 1 := by
          have h1 := hsp1.2.2.2.2.1; have h2 := hsp2.2.2.2.1
          rw [← hL_sp] at h1; rw [← hL1_P] at h2; omega
        have htr_tot : listTr0 L' = listTr0 L := by
          have h1 := hsp1.2.2.2.2.2; have h2 := hsp2.2.2.2.2
          rw [← hL_sp] at h1; rw [← hL1_P] at h2; omega
        have hsum_L1 : L1.sum = n := hsp1.2.2.1.trans (hL_sp ▸ hv.2.2.2.1)
        have hv' : ValidBlocks 3 n m L' :=
          ⟨by rw [hL'_form]; simp; omega, hsp2.1,
            by rw [hL'_form]; exact head?_repeatBlocks_append hk1,
            hsp2.2.1.trans (hL1_P ▸ hsum_L1),
            hsp2.2.2.1, hv.2.2.2.2.2.trans (by omega)⟩
        have hsc := hmax L' hv'
        rcases eq_or_lt_of_le hu1 with rfl | hu2
        · have hed_eq : listEdges L' = listEdges L := by omega
          rcases p' with _ | p''
          · have halt' : altLen 3 L < altLen 3 L' := by
              rw [halt_L, hL'_form, altLen_repeatBlocks_append]
              simp only [zero_add, altLen, ↓reduceIte]; split_ifs <;> omega
            have hlt := blockScore_lt_of_lex hv (Or.inr (Or.inr (Or.inl
              ⟨htr_tot.symm, hed_eq.symm, halt'⟩)))
            omega
          · have halt_eq : altLen 3 L' = altLen 3 L := by
              rw [halt_L, hL'_form, altLen_repeatBlocks_append]; simp [altLen]
            have hnb_L : nextBlock 3 L = p'' + 3 := nextBlock_repeatBlocks_cons (by omega)
            have hnb_L' : nextBlock 3 L' = p'' + 2 := by
              rw [hL'_form]; exact nextBlock_repeatBlocks_cons (by omega)
            have hp_le_n : p'' + 3 ≤ n := hv.2.2.2.1 ▸ mem_le_sum (by simp [L])
            have hlt := blockScore_lt_of_lex hv (Or.inr (Or.inr (Or.inr
              ⟨htr_tot.symm, hed_eq.symm, halt_eq.symm, by rw [hnb_L, hnb_L']; omega⟩)))
            omega
        · have hlt := blockScore_lt_of_lex hv (Or.inr (Or.inl ⟨htr_tot.symm, by omega⟩))
          omega

private lemma claim3_rest_nil {lam n m k p' q : ℕ} {rest : List ℕ}
    (hlam : lam ∈ ({2, 3} : Set ℕ)) (hk1 : 1 ≤ k)
    (hv : ValidBlocks lam n m (repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: 1 :: rest)))
    (hmax : ∀ L', ValidBlocks lam n m L' →
      blockScore lam n L' ≤
        blockScore lam n (repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: 1 :: rest))) :
    rest = [] := by
  rcases rest with _ | ⟨t, rest'⟩
  · rfl
  · exfalso
    set L := repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: 1 :: t :: rest')
    have hlam1 : 1 ≤ lam := by rcases hlam with rfl | rfl <;> omega
    let pre := repeatBlocks [1, lam] (k - 1) ++ [1]
    have hL_sp : L = pre ++ (lam :: (p' + 2) :: q :: 1 :: t :: rest') := by
      dsimp only [L, pre]; rw [repeatBlocks_pair_snoc lam k hk1]; simp [List.append_assoc]
    have hhd : (pre ++ (lam :: ([1, q, p' + 2] ++ (t :: rest')))).head? = some 1 := by
      have : pre ++ (lam :: ([1, q, p' + 2] ++ (t :: rest'))) =
          repeatBlocks [1, lam] k ++ (1 :: q :: (p' + 2) :: t :: rest') := by
        dsimp only [pre]; rw [repeatBlocks_pair_snoc lam k hk1]; simp [List.append_assoc]
      rw [this]; exact head?_repeatBlocks_append hk1
    have hadj_tail :=
      ((adjGe_append_cons pre lam ((p' + 2) :: q :: 1 :: t :: rest')).mp (hL_sp ▸ hv.2.2.2.2.1)).2
    have hq_ge : lam ≤ q := by simp only [adjGe, mul_one] at hadj_tail; exact hadj_tail.2.2.1
    have ht_ge : lam ≤ t := by simp only [adjGe, one_mul] at hadj_tail; exact hadj_tail.2.2.2.1
    exact not_valid_mid_of_max hv hmax pre [p' + 2, q, 1] [1, q, p' + 2] rest' lam t hL_sp
      hhd (by simp; omega) rfl
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl | rfl) <;> omega)
      (by simp only [List.cons_append, List.nil_append, adjGe, and_true]
          exact ⟨by omega, by omega, by nlinarith, by nlinarith⟩)
      (by obtain ⟨d, rfl⟩ : ∃ d, t = lam + d := ⟨t - lam, by omega⟩
          simp only [List.cons_append, List.nil_append, listEdges]; nlinarith)
      (by simp [listTr0]; omega)

private lemma exists_pathComplete_list_of_validBlocks {lam n m : ℕ}
    (hlam : lam ∈ ({2, 3} : Set ℕ)) {L₀ : List ℕ} (hv₀ : ValidBlocks lam n m L₀) :
    ∃ L' : List ℕ, 1 ≤ L'.length ∧ (∀ x ∈ L', 0 < x) ∧ L'.head? = some 1 ∧
      L'.sum = n ∧ m ≤ listEdges L' ∧ listTr0 L₀ ≤ listTr0 L' ∧
      IsLambdaPathComplete lam (cliqueListSeqSum L') := by
  obtain ⟨L, hv, hmax⟩ := exists_argmax_bdd (blockScore lam n) ((scoreBase n) ^ 4) ⟨L₀, hv₀⟩
    fun L₁ h₁ ↦ blockScore_le_bound h₁
  have htr_ge : listTr0 L₀ ≤ listTr0 L := by
    by_contra! hgt
    have := blockScore_lt_of_lex hv (Or.inl hgt); have := hmax L₀ hv₀; omega
  by_cases hshort : L.length ≤ altLen lam L + 2
  · exact ⟨L, by have := hv.1; omega, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, htr_ge,
      short_suffix_pathComplete hv.1 hv.2.1 hv.2.2.2.2.1 hshort⟩
  · obtain ⟨k, hk_eq⟩ := claim1_even_altLen hlam hv hmax (by omega)
    have hk_eq' : altLen lam L = 2 * k := by omega
    have halt_pos : 1 ≤ altLen lam L := by
      obtain ⟨x, y, rest0, rfl⟩ : ∃ x y rest0, L = x :: y :: rest0 := by
        rcases L with _ | ⟨x, _ | ⟨y, rest0⟩⟩
        · have h := hv.1; simp at h
        · have h := hv.1; simp at h
        · exact ⟨x, y, rest0, rfl⟩
      have hx1 : x = 1 := by simpa using hv.2.2.1
      subst hx1; simp only [altLen, ↓reduceIte]; split_ifs <;> omega
    have hk1 : 1 ≤ k := by omega
    obtain ⟨tail, hL_rep⟩ := eq_repeatBlocks_of_two_mul_le_altLen lam k L hk_eq'.symm.le
    have htail_len : 3 ≤ tail.length := by
      have h := congrArg List.length hL_rep; simp at h; omega
    obtain ⟨p, q, s, rest, rfl⟩ : ∃ p q s rest, tail = p :: q :: s :: rest := by
      rcases tail with _ | ⟨p, _ | ⟨q, _ | ⟨s, rest⟩⟩⟩ <;> simp_all
    have hp_ne1 : p ≠ 1 := fun hp1 ↦ by
      subst hp1
      have halt := altLen_repeatBlocks_append lam k (1 :: q :: s :: rest)
      rw [← hL_rep, hk_eq'] at halt; simp only [altLen, ↓reduceIte] at halt
      split_ifs at halt <;> omega
    have hp1_pos : 1 ≤ p := hv.2.1 p (by rw [hL_rep]; simp)
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
    have hv_rep : ValidBlocks lam n m
        (repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: s :: rest)) := hL_rep ▸ hv
    have hmax_rep : ∀ L', ValidBlocks lam n m L' → blockScore lam n L' ≤
        blockScore lam n (repeatBlocks [1, lam] k ++ ((p' + 2) :: q :: s :: rest)) :=
      fun L' hL' ↦ hL_rep ▸ hmax L' hL'
    obtain rfl : s = 1 := claim2_third_eq_one hlam hk1 hv_rep hmax_rep
    obtain rfl : rest = [] := claim3_rest_nil hlam hk1 hv_rep hmax_rep
    let pre := repeatBlocks [1, lam] (k - 1) ++ [1]
    have hrep_sp : repeatBlocks [1, lam] k ++ [p' + 2, q, 1] = pre ++ [lam, p' + 2, q, 1] := by
      dsimp only [pre]; rw [repeatBlocks_pair_snoc lam k hk1]; simp [List.append_assoc]
    have hq_ge : lam ≤ q := by
      have h := ((adjGe_append_cons pre lam [p' + 2, q, 1]).mp (hrep_sp ▸ hv_rep.2.2.2.2.1)).2
      simp only [adjGe, mul_one, and_true] at h; exact h.2.2
    by_cases hp_ge : lam ≤ p' + 2
    · have hmul : lam ≤ (p' + 1) * (q + 2) :=
        (by omega : lam ≤ 1 * (lam + 2)).trans (Nat.mul_le_mul (by omega) (by omega))
      have hsp := replace_tail_spec (lam := lam) pre [p' + 2, q, 1] [p' + 1, q + 2] lam
        (by simp; omega) (hrep_sp ▸ hv_rep.2.1)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro x (rfl | rfl) <;> omega)
        (hrep_sp ▸ hv_rep.2.2.2.2.1)
        (by simp only [adjGe, and_true]; exact ⟨Nat.le_mul_of_pos_right lam (by omega), hmul⟩)
      dsimp only at hsp
      have hed_mid : listEdges [lam, p' + 2, q, 1] ≤ listEdges [lam, p' + 1, q + 2] := by
        have hc1 := choose_two_add (p' + 2) q
        have hc2 := choose_two_add (p' + 1) (q + 2)
        have hc3 := choose_two_add (p' + 2 + q) 1
        rw [show p' + 1 + (q + 2) = p' + 2 + q + 1 by omega] at hc2
        simp only [listEdges, show (1 : ℕ).choose 2 = 0 by decide] at hc3 ⊢; linarith
      simp only [listTr0, List.sum_cons, List.sum_nil] at hsp
      let L' := g1Blocks lam k (p' + 1) (q + 2)
      have hL'_sp : L' = pre ++ [lam, p' + 1, q + 2] := by
        dsimp only [L', pre]
        rw [g1Blocks_def, repeatBlocks_pair_snoc lam k hk1]; simp [List.append_assoc]
      have hpc : IsLambdaPathComplete lam (cliqueListSeqSum L') := by
        rw [isLambdaPathComplete_def]
        exact Or.inl ⟨k, p' + 1, q + 2, hk1, by omega, by omega, hmul, ⟨Iso.refl⟩⟩
      exact ⟨L', by simp [L', g1Blocks_def], hL'_sp ▸ hsp.1,
        by simp only [L', g1Blocks_def]; exact head?_repeatBlocks_append hk1,
        (hL'_sp ▸ hsp.2.1).trans (hrep_sp ▸ hv_rep.2.2.2.1),
        hv_rep.2.2.2.2.2.trans (by rw [hrep_sp, hL'_sp]; omega),
        htr_ge.trans_eq (by rw [hL_rep, hrep_sp, hL'_sp]; omega), hpc⟩
    · have hlam3 : lam = 3 := by rcases hlam with rfl | rfl <;> omega
      have hp0 : p' = 0 := by omega
      subst hlam3 hp0
      have hpc : IsLambdaPathComplete 3 (cliqueListSeqSum L) := by
        rw [hL_rep, show (0 + 2 : ℕ) = 2 from rfl, ← g3Blocks_def, isLambdaPathComplete_def]
        exact Or.inr (Or.inr ⟨rfl, k, q, hk1, hq_ge, ⟨Iso.refl⟩⟩)
      exact ⟨L, by have := hv.1; omega, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2, htr_ge, hpc⟩

private def isoCliqueSeqSumOfFn {k : ℕ} (bs : Fin k → ℕ) :
    cliqueSeqSum bs ≃g cliqueListSeqSum (List.ofFn bs) where
  toFun u := ⟨⟨u.1.val, by simp⟩, ⟨u.2.val, by simp⟩⟩
  invFun v := ⟨⟨v.1.val, by simpa using v.1.isLt⟩,
    ⟨v.2.val, by have := v.2.isLt; simpa using this⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
  map_rel_iff' := by
    rintro ⟨ui, ux⟩ ⟨vi, vx⟩
    rw [cliqueListSeqSum_def, cliqueSeqSum_adj_iff, cliqueSeqSum_adj_iff]
    dsimp only
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (by cases heq; rfl), ?_⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne ?_, ?_⟩⟩
    · rcases h with h | h | h
      · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · obtain rfl : ui = vi := Fin.ext (by simpa using congrArg (fun z ↦ z.1.val) heq)
      obtain rfl : ux = vx := Fin.ext (by simpa using heq)
      rfl
    · rcases h with h | h | h
      · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

private lemma isEdgeConnected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ∞} (e : G ≃g H) (hG : G.IsEdgeConnected k) : H.IsEdgeConnected k := by
  rw [isEdgeConnected_iff] at hG ⊢; intro s hs u v
  obtain ⟨p⟩ := hG ((Set.encard_image_le (Sym2.map e.symm) s).trans_lt hs) (e.symm u) (e.symm v)
  let hom : (G.deleteEdges (Sym2.map e.symm '' s)) →g (H.deleteEdges s) :=
    { toFun := e
      map_rel' := fun {x y} hxy ↦ by
        rw [deleteEdges_adj] at hxy ⊢
        exact ⟨e.map_rel_iff.mpr hxy.1, fun hm ↦ hxy.2 ⟨s(e x, e y), hm, by simp⟩⟩ }
  exact ⟨(p.map hom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

/-- Equation `(1)` (`\eqref{eq:3-edge-conn-theo-1}`) in the proof of Theorem 4.3: every
non-complete `lam`-edge-connected graph `G` (`lam ∈ {2, 3}`) of order `n` and size at least `m`
is dominated in remoteness by some `lam`-edge-connected path-complete graph `G'` on the same
vertex type `V` with size at least `m`. -/
theorem exists_isLambdaPathComplete_remoteness_ge {lam n m : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected lam)
    (hm : m ≤ G.edgeFinset.card) (hne : G ≠ ⊤) :
    ∃ (G' : SimpleGraph V) (inst : DecidableRel G'.Adj),
      IsLambdaPathComplete lam G' ∧ G'.IsEdgeConnected lam ∧
      m ≤ (@SimpleGraph.edgeFinset V G' (@SimpleGraph.fintypeEdgeSet V G' _ inst)).card ∧
      G.remoteness ≤ G'.remoteness := by
  classical
  have : Nontrivial V := nontrivial_of_ne_top hne
  have hlam2 : 2 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  have hlam_ne : (lam : ℕ∞) ≠ 0 := by rcases hlam with rfl | rfl <;> norm_num
  have hGconn : G.Connected := hconn.connected hlam_ne
  have hn_ge : lam + 2 ≤ n := hcard ▸ order_ge_of_isEdgeConnected_of_ne_top hconn hne
  have htr_ge_n : n ≤ G.maxTransmission :=
    hcard ▸ card_le_maxTransmission_of_connected_of_ne_top hGconn hne
  obtain ⟨v₀, hv₀⟩ := G.exists_transmission_eq_maxTransmission
  obtain ⟨k, bs, e, hk1, hbs, hbs0_fn, hev0, _, hle_map, htr_v0⟩ :=
    hGconn.exists_iso_le_cliqueSeqSum_of_dist v₀
  let L₀ : List ℕ := List.ofFn bs
  let H₁ : SimpleGraph V := (cliqueSeqSum bs).comap e
  let iso₁ : H₁ ≃g cliqueSeqSum bs := ⟨e, Iff.rfl⟩
  let iso₀ : H₁ ≃g cliqueListSeqSum L₀ := iso₁.trans (isoCliqueSeqSumOfFn bs)
  have hGH1 : G ≤ H₁ := fun x y hadj ↦ hle_map ⟨e.injective.ne hadj.ne, x, y, hadj, rfl, rfl⟩
  have hH1_ec : H₁.IsEdgeConnected lam :=
    isEdgeConnected_iff_le_edgeConnectivity.mpr
      ((isEdgeConnected_iff_le_edgeConnectivity.mp hconn).trans (edgeConnectivity_mono hGH1))
  have hcs_ec : (cliqueSeqSum bs).IsEdgeConnected lam := isEdgeConnected_of_iso iso₁ hH1_ec
  have hL0_pos : ∀ x ∈ L₀, 0 < x := by
    intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hbs i
  have hL0_head : L₀.head? = some 1 := by
    cases k with
    | zero => omega
    | succ k' => simp only [L₀, List.ofFn_succ, List.head?_cons, Option.some.injEq]
                 exact hbs0_fn (Nat.succ_pos k')
  have hL0_sum : L₀.sum = n := by
    rw [← card_cliqueListSeqSum_verts L₀, ← Fintype.card_congr iso₀.toEquiv, hcard]
  have hL0_adj : adjGe lam L₀ := by
    rw [adjGe_iff_forall]; intro ⟨i, hi⟩
    have hik : i + 1 < k := by simp [L₀] at hi; omega
    simpa [L₀] using cliqueSeqSum_isEdgeConnected_le hcs_ec hik (hbs _) (hbs _)
  have hL0_m : m ≤ listEdges L₀ := by
    have hsub : G.edgeFinset ⊆ H₁.edgeFinset := fun ed hed ↦ by
      simp only [mem_edgeFinset] at hed ⊢; exact SimpleGraph.edgeSet_mono hGH1 hed
    have hm1 : m ≤ H₁.edgeFinset.card := by
      have hm' : m ≤ G.edgeFinset.card := by
        simp_rw [card_edgeFinset_eq_natCard] at hm ⊢; exact hm
      exact hm'.trans (Finset.card_le_card hsub)
    rwa [iso₀.card_edgeFinset_eq, card_edgeFinset_cliqueListSeqSum_eq_listEdges] at hm1
  have hL0_tr : G.maxTransmission = listTr0 L₀ := by
    have hlen0 : 1 ≤ L₀.length := by simp [L₀, hk1]
    have hev_eq : isoCliqueSeqSumOfFn bs (e v₀) =
        ⟨⟨0, hlen0⟩, ⟨0, hL0_pos _ (List.getElem_mem _)⟩⟩ := by
      rcases hx : e v₀ with ⟨ri, rx⟩
      have hri0 : ri.val = 0 := by have := hev0; rw [hx] at this; exact this
      obtain rfl : ri = ⟨0, hk1⟩ := Fin.ext hri0
      have hsub : Subsingleton (Fin (bs ⟨0, hk1⟩)) := by rw [hbs0_fn hk1]; infer_instance
      obtain rfl : rx = ⟨0, hbs _⟩ := hsub.elim _ _; rfl
    rw [← hv₀, htr_v0, ← (isoCliqueSeqSumOfFn bs).transmission_eq (e v₀), hev_eq,
      transmission_zero_cliqueListSeqSum hlen0 hL0_pos hL0_head]
  have hL0_len3 : 3 ≤ L₀.length := by
    by_contra! hlt
    rcases hL0 : L₀ with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp only [hL0, List.length_cons, List.length_nil] at hlt
    · simp [hL0] at hL0_sum; omega
    · simp [hL0, listTr0] at hL0_tr; omega
    · have ha1 : a = 1 := by simpa [hL0] using hL0_head
      simp [hL0, ha1, listTr0] at hL0_sum hL0_tr; omega
    · omega
  obtain ⟨L', hlen', hpos', hhead', hsum', hm', htr_le, hpc⟩ :=
    exists_pathComplete_list_of_validBlocks hlam
      ⟨hL0_len3, hL0_pos, hL0_head, hL0_sum, hL0_adj, hL0_m⟩
  have hcs'_tr : G.maxTransmission ≤ (cliqueListSeqSum L').maxTransmission :=
    (hL0_tr.trans_le htr_le).trans
      ((transmission_zero_cliqueListSeqSum hlen' hpos' hhead').symm ▸
        (cliqueListSeqSum L').transmission_le_maxTransmission _)
  have e' : V ≃ Σ i : Fin L'.length, Fin L'[i] :=
    Fintype.equivOfCardEq (by rw [hcard, card_cliqueListSeqSum_verts, hsum'])
  let G' : SimpleGraph V := (cliqueListSeqSum L').comap e'
  let iso' : G' ≃g cliqueListSeqSum L' := ⟨e', Iff.rfl⟩
  have hpc' : IsLambdaPathComplete lam G' := hpc.iso iso'.symm
  have hmG' : m ≤ G'.edgeFinset.card := by
    rwa [iso'.card_edgeFinset_eq, card_edgeFinset_cliqueListSeqSum_eq_listEdges]
  have hden : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    rw [hcard]; have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  refine ⟨G', Classical.decRel G'.Adj, hpc', hpc'.isEdgeConnected hlam, hmG', ?_⟩
  rw [remoteness_def, remoteness_def, iso'.maxTransmission_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcs'_tr) hden

/-- **Theorem 4.3**: for `lam ∈ {2, 3}`, every non-complete
`lam`-edge-connected graph `G` of order `n` and size at least `m` satisfies
`G.remoteness ≤ (pkLambda lam n m).remoteness`. -/
theorem remoteness_le_pkLambda_of_isEdgeConnected {lam n m : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected lam)
    (hm : m ≤ G.edgeFinset.card) (hne : G ≠ ⊤) :
    G.remoteness ≤ (pkLambda lam n m).remoteness := by
  have hn : lam + 2 ≤ n := hcard ▸ order_ge_of_isEdgeConnected_of_ne_top hconn hne
  have hm_ub : m ≤ n.choose 2 - 1 :=
    hm.trans (hcard ▸ card_edgeFinset_le_choose_two_sub_one_of_ne_top hne)
  obtain ⟨G', inst, hpc, _, hm', hrem⟩ :=
    exists_isLambdaPathComplete_remoteness_ge hlam hcard hconn hm hne
  let _ : DecidableRel G'.Adj := inst
  exact hrem.trans ((pkLambda_spec.{_, 0} hlam hn hm_ub).2.2.2.2.1 G' hcard hpc hm').2

/-! ### 5. Corollary 4.4(a) and (b): Order-Only Edge-Connectivity Bounds and Sharpness -/

private lemma order_ge_succ_of_isEdgeConnected {lam : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.IsEdgeConnected lam) :
    lam + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have hdeg : lam ≤ G.degree u := Nat.cast_le.mp (hconn.le_degree (u := u))
  have hlt : G.degree u < Fintype.card V := G.degree_lt_card_verts u
  omega

/-- **Corollary 4.4(a)**: upper bound on the
remoteness of any `2`-edge-connected graph `G` of order `n` (`Nontrivial V`). -/
theorem remoteness_le_of_isEdgeConnected_two {n : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected 2) :
    G.remoteness ≤
      if n % 3 = 0 ∨ n % 3 = 1 then (n : ℝ) / 3
      else (n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1)) := by
  classical
  by_cases htop : G = ⊤
  · subst htop; rw [remoteness_top]
    have hn3 : 3 ≤ n := hcard ▸ order_ge_succ_of_isEdgeConnected hconn
    split_ifs with hmod
    · have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    · have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
      have hden : (0 : ℝ) < 3 * ((n : ℝ) - 1) := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden]; nlinarith
  · obtain ⟨G', _, hpc, _, _, hrem⟩ :=
      exists_isLambdaPathComplete_remoteness_ge (m := 0) (by simp) hcard hconn (Nat.zero_le _) htop
    exact hrem.trans (hpc.remoteness_le_of_two hcard)

/-- Sharpness of Corollary 4.4(a) for every `3 ≤ n`. -/
theorem exists_isEdgeConnected_two_remoteness_eq {n : ℕ} (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsEdgeConnected 2 ∧
      G.remoteness =
        if n % 3 = 0 ∨ n % 3 = 1 then (n : ℝ) / 3
        else (n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · refine ⟨⊤, inferInstance, ?_, by rw [remoteness_top]; norm_num⟩
    exact (isVertexConnected_top_iff.mpr (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num)).isEdgeConnected
  · obtain ⟨H, inst, hpc, _, hrem⟩ := exists_isLambdaPathComplete_max_remoteness_two hn4
    exact ⟨H, inst, hpc.isEdgeConnected (by simp), hrem⟩

/-- **Corollary 4.4(b)**: upper bound on the
remoteness of any `3`-edge-connected graph `G` of order `n` (`Nontrivial V`). -/
theorem remoteness_le_of_isEdgeConnected_three {n : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected 3) :
    G.remoteness ≤
      if n % 4 = 0 ∨ n % 4 = 1 then (n : ℝ) / 4
      else if n % 4 = 2 then (n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1))
      else (n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1)) := by
  classical
  by_cases htop : G = ⊤
  · subst htop; rw [remoteness_top]
    have hn4 : 4 ≤ n := hcard ▸ order_ge_succ_of_isEdgeConnected hconn
    split_ifs with hmod1 hmod2
    · have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    · have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
      have hden : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden]; nlinarith
    · have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 7 ≤ n by omega)
      have hden : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden]; nlinarith
  · obtain ⟨G', _, hpc, _, _, hrem⟩ :=
      exists_isLambdaPathComplete_remoteness_ge (m := 0) (by simp) hcard hconn (Nat.zero_le _) htop
    exact hrem.trans (hpc.remoteness_le_of_three hcard)

/-- Sharpness of Corollary 4.4(b) for every `4 ≤ n`. -/
theorem exists_isEdgeConnected_three_remoteness_eq {n : ℕ} (hn : 4 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsEdgeConnected 3 ∧
      G.remoteness =
        if n % 4 = 0 ∨ n % 4 = 1 then (n : ℝ) / 4
        else if n % 4 = 2 then (n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1))
        else (n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · refine ⟨⊤, inferInstance, ?_, by rw [remoteness_top]; norm_num⟩
    exact (isVertexConnected_top_iff.mpr (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num)).isEdgeConnected
  · obtain ⟨H, inst, hpc, _, hrem⟩ := exists_isLambdaPathComplete_max_remoteness_three hn5
    exact ⟨H, inst, hpc.isEdgeConnected (by simp), hrem⟩

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Joint non-vacuity witness on the complete multipartite graph `K_{2,2,1,1}` on `Fin 6` (obtained
by deleting two disjoint edges from `⊤`, order `6`, size `13`, `3`-edge-connected, non-complete,
and not path-complete), verifying all hypotheses and conclusions of Theorem 4.3 and
Corollary 4.4(b) simultaneously. -/
theorem thm_4_3_and_cor_4_4_fin_six_witness :
    let G : SimpleGraph (Fin 6) :=
      ((⊤ : SimpleGraph (Fin 6)).deleteEdges {s(0, 1)}).deleteEdges {s(2, 3)}
    Fintype.card (Fin 6) = 6 ∧
    G.IsEdgeConnected 3 ∧
    13 ≤ G.edgeFinset.card ∧
    G ≠ ⊤ ∧
    G.remoteness ≤ (pkLambda 3 6 13).remoteness ∧
    G.remoteness ≤ (6 : ℝ) / 4 - 1 / (2 * ((6 : ℝ) - 1)) := by
  intro G
  have h5 : (⊤ : SimpleGraph (Fin 6)).IsEdgeConnected 5 :=
    (isVertexConnected_top_iff.mpr (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num)).isEdgeConnected
  have h4 : ((⊤ : SimpleGraph (Fin 6)).deleteEdges {s(0, 1)}).IsEdgeConnected 4 :=
    (isEdgeConnected_add_one (k := 4) (by norm_num)).mp h5 s(0, 1)
  have hec : G.IsEdgeConnected 3 :=
    (isEdgeConnected_add_one (k := 3) (by norm_num)).mp h4 s(2, 3)
  have hm : 13 ≤ G.edgeFinset.card := by decide
  have hne : G ≠ ⊤ := fun htop ↦ by
    have hadj : G.Adj 0 1 := by rw [htop]; decide
    exact (by decide : ¬ G.Adj 0 1) hadj
  have hcard : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  have hcor := remoteness_le_of_isEdgeConnected_three hcard hec
  simp only [show ¬ (6 % 4 = 0 ∨ 6 % 4 = 1) by decide,
    show 6 % 4 = 2 by decide, ↓reduceIte] at hcor
  exact ⟨hcard, hec, hm, hne,
    remoteness_le_pkLambda_of_isEdgeConnected (by simp) hcard hec hm hne, hcor⟩

end Papers.arxiv_2405_15058
