module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.ConflictGraphs
import Mathlib.Tactic.Linarith

/-!
# Chrobak–Nishizeki Deterministic Batch Coloring of Weak Edges (Lemma 11)

Formalization of Lemma 11 (`lem:chrobak-nishizeki`, `main.tex:621-681`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Endpoint-conflict graph `qPrimeAdj` and greedy independent set `greedyISQPrime` /
  `greedyISQPrime_spec` (`|I| ≥ m / 9`).
- Deterministic batch weak-edge coloring algorithm `chrobakNishizekiM` and its specification
  `chrobakNishizekiM_spec`, coloring at least `|E_w| / (9 * D^5)` weak edges in time
  `O(m + D * |E_w|)`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section EndpointConflictQPrime

/-- Greedy independent set on a finite graph `Q'` on `Fin m` with at most `m` edges (defined by a
partial out-neighbor map `target : Fin m → Option (Fin m)`): filters to `Z` of degree `≤ 2` and
greedily selects vertices in `O(m)` ticks, returning `I` with `9 * I.length ≥ m`
(`main.tex:669-676`). -/
def qPrimeAdj {m : ℕ} (target : Fin m → Option (Fin m)) (i j : Fin m) : Prop :=
  i ≠ j ∧ (target i = some j ∨ target j = some i)

instance instDecidableRelQPrimeAdj {m : ℕ} (target : Fin m → Option (Fin m)) :
    DecidableRel (qPrimeAdj target) :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (target i = some j ∨ target j = some i)))

/-- Neighbors of `i` in `Q'`. -/
def qPrimeNbrs {m : ℕ} (target : Fin m → Option (Fin m)) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (qPrimeAdj target i)

/-- Greedy independent set loop over a list `Z` of degree-`≤ 2` vertices in `Q'`, charging `3`
ticks per processed vertex. -/
def greedyISQPrimeAux {m : ℕ} (target : Fin m → Option (Fin m)) :
    List (Fin m) → Finset (Fin m) → List (Fin m) → TimeM ℕ (List (Fin m))
  | [], _, acc => pure acc.reverse
  | i :: rest, removed, acc => do
    TimeM.tick 3
    if i ∈ removed then
      greedyISQPrimeAux target rest removed acc
    else
      greedyISQPrimeAux target rest (removed ∪ insert i (qPrimeNbrs target i)) (i :: acc)

/-- Full greedy independent set on `Q'`: computes `Z = {i | deg_{Q'} i ≤ 2}` (1 tick per vertex
after counting in-degrees in `O(m)` ticks) and runs `greedyISQPrimeAux`. -/
def greedyISQPrime {m : ℕ} (target : Fin m → Option (Fin m)) : TimeM ℕ (List (Fin m)) := do
  TimeM.tick (2 * m)
  let Z := (List.finRange m).filter fun i ↦ decide ((qPrimeNbrs target i).card ≤ 2)
  greedyISQPrimeAux target Z ∅ []

private theorem sum_card_qPrimeNbrs_le {m : ℕ} (target : Fin m → Option (Fin m)) :
    ∑ i : Fin m, (qPrimeNbrs target i).card ≤ 2 * m := by
  have hsub : ∀ i : Fin m, qPrimeNbrs target i ⊆
      (target i).toFinset ∪ Finset.univ.filter (fun j : Fin m ↦ target j = some i) := by
    intro i j hj
    simp only [qPrimeNbrs, qPrimeAdj, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Option.mem_toFinset] at hj ⊢
    exact hj.2
  calc ∑ i : Fin m, (qPrimeNbrs target i).card
      ≤ ∑ i : Fin m, ((target i).toFinset.card +
          (Finset.univ.filter fun j : Fin m ↦ target j = some i).card) :=
        Finset.sum_le_sum fun i _ ↦ (Finset.card_le_card (hsub i)).trans (Finset.card_union_le _ _)
    _ = (∑ i : Fin m, (target i).toFinset.card) +
          ∑ i : Fin m, (Finset.univ.filter fun j : Fin m ↦ target j = some i).card :=
        Finset.sum_add_distrib
    _ ≤ m + m := by
        refine add_le_add ?_ ?_
        · calc ∑ i : Fin m, (target i).toFinset.card
              ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ by
                cases target i <;> simp
            _ = m := by simp
        · have hfib : ∑ i : Fin m, (Finset.univ.filter fun j : Fin m ↦ target j = some i).card =
              ∑ j : Fin m, ∑ i : Fin m, if target j = some i then 1 else 0 := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [Finset.sum_comm]
          rw [hfib]
          calc ∑ j : Fin m, ∑ i : Fin m, (if target j = some i then 1 else 0)
              ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ ↦ by
                cases h : target j with
                | none => simp
                | some k => simp
            _ = m := by simp
    _ = 2 * m := by omega

private theorem greedyISQPrimeAux_spec {m : ℕ} (target : Fin m → Option (Fin m)) :
    ∀ (L : List (Fin m)) (removed : Finset (Fin m)) (acc : List (Fin m)),
      (∀ i ∈ L, (qPrimeNbrs target i).card ≤ 2) →
      (∀ a ∈ acc, ∀ b ∈ acc, ¬ qPrimeAdj target a b) →
      (∀ a ∈ acc, insert a (qPrimeNbrs target a) ⊆ removed) →
      (∀ v ∈ removed, ∃ a ∈ acc, v = a ∨ qPrimeAdj target a v) →
      let res := greedyISQPrimeAux target L removed acc
      res.time ≤ 3 * L.length ∧
      (∀ i ∈ res.ret, i ∈ acc ∨ i ∈ L) ∧
      (∀ a ∈ res.ret, ∀ b ∈ res.ret, ¬ qPrimeAdj target a b) ∧
      (∀ i ∈ L, ∃ a ∈ res.ret, i = a ∨ qPrimeAdj target a i) ∧
      (∀ a ∈ acc, a ∈ res.ret) ∧
      (acc.Nodup → L.Nodup → (∀ i ∈ L, i ∉ acc) → res.ret.Nodup)
  | [], _, acc, _, hind, _, _ => by
    simp only [greedyISQPrimeAux, TimeM.ret_pure, TimeM.time_pure, List.length_nil, mul_zero,
      le_refl, List.mem_reverse, List.not_mem_nil, or_false, imp_self, implies_true,
      IsEmpty.forall_iff, true_and]
    exact ⟨hind, fun h _ _ ↦ List.nodup_reverse.mpr h⟩
  | i :: rest, removed, acc, hdeg, hind, hsub, hcov => by
    unfold greedyISQPrimeAux
    split_ifs with hrem
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have ih := greedyISQPrimeAux_spec target rest removed acc
        (fun j hj ↦ hdeg j (List.mem_cons_of_mem _ hj)) hind hsub hcov
      refine ⟨by simp only [List.length_cons]; omega,
        fun j hj ↦ (ih.2.1 j hj).imp_right (List.mem_cons_of_mem _), ih.2.2.1, ?_,
        ih.2.2.2.2.1, fun ha hL hd ↦ ih.2.2.2.2.2 ha (List.nodup_cons.mp hL).2
          fun j hj ↦ hd j (List.mem_cons_of_mem _ hj)⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · obtain ⟨a, ha, hrel⟩ := hcov j hrem
        exact ⟨a, ih.2.2.2.2.1 a ha, hrel⟩
      · exact ih.2.2.2.1 j hj'
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hi_not_acc : i ∉ acc := fun hm ↦ hrem (hsub i hm (Finset.mem_insert_self _ _))
      have hi_ind : ∀ a ∈ acc, ¬ qPrimeAdj target a i := fun a ha hadj ↦
        hrem (hsub a ha (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hadj⟩)))
      have hind' : ∀ a ∈ i :: acc, ∀ b ∈ i :: acc, ¬ qPrimeAdj target a b := by
        intro a ha b hb hadj
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact hadj.1 rfl
        · exact hi_ind b hb' ⟨hadj.1.symm, hadj.2.symm⟩
        · exact hi_ind a ha' hadj
        · exact hind a ha' b hb' hadj
      have hsub' : ∀ a ∈ i :: acc,
          insert a (qPrimeNbrs target a) ⊆ removed ∪ insert i (qPrimeNbrs target i) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Finset.subset_union_right
        · exact (hsub a ha').trans Finset.subset_union_left
      have hcov' : ∀ v ∈ removed ∪ insert i (qPrimeNbrs target i),
          ∃ a ∈ i :: acc, v = a ∨ qPrimeAdj target a v := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨a, ha, hrel⟩ := hcov v hv1
          exact ⟨a, List.mem_cons_of_mem _ ha, hrel⟩
        · rw [Finset.mem_insert] at hv2
          rcases hv2 with rfl | hv3
          · exact ⟨v, List.mem_cons_self, Or.inl rfl⟩
          · exact ⟨i, List.mem_cons_self, Or.inr (Finset.mem_filter.mp hv3).2⟩
      have ih := greedyISQPrimeAux_spec target rest (removed ∪ insert i (qPrimeNbrs target i))
        (i :: acc) (fun j hj ↦ hdeg j (List.mem_cons_of_mem _ hj)) hind' hsub' hcov'
      refine ⟨by simp only [List.length_cons]; omega, ?_, ih.2.2.1, ?_,
        fun a ha ↦ ih.2.2.2.2.1 a (List.mem_cons_of_mem _ ha), ?_⟩
      · intro j hj
        rcases ih.2.1 j hj with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ⟨j, ih.2.2.2.2.1 j List.mem_cons_self, Or.inl rfl⟩
        · exact ih.2.2.2.1 j hj'
      · intro ha hL hd
        rw [List.nodup_cons] at hL
        exact ih.2.2.2.2.2 (List.nodup_cons.mpr ⟨hi_not_acc, ha⟩) hL.2 fun j hj hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hL.1 hj
          · exact hd j (List.mem_cons_of_mem _ hj) hm'

/-- Specification of `greedyISQPrime` (`main.tex:672-676`): returns a duplicate-free independent
set `I` in `Q'` with `m ≤ 9 * I.length` in time at most `5 * m`. -/
theorem greedyISQPrime_spec {m : ℕ} (target : Fin m → Option (Fin m)) :
    let res := greedyISQPrime target
    res.time ≤ 5 * m ∧
    res.ret.Nodup ∧
    (∀ a ∈ res.ret, ∀ b ∈ res.ret, ¬ qPrimeAdj target a b) ∧
    m ≤ 9 * res.ret.length := by
  let Z := (List.finRange m).filter fun i ↦ decide ((qPrimeNbrs target i).card ≤ 2)
  have hZ_nd : Z.Nodup := (List.nodup_finRange m).filter _
  have hZ_deg : ∀ i ∈ Z, (qPrimeNbrs target i).card ≤ 2 := by
    intro i hi
    simp only [Z, List.mem_filter, decide_eq_true_eq] at hi
    exact hi.2
  have hZ_len_le : Z.length ≤ m := by
    calc Z.length ≤ (List.finRange m).length := List.length_filter_le _ _
      _ = m := List.length_finRange
  have h := greedyISQPrimeAux_spec target Z ∅ [] hZ_deg (by simp) (by simp) (by simp)
  have htime : (greedyISQPrime target).time ≤ 5 * m := by
    simp only [greedyISQPrime, TimeM.time_bind, TimeM.time_tick]
    have h1 := h.1
    change 2 * m + (greedyISQPrimeAux target Z ∅ []).time ≤ 5 * m
    omega
  -- Show `m ≤ 3 * Z.length` and `Z.length ≤ 3 * res.ret.length`.
  have hZ_ge : m ≤ 3 * Z.length := by
    have hZ_fin : Z.toFinset =
      Finset.univ.filter fun i : Fin m ↦ (qPrimeNbrs target i).card ≤ 2 := by
      ext i; simp [Z]
    have hbig_sum : 3 * (m - Z.length) ≤ ∑ i : Fin m, (qPrimeNbrs target i).card := by
      let B := Finset.univ.filter fun i : Fin m ↦ 3 ≤ (qPrimeNbrs target i).card
      have hB_card : B.card = m - Z.length := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (p := fun i ↦ (qPrimeNbrs target i).card ≤ 2)
        have h1 : (Finset.univ.filter fun i : Fin m ↦ (qPrimeNbrs target i).card ≤ 2).card =
            Z.length := by
          rw [← hZ_fin, List.toFinset_card_of_nodup hZ_nd]
        have h2 : (Finset.univ.filter fun i : Fin m ↦ ¬ (qPrimeNbrs target i).card ≤ 2) = B := by
          ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [h1, h2, Finset.card_univ, Fintype.card_fin] at hpart
        omega
      calc 3 * (m - Z.length)
          = B.card * 3 := by rw [hB_card, mul_comm]
        _ = ∑ _i ∈ B, 3 := by simp
        _ ≤ ∑ i ∈ B, (qPrimeNbrs target i).card :=
            Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin m, (qPrimeNbrs target i).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hsum := sum_card_qPrimeNbrs_le target
    omega
  have hI_ge : Z.length ≤ 3 * (greedyISQPrime target).ret.length := by
    have hsub : Z.toFinset ⊆ (greedyISQPrime target).ret.toFinset.biUnion
        fun a ↦ insert a (qPrimeNbrs target a) := by
      intro i hi
      obtain ⟨a, ha, hrel⟩ := h.2.2.2.1 i (List.mem_toFinset.mp hi)
      refine Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, ?_⟩
      rcases hrel with rfl | hadj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    calc Z.length = Z.toFinset.card := (List.toFinset_card_of_nodup hZ_nd).symm
      _ ≤ ((greedyISQPrime target).ret.toFinset.biUnion
            fun a ↦ insert a (qPrimeNbrs target a)).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ (greedyISQPrime target).ret.toFinset, (insert a (qPrimeNbrs target a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ (greedyISQPrime target).ret.toFinset, 3 := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_Z : a ∈ Z := (h.2.1 a (List.mem_toFinset.mp ha)).resolve_left (List.not_mem_nil)
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hZ_deg a ha_Z) 1)
      _ = 3 * (greedyISQPrime target).ret.length := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
          unfold greedyISQPrime
          simp only [TimeM.ret_bind]
          change 3 * (greedyISQPrimeAux target Z ∅ []).ret.toFinset.card =
            3 * (greedyISQPrimeAux target Z ∅ []).ret.length
          rw [List.toFinset_card_of_nodup (h.2.2.2.2.2 List.nodup_nil hZ_nd (by simp))]
  exact ⟨htime, h.2.2.2.2.2 List.nodup_nil hZ_nd (by simp), h.2.2.1, by omega⟩

end EndpointConflictQPrime

section ChrobakNishizekiAlgorithm

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}

/-- Helper: single step of non-interaction invariants for `colorIndependentBatch`. -/
private theorem colorIndependentBatch_step_nonint [DecidableEq V] (hD : G.maxDegree ≤ D)
    {e : V × V} {rest : List (V × V)} {π : PartialEdgeColoring G D}
    (hvalid : ∀ a ∈ e :: rest, IsWeakAt G D a.1 a.2 ∧ π.color s(a.1, a.2) = none)
    (hsame : ∀ e₁ ∈ e :: rest, ∀ e₂ ∈ e :: rest,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret)
    (hdisj : (e :: rest).Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1))
    (hend : ∀ (i j : ℕ) (hi : i < (e :: rest).length) (hj : j < (e :: rest).length), i ≠ j →
      let ei := (e :: rest)[i]'hi
      let ej := (e :: rest)[j]'hj
      let hi_v := hvalid ei (List.getElem_mem hi)
      ∀ hne :
          (algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1)
    {j : ℕ} (hj : j < rest.length) :
    let he := hvalid e List.mem_cons_self
    let π' := (algorithmicVALM G hD π he.1 he.2 none (fun _ h ↦ nomatch h)).ret.coloring
    let ej := rest[j]'hj
    let hj_v := hvalid ej (List.mem_cons_of_mem _ (List.getElem_mem hj))
    (∀ z' : V, G.Adj ej.1 z' → π'.color s(ej.1, z') = π.color s(ej.1, z')) ∧
    (∀ z' : V, G.Adj ej.1 z' → π'.usedColors z' = π.usedColors z') ∧
    (algorithmicVALTypeM G π' ej.1 ej.2 none).ret =
      (algorithmicVALTypeM G π ej.1 ej.2 none).ret ∧
    (∀ edge ∈ pathEdges (algorithmicVALM G hD π hj_v.1 hj_v.2 none
        (fun _ h ↦ nomatch h)).ret.altPathVertices,
      π'.color edge = π.color edge) ∧
    (∃ hn'_after : π'.color s(ej.1, ej.2) = none,
      (algorithmicVALM G hD π' hj_v.1 hn'_after none
        (fun _ h ↦ nomatch h)).ret.altPathVertices =
      (algorithmicVALM G hD π hj_v.1 hj_v.2 none
        (fun _ h ↦ nomatch h)).ret.altPathVertices) := by
  have he := hvalid e List.mem_cons_self
  have hdisj_cons := List.pairwise_cons.mp hdisj
  have hj_mem : rest[j]'hj ∈ e :: rest := List.mem_cons_of_mem _ (List.getElem_mem hj)
  have hj_v := hvalid (rest[j]'hj) hj_mem
  have h1 := hend 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_ne_add_one j)
  have h2 := hend (j + 1) 0 (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _) (Nat.succ_ne_zero j)
  exact no_interaction_of_disjoint_closedNhd_and_endpoints G hD π he.1 he.2 hj_v.1 hj_v.2
    (hsame e List.mem_cons_self _ hj_mem)
    (hdisj_cons.1 _ (List.getElem_mem hj)) h1 h2

private theorem colorIndependentBatch_step_valid [DecidableEq V] (hD : G.maxDegree ≤ D)
    {e : V × V} {rest : List (V × V)} {π : PartialEdgeColoring G D}
    (hvalid : ∀ a ∈ e :: rest, IsWeakAt G D a.1 a.2 ∧ π.color s(a.1, a.2) = none)
    (hsame : ∀ e₁ ∈ e :: rest, ∀ e₂ ∈ e :: rest,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret)
    (hdisj : (e :: rest).Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1))
    (hend : ∀ (i j : ℕ) (hi : i < (e :: rest).length) (hj : j < (e :: rest).length), i ≠ j →
      let ei := (e :: rest)[i]'hi
      let ej := (e :: rest)[j]'hj
      let hi_v := hvalid ei (List.getElem_mem hi)
      ∀ hne :
          (algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1) :
    let he := hvalid e List.mem_cons_self
    let π' := (algorithmicVALM G hD π he.1 he.2 none (fun _ h ↦ nomatch h)).ret.coloring
    ∀ a ∈ rest, IsWeakAt G D a.1 a.2 ∧ π'.color s(a.1, a.2) = none := by
  intro he π' a ha
  rw [List.mem_iff_getElem] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  have hj_v := hvalid (rest[j]'hj) (List.mem_cons_of_mem _ (List.getElem_mem hj))
  exact ⟨hj_v.1,
    (colorIndependentBatch_step_nonint G hD hvalid hsame hdisj hend hj).2.2.2.2.choose⟩

private theorem colorIndependentBatch_step_same [DecidableEq V] (hD : G.maxDegree ≤ D)
    {e : V × V} {rest : List (V × V)} {π : PartialEdgeColoring G D}
    (hvalid : ∀ a ∈ e :: rest, IsWeakAt G D a.1 a.2 ∧ π.color s(a.1, a.2) = none)
    (hsame : ∀ e₁ ∈ e :: rest, ∀ e₂ ∈ e :: rest,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret)
    (hdisj : (e :: rest).Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1))
    (hend : ∀ (i j : ℕ) (hi : i < (e :: rest).length) (hj : j < (e :: rest).length), i ≠ j →
      let ei := (e :: rest)[i]'hi
      let ej := (e :: rest)[j]'hj
      let hi_v := hvalid ei (List.getElem_mem hi)
      ∀ hne :
          (algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1) :
    let he := hvalid e List.mem_cons_self
    let π' := (algorithmicVALM G hD π he.1 he.2 none (fun _ h ↦ nomatch h)).ret.coloring
    ∀ a₁ ∈ rest, ∀ a₂ ∈ rest,
      (algorithmicVALTypeM G π' a₁.1 a₁.2 none).ret =
        (algorithmicVALTypeM G π' a₂.1 a₂.2 none).ret := by
  intro he π' a₁ ha₁ a₂ ha₂
  rw [List.mem_iff_getElem] at ha₁ ha₂
  obtain ⟨j₁, hj₁, rfl⟩ := ha₁
  obtain ⟨j₂, hj₂, rfl⟩ := ha₂
  rw [(colorIndependentBatch_step_nonint G hD hvalid hsame hdisj hend hj₁).2.2.1,
    (colorIndependentBatch_step_nonint G hD hvalid hsame hdisj hend hj₂).2.2.1]
  exact hsame _ (List.mem_cons_of_mem _ (List.getElem_mem hj₁))
    _ (List.mem_cons_of_mem _ (List.getElem_mem hj₂))

private theorem colorIndependentBatch_step_end [DecidableEq V] (hD : G.maxDegree ≤ D)
    {e : V × V} {rest : List (V × V)} {π : PartialEdgeColoring G D}
    (hvalid : ∀ a ∈ e :: rest, IsWeakAt G D a.1 a.2 ∧ π.color s(a.1, a.2) = none)
    (hsame : ∀ e₁ ∈ e :: rest, ∀ e₂ ∈ e :: rest,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret)
    (hdisj : (e :: rest).Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1))
    (hend : ∀ (i j : ℕ) (hi : i < (e :: rest).length) (hj : j < (e :: rest).length), i ≠ j →
      let ei := (e :: rest)[i]'hi
      let ej := (e :: rest)[j]'hj
      let hi_v := hvalid ei (List.getElem_mem hi)
      ∀ hne :
          (algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1) :
    let he := hvalid e List.mem_cons_self
    let π' := (algorithmicVALM G hD π he.1 he.2 none (fun _ h ↦ nomatch h)).ret.coloring
    let hvalid' := colorIndependentBatch_step_valid G hD hvalid hsame hdisj hend
    ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
      let ei := rest[i]'hi
      let ej := rest[j]'hj
      let hi_v := hvalid' ei (List.getElem_mem hi)
      ∀ hne : (algorithmicVALM G hD π' hi_v.1 hi_v.2 none
          (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π' hi_v.1 hi_v.2 none
          (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1 := by
  intro he π' hvalid' i j hi hj hij ei ej hi_v hne
  have heq_P : (algorithmicVALM G hD π' hi_v.1 hi_v.2 none
      (fun _ h ↦ nomatch h)).ret.altPathVertices =
    (algorithmicVALM G hD π (hvalid ei (List.mem_cons_of_mem _ (List.getElem_mem hi))).1
      (hvalid ei (List.mem_cons_of_mem _ (List.getElem_mem hi))).2 none
      (fun _ h ↦ nomatch h)).ret.altPathVertices :=
    (colorIndependentBatch_step_nonint G hD hvalid hsame hdisj hend hi).2.2.2.2.choose_spec
  have h0 := hend (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
  have hget_eq : ∀ (L₁ L₂ : List V), L₁ = L₂ → ∀ (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      L₁.getLast h₁ = L₂.getLast h₂ := by
    rintro _ _ rfl _ _; rfl
  rw [hget_eq _ _ heq_P hne (heq_P ▸ hne)]
  exact h0 (heq_P ▸ hne)

/-- Sequential execution of `algorithmicVALM` over a non-interacting list `I` of uncolored
oriented weak edges of the same type. -/
private noncomputable def colorIndependentBatch [DecidableEq V] (hD : G.maxDegree ≤ D) :
    (I : List (V × V)) → (π : PartialEdgeColoring G D) →
    (hvalid : ∀ e ∈ I, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none) →
    (hsame : ∀ e₁ ∈ I, ∀ e₂ ∈ I,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret) →
    (hdisj : I.Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) →
    (hend : ∀ (i j : ℕ) (hi : i < I.length) (hj : j < I.length), i ≠ j →
      let ei := I[i]'hi
      let ej := I[j]'hj
      let hi_v := hvalid ei (List.getElem_mem hi)
      ∀ hne :
          (algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1) →
    TimeM ℕ (PartialEdgeColoring G D)
  | [], π, _, _, _, _ => pure π
  | e :: rest, π, hvalid, hsame, hdisj, hend => do
    have he := hvalid e List.mem_cons_self
    let run := algorithmicVALM G hD π he.1 he.2 none (fun _ h ↦ nomatch h)
    TimeM.tick run.time
    colorIndependentBatch hD rest run.ret.coloring
      (colorIndependentBatch_step_valid G hD hvalid hsame hdisj hend)
      (colorIndependentBatch_step_same G hD hvalid hsame hdisj hend)
      (List.pairwise_cons.mp hdisj).2
      (colorIndependentBatch_step_end G hD hvalid hsame hdisj hend)

private theorem colorIndependentBatch_spec [DecidableEq V] (hD : G.maxDegree ≤ D) :
    ∀ (I : List (V × V)) (π : PartialEdgeColoring G D)
      (hvalid : ∀ e ∈ I, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
      (hsame : ∀ e₁ ∈ I, ∀ e₂ ∈ I,
        (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
          (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret)
      (hdisj : I.Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1))
      (hend : ∀ (i j : ℕ) (hi : i < I.length) (hj : j < I.length), i ≠ j →
        let ei := I[i]'hi
        let ej := I[j]'hj
        let hi_v := hvalid ei (List.getElem_mem hi)
        ∀ hne :
            (algorithmicVALM G hD π hi_v.1 hi_v.2 none
              (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
          ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
              (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
            closedNhd G ej.1),
      let res := colorIndependentBatch G hD I π hvalid hsame hdisj hend
      res.ret.coloredEdges = π.coloredEdges ∪ (I.map fun e ↦ s(e.1, e.2)).toFinset ∧
      res.time ≤ (8 * D + 7) * I.length +
        2 * ∑ k : Fin I.length,
          let ek := I[k.1]'k.2
          let hk_v := hvalid ek (List.getElem_mem k.2)
          (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).length
  | [], π, _, _, _, _ => by
    simp [colorIndependentBatch]
  | e :: rest, π, hvalid, hsame, hdisj, hend => by
    unfold colorIndependentBatch
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have he := hvalid e List.mem_cons_self
    set π' := (algorithmicVALM G hD π he.1 he.2 none (fun _ h ↦ nomatch h)).ret.coloring
    have hspec_e := algorithmicVALM_spec G hD π he.1 he.2 none (fun _ h ↦ nomatch h)
    have hvalid' := colorIndependentBatch_step_valid G hD hvalid hsame hdisj hend
    have hsame' := colorIndependentBatch_step_same G hD hvalid hsame hdisj hend
    have hdisj' := (List.pairwise_cons.mp hdisj).2
    have hend' := colorIndependentBatch_step_end G hD hvalid hsame hdisj hend
    have ih := colorIndependentBatch_spec hD rest π' hvalid' hsame' hdisj' hend'
    refine ⟨?_, ?_⟩
    · rw [ih.1, hspec_e.1]
      ext edge
      simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
      tauto
    · have hsum_succ : (∑ k : Fin (e :: rest).length,
          let ek := (e :: rest)[k.1]'k.2
          let hk_v := hvalid ek (List.getElem_mem k.2)
          (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).length) =
        (pathEdges (algorithmicVALM G hD π he.1 he.2 none
          (fun _ h ↦ nomatch h)).ret.altPathVertices).length +
        ∑ k : Fin rest.length,
          let ek := rest[k.1]'k.2
          let hk_v := hvalid ek (List.mem_cons_of_mem _ (List.getElem_mem k.2))
          (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).length :=
        Fin.sum_univ_succ (n := rest.length) _
      rw [hsum_succ]
      have hsum_eq : (∑ k : Fin rest.length,
          (pathEdges (algorithmicVALM G hD π'
            (hvalid' (rest[k.1]'k.2) (List.getElem_mem k.2)).1
            (hvalid' (rest[k.1]'k.2) (List.getElem_mem k.2)).2
            none (fun _ h ↦ nomatch h)).ret.altPathVertices).length) =
        ∑ k : Fin rest.length,
          (pathEdges (algorithmicVALM G hD π
            (hvalid (rest[k.1]'k.2) (List.mem_cons_of_mem _ (List.getElem_mem k.2))).1
            (hvalid (rest[k.1]'k.2) (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2
            none (fun _ h ↦ nomatch h)).ret.altPathVertices).length := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk :=
          (colorIndependentBatch_step_nonint G hD hvalid hsame hdisj hend k.2).2.2.2.2.choose_spec
        rw [hk]
      have hte := hspec_e.2.1
      have hih_t := ih.2
      dsimp only at hih_t ⊢
      rw [hsum_eq] at hih_t
      simp only [List.length_cons] at hih_t ⊢
      linarith

/-- Helper: for any list `S` of oriented edges of the same type with pairwise disjoint closed
neighborhoods `N[e.1]`, the total number of edges across all their alternating paths is at most
`2 * |E(G)|` (every edge of `G` appears in at most two paths, since distinct maximal `(a, b)`-paths
are vertex-disjoint unless one is the reverse of the other!). -/
private theorem sum_pathEdges_le_two_mul_edges [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (S : List (V × V))
    (hvalid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
    (hsame : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret)
    (hdisj : S.Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) :
    (∑ k : Fin S.length,
      let ek := S[k.1]'k.2
      let hk_v := hvalid ek (List.getElem_mem k.2)
      (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
        (fun _ h ↦ nomatch h)).ret.altPathVertices).length) ≤
      2 * G.edgeFinset.card := by
  classical
  let P_of : Fin S.length → List V := fun k ↦
    let ek := S[k.1]'k.2
    let hk_v := hvalid ek (List.getElem_mem k.2)
    (algorithmicVALM G hD π hk_v.1 hk_v.2 none (fun _ h ↦ nomatch h)).ret.altPathVertices
  have hP_nd : ∀ k : Fin S.length, (pathEdges (P_of k)).Nodup := by
    intro k
    have hsp := algorithmicVALM_spec G hD π
      (hvalid (S[k.1]'k.2) (List.getElem_mem k.2)).1
      (hvalid (S[k.1]'k.2) (List.getElem_mem k.2)).2 none (fun _ h ↦ nomatch h)
    rcases hsp.2.2.1 with ⟨hnil, _⟩ | ⟨c, cF, hne, _, hcf, _, hPeq, _⟩
    · simp [P_of, hnil, pathEdges_nil]
    · exact nodup_pathEdges (by dsimp only [P_of]; rw [hPeq]; exact nodup_altPath π hne hcf)
  have hP_sub : ∀ k : Fin S.length, (pathEdges (P_of k)).toFinset ⊆ G.edgeFinset := by
    intro k e he
    rw [List.mem_toFinset] at he
    have hsp := algorithmicVALM_spec G hD π
      (hvalid (S[k.1]'k.2) (List.getElem_mem k.2)).1
      (hvalid (S[k.1]'k.2) (List.getElem_mem k.2)).2 none (fun _ h ↦ nomatch h)
    rcases hsp.2.2.1 with ⟨hnil, _⟩ | ⟨c, cF, _, _, _, _, hPeq, _⟩
    · simp [P_of, hnil, pathEdges_nil] at he
    · dsimp only [P_of] at he; rw [hPeq] at he
      rcases color_mem_of_mem_pathEdges_altPath π he with hc | hc <;>
      · rw [mem_edgeFinset]
        induction e using Sym2.ind with | _ a b => exact π.adj_of_color_eq_some hc
  have hrew : (∑ k : Fin S.length, (pathEdges (P_of k)).length) =
      ∑ e ∈ G.edgeFinset, ∑ k : Fin S.length, if e ∈ pathEdges (P_of k) then 1 else 0 := by
    have hk_eq : ∀ k : Fin S.length, (pathEdges (P_of k)).length =
        ∑ e ∈ G.edgeFinset, if e ∈ pathEdges (P_of k) then 1 else 0 := by
      intro k
      rw [← List.toFinset_card_of_nodup (hP_nd k)]
      have hcongr : ∀ e ∈ G.edgeFinset,
          (if e ∈ pathEdges (P_of k) then 1 else 0) =
            (if e ∈ (pathEdges (P_of k)).toFinset then 1 else 0) := by intro e _; simp
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hP_sub k), Finset.sum_const, smul_eq_mul, mul_one]
    simp_rw [hk_eq]
    rw [Finset.sum_comm]
  rw [hrew]
  calc ∑ e ∈ G.edgeFinset, ∑ k : Fin S.length, (if e ∈ pathEdges (P_of k) then 1 else 0)
      ≤ ∑ _e ∈ G.edgeFinset, 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        let Hit : Finset (Fin S.length) := Finset.univ.filter fun k ↦ e ∈ pathEdges (P_of k)
        have hcard : (∑ k : Fin S.length, if e ∈ pathEdges (P_of k) then 1 else 0) = Hit.card := by
          simp [Hit]
        rw [hcard]
        by_cases hH : Hit.Nonempty
        · obtain ⟨k₁, hk₁⟩ := hH
          have hk₁_mem : e ∈ pathEdges (P_of k₁) := (Finset.mem_filter.mp hk₁).2
          have hsp₁ := algorithmicVALM_spec G hD π
            (hvalid (S[k₁.1]'k₁.2) (List.getElem_mem k₁.2)).1
            (hvalid (S[k₁.1]'k₁.2) (List.getElem_mem k₁.2)).2 none (fun _ h ↦ nomatch h)
          rcases hsp₁.2.2.1 with ⟨hnil, _⟩ | ⟨c₁, cF₁, hne₁, _, hcf₁, _, hPeq₁, hteq₁⟩
          · simp [P_of, hnil, pathEdges_nil] at hk₁_mem
          · set w₁ := (altPath π (S[k₁.1]'k₁.2).1 c₁ cF₁).getLast
              (altPath_ne_nil π (S[k₁.1]'k₁.2).1 c₁ cF₁)
            -- `k ↦ (S[k.1]'k.2).1` is injective on `Fin S.length` (since closed neighborhoods are
            -- disjoint!),
            -- and every `k ∈ Hit` maps into `{(S[k₁]).1, w₁}`!
            have hinj_x : Set.InjOn (fun k : Fin S.length ↦ (S[k.1]'k.2).1)
              (Hit : Set (Fin S.length)) := by
              intro a _ b _ heq
              dsimp only at heq
              by_contra hne_ab
              have hdisj_ab : Disjoint (closedNhd G (S[a.1]'a.2).1) (closedNhd G (S[b.1]'b.2).1)
                := by
                rcases lt_or_gt_of_ne (fun h ↦ hne_ab (Fin.ext h)) with hlt | hgt
                · exact List.pairwise_iff_getElem.mp hdisj a.1 b.1 a.2 b.2 hlt
                · exact (List.pairwise_iff_getElem.mp hdisj b.1 a.1 b.2 a.2 hgt).symm
              exact Finset.disjoint_left.mp hdisj_ab ((mem_closedNhd G).mpr (Or.inl rfl))
                (heq ▸ (mem_closedNhd G).mpr (Or.inl rfl))
            have hmaps : Set.MapsTo (fun k : Fin S.length ↦ (S[k.1]'k.2).1)
                (Hit : Set (Fin S.length)) ({(S[k₁.1]'k₁.2).1, w₁} : Finset V) := by
              intro k₂ hk₂
              have hk₂_mem : e ∈ pathEdges (P_of k₂) := (Finset.mem_filter.mp hk₂).2
              have hsp₂ := algorithmicVALM_spec G hD π
                (hvalid (S[k₂.1]'k₂.2) (List.getElem_mem k₂.2)).1
                (hvalid (S[k₂.1]'k₂.2)
                  (List.getElem_mem k₂.2)).2 none (fun _ h ↦ nomatch h)
              rcases hsp₂.2.2.1 with ⟨hnil₂, _⟩ | ⟨c₂, cF₂, hne₂, _, hcf₂, _, hPeq₂, hteq₂⟩
              · simp [P_of, hnil₂, pathEdges_nil] at hk₂_mem
              · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
                by_contra hnot
                push Not at hnot
                have hset_eq : ({c₂, cF₂} : Finset (Fin D)) = {c₁, cF₁} := by
                  have ht : altTypePair hne₂ = altTypePair hne₁ := by
                    rw [← hteq₂, ← hteq₁, hsp₂.2.2.2.2.2, hsp₁.2.2.2.2.2]
                    exact hsame _ (List.getElem_mem k₂.2) _ (List.getElem_mem k₁.2)
                  rw [altTypePair_eq_iff] at ht
                  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Finset.pair_comm _ _
                have hd := altPath_disjoint_of_ne_endpoints π hne₁ rfl hset_eq hcf₁ hcf₂ hne₁ hne₂
                  hnot.1 hnot.2
                dsimp only [P_of] at hk₁_mem hk₂_mem
                rw [hPeq₁] at hk₁_mem; rw [hPeq₂] at hk₂_mem
                induction e using Sym2.ind with
                | _ u v =>
                  exact hd u (mem_of_mem_pathEdges hk₁_mem (Sym2.mem_mk_left u v))
                    (mem_of_mem_pathEdges hk₂_mem (Sym2.mem_mk_left u v))
            exact (Finset.card_le_card_of_injOn _ hmaps hinj_x).trans Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty] at hH; simp [hH]
    _ = 2 * G.edgeFinset.card := by simp [mul_comm]

/-- Pigeonhole existence of a frequent alternating-path type (`|E_t| * D^2 ≥ |EwList|`). -/
private theorem exists_frequent_altType (hD1 : 1 ≤ D) (π : PartialEdgeColoring G D)
    (EwList : List (V × V)) (huniq : (EwList.map fun e ↦ s(e.1, e.2)).Nodup) :
    ∃ t : AltType D,
      EwList.length ≤ (EwList.filter fun e ↦
        decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)).length * D ^ 2 := by
  classical
  have hcard_t : Fintype.card (AltType D) ≤ D ^ 2 := card_altType_le_sq hD1
  have hsum_t : ∑ t : AltType D,
      (EwList.filter fun e ↦ decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)).length =
      EwList.length := by
    have hnd : EwList.Nodup := List.Nodup.of_map _ huniq
    have h1 : ∀ t : AltType D,
        (EwList.filter fun e ↦ decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)).length =
        (EwList.toFinset.filter fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).ret = t).card := by
      intro t
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext e; simp
    simp_rw [h1]
    rw [← Finset.card_eq_sum_card_fiberwise (f :=
      fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).ret)
      (s := EwList.toFinset) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      List.toFinset_card_of_nodup hnd]
  by_contra hnot
  push Not at hnot
  have hlt : ∑ t : AltType D,
      (EwList.filter fun e ↦ decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)).length *
        D ^ 2 < Fintype.card (AltType D) * EwList.length := by
    have hne_t : (Finset.univ : Finset (AltType D)).Nonempty := ⟨none, Finset.mem_univ _⟩
    calc ∑ t : AltType D,
          (EwList.filter fun e ↦ decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)).length *
            D ^ 2
        < ∑ _t : AltType D, EwList.length :=
          Finset.sum_lt_sum_of_nonempty hne_t fun t _ ↦ hnot t
      _ = Fintype.card (AltType D) * EwList.length := by simp
  rw [← Finset.sum_mul, hsum_t] at hlt
  have hle : Fintype.card (AltType D) * EwList.length ≤ D ^ 2 * EwList.length :=
    Nat.mul_le_mul_right _ hcard_t
  rw [mul_comm (D ^ 2)] at hle
  omega

/-- Target map of the endpoint-conflict graph `Q'` on `S` (`main.tex:669-676`). -/
private noncomputable def chrobakTarget [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (S : List (V × V))
    (hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none) :
    Fin S.length → Option (Fin S.length) := fun k ↦
  let ek := S[k.1]'k.2
  let hk_v := hS_valid ek (List.getElem_mem k.2)
  let P := (algorithmicVALM G hD π hk_v.1 hk_v.2 none
    (fun _ h ↦ nomatch h)).ret.altPathVertices
  if hne : P ≠ [] then
    (List.finRange S.length).find? fun k' ↦
      decide (P.getLast hne ∈ closedNhd G (S[k'.1]'k'.2).1)
  else
    none

private theorem chrobakI_valid [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (S : List (V × V))
    (hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none) :
    let I_idx := (greedyISQPrime (chrobakTarget G hD π S hS_valid)).ret
    let I := I_idx.map fun k ↦ S[k.1]'k.2
    ∀ e ∈ I, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none := by
  intro I_idx I e he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
  exact hS_valid _ (List.getElem_mem k.2)

private theorem chrobakI_same [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (S : List (V × V))
    (hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
    (hS_same : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret) :
    let I_idx := (greedyISQPrime (chrobakTarget G hD π S hS_valid)).ret
    let I := I_idx.map fun k ↦ S[k.1]'k.2
    ∀ e₁ ∈ I, ∀ e₂ ∈ I,
      (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
        (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret := by
  intro I_idx I e₁ he₁ e₂ he₂
  obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp he₁
  obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp he₂
  exact hS_same _ (List.getElem_mem k₁.2) _ (List.getElem_mem k₂.2)

private theorem chrobakI_disj [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (S : List (V × V))
    (hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
    (hS_disj : S.Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) :
    let I_idx := (greedyISQPrime (chrobakTarget G hD π S hS_valid)).ret
    let I := I_idx.map fun k ↦ S[k.1]'k.2
    I.Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1) := by
  intro I_idx I
  rw [List.pairwise_map]
  have hI_spec := greedyISQPrime_spec (chrobakTarget G hD π S hS_valid)
  have hpw_idx : I_idx.Pairwise (· ≠ ·) := hI_spec.2.1
  refine hpw_idx.imp fun {k₁ k₂} hne ↦ ?_
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hS_disj k₁.1 k₂.1 k₁.2 k₂.2 hlt
  · exact (List.pairwise_iff_getElem.mp hS_disj k₂.1 k₁.1 k₂.2 k₁.2 hgt).symm

private theorem chrobakI_end [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (S : List (V × V))
    (hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
    (hS_disj : S.Pairwise fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) :
    let target := chrobakTarget G hD π S hS_valid
    let I_idx := (greedyISQPrime target).ret
    let I := I_idx.map fun k ↦ S[k.1]'k.2
    let hI_valid := chrobakI_valid G hD π S hS_valid
    ∀ (i j : ℕ) (hi : i < I.length) (hj : j < I.length), i ≠ j →
      let ei := I[i]'hi
      let ej := I[j]'hj
      let hi_v := hI_valid ei (List.getElem_mem hi)
      ∀ hne : (algorithmicVALM G hD π hi_v.1 hi_v.2 none
          (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
        ((algorithmicVALM G hD π hi_v.1 hi_v.2 none
          (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
          closedNhd G ej.1 := by
  intro target I_idx I hI_valid i j hi hj hij ei ej hi_v hne hmem_w
  have hI_spec := greedyISQPrime_spec target
  have hi' : i < I_idx.length := by simpa [I] using hi
  have hj' : j < I_idx.length := by simpa [I] using hj
  set ki := I_idx[i]'hi'
  set kj := I_idx[j]'hj'
  have hei_eq : ei = S[ki.1]'ki.2 := by simp [ei, I, ki]
  have hej_eq : ej = S[kj.1]'kj.2 := by simp [ej, I, kj]
  have hki_ne_kj : ki ≠ kj := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hI_spec.2.1
    exact hij (Fin.mk.inj (hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq))
  have hnot_adj : ¬ qPrimeAdj target ki kj :=
    hI_spec.2.2.1 ki (List.getElem_mem hi') kj (List.getElem_mem hj')
  have hP_eq : (algorithmicVALM G hD π (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).1
      (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).2 none
      (fun _ h ↦ nomatch h)).ret.altPathVertices =
    (algorithmicVALM G hD π hi_v.1 hi_v.2 none (fun _ h ↦ nomatch h)).ret.altPathVertices := by
    have hgen : ∀ (p q : V × V) (hp : p = q)
        (h1 : IsWeakAt G D p.1 p.2 ∧ π.color s(p.1, p.2) = none)
        (h2 : IsWeakAt G D q.1 q.2 ∧ π.color s(q.1, q.2) = none),
        (algorithmicVALM G hD π h1.1 h1.2 none (fun _ h ↦ nomatch h)).ret.altPathVertices =
        (algorithmicVALM G hD π h2.1 h2.2 none (fun _ h ↦ nomatch h)).ret.altPathVertices := by
      rintro _ _ rfl _ _; rfl
    exact hgen _ _ hei_eq.symm (hS_valid _ (List.getElem_mem ki.2)) hi_v
  have ht_eq : target ki = some kj := by
    dsimp only [target, chrobakTarget]
    have hne' : (algorithmicVALM G hD π (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).1
        (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).2 none
        (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [] := hP_eq.symm ▸ hne
    rw [dite_eq_left hne']
    have hget_eq : ∀ (L₁ L₂ : List V), L₁ = L₂ → ∀ (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
        L₁.getLast h₁ = L₂.getLast h₂ := by
      rintro _ _ rfl _ _; rfl
    have hmem_w' : ((algorithmicVALM G hD π (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).1
        (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).2 none
        (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne' ∈
        closedNhd G (S[kj.1]'kj.2).1 := by
      rw [hget_eq _ _ hP_eq hne' hne, ← hej_eq]; exact hmem_w
    cases hfind : (List.finRange S.length).find? fun k' ↦
        decide (((algorithmicVALM G hD π (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).1
          (hS_valid (S[ki.1]'ki.2) (List.getElem_mem ki.2)).2 none
          (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne' ∈
          closedNhd G (S[k'.1]'k'.2).1) with
    | none =>
      have hall := List.find?_eq_none.mp hfind kj (List.mem_finRange kj)
      simp [hmem_w'] at hall
    | some k' =>
      have hk' := List.find?_some hfind
      simp only [decide_eq_true_eq] at hk'
      congr 1
      by_contra hne_k
      have hdisj_k : Disjoint (closedNhd G (S[k'.1]'k'.2).1) (closedNhd G (S[kj.1]'kj.2).1) := by
        rcases lt_or_gt_of_ne (fun h ↦ hne_k (Fin.ext h)) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hS_disj k'.1 kj.1 k'.2 kj.2 hlt
        · exact (List.pairwise_iff_getElem.mp hS_disj kj.1 k'.1 kj.2 k'.2 hgt).symm
      exact Finset.disjoint_left.mp hdisj_k hk' hmem_w'
  exact hnot_adj ⟨hki_ne_kj, Or.inl ht_eq⟩

/-- **Lemma 11 (Chrobak and Nishizeki)** (`lem:chrobak-nishizeki`, `main.tex:621-681`):
given `G` with `G.maxDegree ≤ D` (`1 ≤ D`), a set `E_w` of `D`-weak edges (given as a list of
oriented weak edges `EwList` with distinct underlying undirected edges), and a partial
`D`-edge-coloring `π` coloring `E_0 = E(G) \ E_w`, deterministically computes an extended partial
`D`-edge-coloring `π'` coloring `E_1 ⊇ E_0` (`E_1 \ E_0 ⊆ E_w`) with
`|E_1 \ E_0| ≥ |E_w| / (9 * D^5)` in time `O(|E(G)| + |E_w| * D)`! -/
noncomputable def chrobakNishizekiM [DecidableEq V] (hD : G.maxDegree ≤ D) (hD1 : 1 ≤ D)
    (π : PartialEdgeColoring G D) (EwList : List (V × V))
    (hvalid : ∀ e ∈ EwList, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
    (huniq : (EwList.map fun e ↦ s(e.1, e.2)).Nodup) : TimeM ℕ (PartialEdgeColoring G D) := do
  if _hnil : EwList = [] then
    pure π
  else
    -- Step 1: determine the `AltType` of every edge in `EwList` in `O(|E_w| * D)` ticks.
    let typeTicks := (EwList.map fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).time).sum
    TimeM.tick typeTicks
    -- Step 2: pick a most frequent type `t` (`O(|E_w|)` ticks via pigeonhole / counting).
    TimeM.tick (EwList.length + 1)
    let t : AltType D := (exists_frequent_altType G hD1 π EwList huniq).choose
    let Et : List (V × V) := EwList.filter fun e ↦
      decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)
    have hEt_sub : ∀ e ∈ Et, e ∈ EwList := fun e he ↦ (List.mem_filter.mp he).1
    have hEt_uniq : (Et.map fun e ↦ s(e.1, e.2)).Nodup := by
      have hsub := List.filter_sublist (l := EwList)
        (p := fun e ↦ decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t))
      exact huniq.sublist (hsub.map _)
    -- Step 3: find maximal independent set `S` in `Q` using `greedyMISQ`.
    let misM := greedyMISQ G Et
    TimeM.tick misM.time
    let S := misM.ret
    have hS_spec := greedyMISQ_spec G hD hD1 Et (fun e he ↦ (hvalid e (hEt_sub e he)).1.1) hEt_uniq
    have hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none :=
      fun e he ↦ hvalid e (hEt_sub e (hS_spec.2.2.1 e he))
    have hS_same : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
        (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
          (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret := by
      intro e₁ he₁ e₂ he₂
      have h1 := (List.mem_filter.mp (hS_spec.2.2.1 e₁ he₁)).2
      have h2 := (List.mem_filter.mp (hS_spec.2.2.1 e₂ he₂)).2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1.trans h2.symm
    -- Step 4: trace alternating paths from `S`, build `Q'` via `owner`, and find `I` via
    -- `greedyISQPrime`.
    TimeM.tick (S.length * (D + 2))
    let traceTicks := ∑ k : Fin S.length,
      let ek := S[k.1]'k.2
      let hk_v := hS_valid ek (List.getElem_mem k.2)
      (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
        (fun _ h ↦ nomatch h)).ret.altPathVertices).length
    TimeM.tick traceTicks
    let target := chrobakTarget G hD π S hS_valid
    let isM := greedyISQPrime target
    TimeM.tick isM.time
    let I : List (V × V) := isM.ret.map fun k ↦ S[k.1]'k.2
    -- Step 5: color all edges of `I` sequentially!
    colorIndependentBatch G hD I π
      (chrobakI_valid G hD π S hS_valid)
      (chrobakI_same G hD π S hS_valid hS_same)
      (chrobakI_disj G hD π S hS_valid hS_spec.2.2.2.1)
      (chrobakI_end G hD π S hS_valid hS_spec.2.2.2.1)

/-- **Lemma 11 (Chrobak and Nishizeki)** (`lem:chrobak-nishizeki`, `main.tex:621-625`):
`chrobakNishizekiM` returns a partial `D`-edge-coloring `π'` extending `π.coloredEdges` by a
subset of `EwList` of size at least `|EwList| / (9 * D^5)`, in time at most
`6 * |E(G)| + (15 * D + 21) * |EwList| + 1` (`O(|E(G)| + |E_w| * D)`). -/
theorem chrobakNishizekiM_spec [DecidableEq V] (hD : G.maxDegree ≤ D) (hD1 : 1 ≤ D)
    (π : PartialEdgeColoring G D) (EwList : List (V × V))
    (hvalid : ∀ e ∈ EwList, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none)
    (huniq : (EwList.map fun e ↦ s(e.1, e.2)).Nodup) :
    let res := chrobakNishizekiM G hD hD1 π EwList hvalid huniq
    π.coloredEdges ⊆ res.ret.coloredEdges ∧
    res.ret.coloredEdges \ π.coloredEdges ⊆ (EwList.map fun e ↦ s(e.1, e.2)).toFinset ∧
    EwList.length ≤ 9 * D ^ 5 * (res.ret.coloredEdges \ π.coloredEdges).card ∧
    res.time ≤ 6 * G.edgeFinset.card + (15 * D + 21) * EwList.length + 1 := by
  by_cases hnil : EwList = []
  · subst hnil
    dsimp only
    unfold chrobakNishizekiM
    simp
  · set t := (exists_frequent_altType G hD1 π EwList huniq).choose
    have ht_spec := (exists_frequent_altType G hD1 π EwList huniq).choose_spec
    set Et := EwList.filter fun e ↦ decide ((algorithmicVALTypeM G π e.1 e.2 none).ret = t)
    have hEt_le : Et.length ≤ EwList.length := List.length_filter_le _ _
    have hEt_sub : ∀ e ∈ Et, e ∈ EwList := fun e he ↦ (List.mem_filter.mp he).1
    have hEt_uniq : (Et.map fun e ↦ s(e.1, e.2)).Nodup :=
      huniq.sublist ((List.filter_sublist).map _)
    set S := (greedyMISQ G Et).ret
    have hS_spec := greedyMISQ_spec G hD hD1 Et (fun e he ↦ (hvalid e (hEt_sub e he)).1.1) hEt_uniq
    have hS_valid : ∀ e ∈ S, IsWeakAt G D e.1 e.2 ∧ π.color s(e.1, e.2) = none :=
      fun e he ↦ hvalid e (hEt_sub e (hS_spec.2.2.1 e he))
    have hS_same : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
        (algorithmicVALTypeM G π e₁.1 e₁.2 none).ret =
          (algorithmicVALTypeM G π e₂.1 e₂.2 none).ret := by
      intro e₁ he₁ e₂ he₂
      have h1 := (List.mem_filter.mp (hS_spec.2.2.1 e₁ he₁)).2
      have h2 := (List.mem_filter.mp (hS_spec.2.2.1 e₂ he₂)).2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1.trans h2.symm
    have hS_le : S.length ≤ Et.length := by
      have hEt_nd : Et.Nodup := List.Nodup.of_map _ hEt_uniq
      have hsub_fin : S.toFinset ⊆ Et.toFinset := fun e he ↦
        List.mem_toFinset.mpr (hS_spec.2.2.1 e (List.mem_toFinset.mp he))
      rw [← List.toFinset_card_of_nodup hS_spec.2.1, ← List.toFinset_card_of_nodup hEt_nd]
      exact Finset.card_le_card hsub_fin
    set target := chrobakTarget G hD π S hS_valid
    set I_idx := (greedyISQPrime target).ret
    set I := I_idx.map fun k ↦ S[k.1]'k.2
    have hI_spec := greedyISQPrime_spec target
    have hI_le_S : I.length ≤ S.length := by
      rw [List.length_map]
      exact hI_spec.2.1.length_le_card.trans_eq (Fintype.card_fin S.length)
    have hI_valid := chrobakI_valid G hD π S hS_valid
    have hI_same := chrobakI_same G hD π S hS_valid hS_same
    have hI_disj := chrobakI_disj G hD π S hS_valid hS_spec.2.2.2.1
    have hI_end := chrobakI_end G hD π S hS_valid hS_spec.2.2.2.1
    have hbatch := colorIndependentBatch_spec G hD I π hI_valid hI_same hI_disj hI_end
    have hrun : chrobakNishizekiM G hD hD1 π EwList hvalid huniq =
        (do TimeM.tick (EwList.map fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).time).sum
            TimeM.tick (EwList.length + 1)
            TimeM.tick (greedyMISQ G Et).time
            TimeM.tick (S.length * (D + 2))
            TimeM.tick (∑ k : Fin S.length,
              let ek := S[k.1]'k.2
              let hk_v := hS_valid ek (List.getElem_mem k.2)
              (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
                (fun _ h ↦ nomatch h)).ret.altPathVertices).length)
            TimeM.tick (greedyISQPrime target).time
            colorIndependentBatch G hD I π hI_valid hI_same hI_disj hI_end) := by
      unfold chrobakNishizekiM
      exact dite_eq_right hnil
    have hret_eq : (chrobakNishizekiM G hD hD1 π EwList hvalid huniq).ret =
        (colorIndependentBatch G hD I π hI_valid hI_same hI_disj hI_end).ret := by
      rw [hrun]; simp only [TimeM.ret_bind]
    have htime_eq : (chrobakNishizekiM G hD hD1 π EwList hvalid huniq).time =
        (EwList.map fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).time).sum +
        ((EwList.length + 1) +
        ((greedyMISQ G Et).time +
        (S.length * (D + 2) +
        ((∑ k : Fin S.length,
          let ek := S[k.1]'k.2
          let hk_v := hS_valid ek (List.getElem_mem k.2)
          (pathEdges (algorithmicVALM G hD π hk_v.1 hk_v.2 none
            (fun _ h ↦ nomatch h)).ret.altPathVertices).length) +
        ((greedyISQPrime target).time +
          (colorIndependentBatch G hD I π hI_valid hI_same hI_disj hI_end).time))))) := by
      rw [hrun]; simp only [TimeM.time_bind, TimeM.time_tick]
    -- Show `(I.map fun e ↦ s(e.1, e.2)).Nodup` and disjoint from `π.coloredEdges`.
    have hI_edges_nd : (I.map fun e ↦ s(e.1, e.2)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      simp only [Fin.mk.injEq]
      have ha' : a < I_idx.length := by simpa [I] using ha
      have hb' : b < I_idx.length := by simpa [I] using hb
      have hka_in : S[(I_idx[a]'ha').1]'(I_idx[a]'ha').2 ∈ EwList :=
        hEt_sub _ (hS_spec.2.2.1 _ (List.getElem_mem _))
      have hkb_in : S[(I_idx[b]'hb').1]'(I_idx[b]'hb').2 ∈ EwList :=
        hEt_sub _ (hS_spec.2.2.1 _ (List.getElem_mem _))
      have hsym : s((S[(I_idx[a]'ha').1]'(I_idx[a]'ha').2).1,
          (S[(I_idx[a]'ha').1]'(I_idx[a]'ha').2).2) =
        s((S[(I_idx[b]'hb').1]'(I_idx[b]'hb').2).1,
          (S[(I_idx[b]'hb').1]'(I_idx[b]'hb').2).2) := by
        simpa [I] using heq
      have hpair_eq : S[(I_idx[a]'ha').1]'(I_idx[a]'ha').2 =
          S[(I_idx[b]'hb').1]'(I_idx[b]'hb').2 := by
        rw [List.mem_iff_getElem] at hka_in hkb_in
        obtain ⟨u, hu, hequ⟩ := hka_in
        obtain ⟨v, hv, heqv⟩ := hkb_in
        have hinj_u := List.nodup_iff_injective_getElem.mp huniq
        have huv : u = v := Fin.mk.inj (hinj_u (a₁ := ⟨u, by simpa using hu⟩)
          (a₂ := ⟨v, by simpa using hv⟩) (by simpa [hequ, heqv] using hsym))
        rw [← hequ, ← heqv]; congr 1
      have hidx_eq : I_idx[a]'ha' = I_idx[b]'hb' := by
        have hinj_S := List.nodup_iff_injective_getElem.mp hS_spec.2.1
        exact hinj_S (a₁ := I_idx[a]'ha') (a₂ := I_idx[b]'hb') hpair_eq
      exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hI_spec.2.1
        (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hidx_eq)
    have hI_disj_col : Disjoint π.coloredEdges (I.map fun e ↦ s(e.1, e.2)).toFinset := by
      rw [Finset.disjoint_right]
      intro edge hedge hcol
      rw [List.mem_toFinset, List.mem_map] at hedge
      obtain ⟨e, heI, rfl⟩ := hedge
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp heI
      have hnone := (hvalid _ (hEt_sub _ (hS_spec.2.2.1 _ (List.getElem_mem k.2)))).2
      have his := (π.mem_coloredEdges.mp hcol).2
      simp [hnone] at his
    have hsdiff_eq : (π.coloredEdges ∪ (I.map fun e ↦ s(e.1, e.2)).toFinset) \ π.coloredEdges =
        (I.map fun e ↦ s(e.1, e.2)).toFinset :=
      Finset.union_sdiff_cancel_left hI_disj_col
    have hcard_new : ((I.map fun e ↦ s(e.1, e.2)).toFinset).card = I.length := by
      rw [List.toFinset_card_of_nodup hI_edges_nd, List.length_map]
    -- Bound each time component!
    have htype_sum_le : (EwList.map fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).time).sum ≤
        (4 * D + 3) * EwList.length := by
      have hle_each : ∀ e ∈ EwList, (algorithmicVALTypeM G π e.1 e.2 none).time ≤ 4 * D + 3 :=
        fun e he ↦ algorithmicVALTypeM_time_le G hD (hvalid e he).1 (hvalid e he).2 none
      calc (EwList.map fun e ↦ (algorithmicVALTypeM G π e.1 e.2 none).time).sum
          ≤ (EwList.map fun _ ↦ 4 * D + 3).sum := by
            clear * - hle_each
            induction EwList with
            | nil => simp
            | cons a l ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hle_each a List.mem_cons_self)
                (ih fun x hx ↦ hle_each x (List.mem_cons_of_mem _ hx))
        _ = (4 * D + 3) * EwList.length := by simp [mul_comm]
    have htrace_S_le := sum_pathEdges_le_two_mul_edges G hD π S hS_valid hS_same hS_spec.2.2.2.1
    have htrace_I_le := sum_pathEdges_le_two_mul_edges G hD π I hI_valid hI_same hI_disj
    dsimp only
    rw [hret_eq, htime_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbatch.1]; exact Finset.subset_union_left
    · rw [hbatch.1, hsdiff_eq]
      intro edge hedge
      rw [List.mem_toFinset, List.mem_map] at hedge ⊢
      obtain ⟨e, heI, rfl⟩ := hedge
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp heI
      exact ⟨_, hEt_sub _ (hS_spec.2.2.1 _ (List.getElem_mem k.2)), rfl⟩
    · rw [hbatch.1, hsdiff_eq, hcard_new]
      have h1 : Et.length ≤ S.length * D ^ 3 := hS_spec.2.2.2.2
      have h2 : S.length ≤ 9 * I_idx.length := hI_spec.2.2.2
      have h3 : I.length = I_idx.length := List.length_map _
      have hpow : 9 * D ^ 5 * I.length = (9 * I_idx.length) * D ^ 3 * D ^ 2 := by
        rw [h3]; ring
      rw [hpow]
      calc EwList.length ≤ Et.length * D ^ 2 := ht_spec
        _ ≤ (S.length * D ^ 3) * D ^ 2 := Nat.mul_le_mul_right _ h1
        _ ≤ (9 * I_idx.length * D ^ 3) * D ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    · have h1 := hS_spec.1
      have h2 := hI_spec.1
      have h3 := hbatch.2
      dsimp only at h1 h2 h3 htrace_S_le htrace_I_le ⊢
      nlinarith

end ChrobakNishizekiAlgorithm

end Papers.arxiv_2401_13839
