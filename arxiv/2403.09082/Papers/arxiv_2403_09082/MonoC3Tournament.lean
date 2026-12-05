module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui
   Zhang, "The absence of monochromatic triangle implies various properly colored spanning
   trees", arXiv:2403.09082 (v3), https://arxiv.org/abs/2403.09082, DOI:
   https://doi.org/10.1016/j.disc.2026.115131. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09082.Defs
public import PaperLib.Combinatorics.Digraph.Components

/-!
# Cycle and Path Lemmas for Mono-$C_3$-Free Tournaments

Direct formalization of Section 3 (Part 1) of Ruonan Li, Ruhui Lu, Xueli Su, and Shenggui Zhang,
*"The absence of monochromatic triangle implies various properly colored spanning trees"*
(`arXiv:2403.09082v3`, *Discrete Mathematics*, DOI `10.1016/j.disc.2026.115131`).

## Main declarations

- `lem_d_cycle`: vertex-pancyclicity for lengths `4 ≤ k ≤ Fintype.card V` in strongly connected
  finite mono-$C_3$-free tournaments (`|V| ≥ 4`), proved directly under standard Lean axioms.
- `exists_scc_decomposition_monoC3Free`: reverse topological numbering `D.SCC ≃ Fin (p + 1)` with
  sink component `D_0` and no forward arcs from `D_i` to `D_j` (`i < j`).
- `lem_d_cycle_plus_a`, `lem_d_cycle_plus_b`, `lem_d_cycle_plus_c`, `lem_d_cycle_plus_d`,
  `lem_d_cycle_plus`: structural decomposition of mono-$C_3$-free tournaments into SCCs,
  Hamiltonian cycles and paths, and concentration of size-`2` parts in `D_0`.
- `lem_d_path`: inserting an external vertex `v ∉ P` with an arc `v → P[i]` into a directed
  path `P` while preserving the terminal vertex `P.getLast?`.

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`): Section 3 Part 1
  (`lines 240-265`), and `\label{Lem:D-path}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09082

section MonoC3CycleAndPath

variable {V ι : Type*}

private lemma monoC3_size_le_two {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) :
    ∀ x y z : V, part x = part y → part y = part z → x = y ∨ x = z ∨ y = z :=
  (isMonoC3FreeTournament_iff.mp hD).2.1

private lemma monoC3_disjoint {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) :
    ∀ x y : V, x ≠ y → part x = part y → Disjoint (D.outNeighborSet x) (D.outNeighborSet y) :=
  (isMonoC3FreeTournament_iff.mp hD).2.2

private lemma isDirectedCycle_of_cons_isChain {D : Digraph V} {v : V} {xs : List V}
    (hnd : (v :: xs).Nodup) (hchain : (v :: (xs ++ [v])).IsChain D.Adj) :
    D.IsDirectedCycle (v :: xs) := by
  have hsplit : v :: (xs ++ [v]) = (v :: xs) ++ [v] := rfl
  rw [hsplit] at hchain
  obtain ⟨hc₁, -, hbound⟩ := List.isChain_append.mp hchain
  refine ⟨List.cons_ne_nil v xs, hnd, hc₁, ?_⟩
  exact hbound ((v :: xs).getLast (List.cons_ne_nil v xs))
    (List.getLast?_eq_some_getLast (List.cons_ne_nil v xs)) v rfl

private lemma rotate_cycle_head_eq {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {v : V} (hv : v ∈ C) :
    ∃ xs : List V, (v :: xs).length = C.length ∧ D.IsDirectedCycle (v :: xs) ∧
      (v :: xs).Perm C := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hrotC : D.IsDirectedCycle (C.rotate i) := hC.rotate i
  have hlen : (C.rotate i).length = C.length := List.length_rotate C i
  have hperm : (C.rotate i).Perm C := List.rotate_perm C i
  cases hC' : C.rotate i with
  | nil => exact (hrotC.ne_nil hC').elim
  | cons a xs =>
    have ha : a = C[i] := by
      have h0 : 0 < (C.rotate i).length := hlen ▸ hi.trans_le' (Nat.zero_le _)
      have hget : (C.rotate i)[0]'h0 = C[(0 + i) % C.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C i 0 h0
      have hget' : (C.rotate i)[0]'h0 = a := by simp [hC']
      rw [hget'] at hget
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hi] at hget
      exact hget
    subst ha
    refine ⟨xs, ?_, ?_, ?_⟩
    · rw [← hC', hlen]
    · rwa [← hC']
    · rwa [← hC']

private lemma exists_succ_in_cycle {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    (h2 : 2 ≤ C.length) {z : V} (hz : z ∈ C) : ∃ z' ∈ C, D.Adj z z' := by
  obtain ⟨xs, hlen, hC', hperm⟩ := rotate_cycle_head_eq hC hz
  rcases xs with _ | ⟨z', rest⟩
  · simp at hlen; omega
  · exact ⟨z', hperm.subset (List.mem_cons_of_mem z List.mem_cons_self),
      (List.isChain_cons_cons.mp hC'.isChain).1⟩

private lemma insert_into_chain_monoC3Free {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {w : V} :
    ∀ {a : V} (ys : List V),
      (a :: ys).IsChain D.Adj →
      (∀ u ∈ a :: ys, part u ≠ part w) →
      D.Adj a w →
      (∃ u ∈ ys, ¬ D.Adj u w) →
      ∃ ys' : List V,
        ys'.Perm (w :: ys) ∧ (a :: ys').IsChain D.Adj ∧ ys'.getLast? = ys.getLast?
  | _, [], _, _, _, ⟨_, hu, _⟩ => (List.not_mem_nil hu).elim
  | a, y :: rest, hchain, hpart, haw, ⟨u, hu, hnuw⟩ => by
    obtain ⟨hay, hrest⟩ := List.isChain_cons_cons.mp hchain
    by_cases hyw : D.Adj y w
    · have hu_rest : u ∈ rest := (List.mem_cons.mp hu).resolve_left fun huy ↦ hnuw (huy ▸ hyw)
      obtain ⟨rest', hperm, hchain', hlast⟩ := insert_into_chain_monoC3Free hD rest hrest
        (fun z hz ↦ hpart z (List.mem_cons_of_mem a hz)) hyw ⟨u, hu_rest, hnuw⟩
      have hlast_eq : (y :: rest').getLast? = (y :: rest).getLast? := by
        cases rest' with
        | nil => exact (List.not_mem_nil (hperm.symm.subset List.mem_cons_self)).elim
        | cons r' rs' =>
          cases rest with
          | nil => exact (List.not_mem_nil hu_rest).elim
          | cons r rs =>
            rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
            exact hlast
      exact ⟨y :: rest', (hperm.cons y).trans (List.Perm.swap w y rest),
        List.isChain_cons_cons.mpr ⟨hay, hchain'⟩, hlast_eq⟩
    · have hwy : D.Adj w y :=
        (hD.multipartite.adj_iff_not_adj
          (hpart y (List.mem_cons_of_mem a List.mem_cons_self)).symm).mpr hyw
      exact ⟨w :: y :: rest, .refl _,
        List.isChain_cons_cons.mpr ⟨haw, List.isChain_cons_cons.mpr ⟨hwy, hrest⟩⟩, rfl⟩

private lemma exists_short_base_cycle_monoC3Free [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (hstrong : D.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) (v : V) :
    ∃ C : List V, D.IsDirectedCycle C ∧ 3 ≤ C.length ∧ C.length ≤ 4 ∧ v ∈ C := by
  have hex_ne : ∃ u : V, u ≠ v := by
    by_contra hall; push Not at hall
    have hle1 : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
    omega
  obtain ⟨u, huv_ne⟩ := hex_ne
  obtain ⟨b₀, hb₀_ne, y₀, hy₀_nc, hb₀y₀⟩ :=
    hstrong.exists_adj_mem_notMem (S := ({v} : Set V)ᶜ) ⟨u, huv_ne⟩
      fun hall ↦ (hall ▸ Set.mem_univ v : v ∈ ({v} : Set V)ᶜ) rfl
  obtain rfl : y₀ = v := Classical.not_not.mp hy₀_nc
  let M : Set V := {w | part w = part y₀}
  let S : Set V := M ∪ D.outNeighborSet y₀
  have hb₀_notMem : b₀ ∉ S := by
    rintro (hb₀M | hvb₀)
    · exact hD.multipartite.ne_part_of_adj hb₀y₀ hb₀M
    · exact hD.multipartite.isOriented.not_adj_symm hb₀y₀ hvb₀
  obtain ⟨x, hx_mem, y, hy_notMem, hxy⟩ :=
    hstrong.exists_adj_mem_notMem (S := S) ⟨y₀, .inl rfl⟩
      fun hall ↦ hb₀_notMem (hall ▸ Set.mem_univ b₀)
  have hy_part : part y ≠ part y₀ := fun h ↦ hy_notMem (.inl h)
  have hvy_not : ¬ D.Adj y₀ y := fun h ↦ hy_notMem (.inr h)
  have hyv : D.Adj y y₀ := (hD.multipartite.adj_iff_not_adj hy_part).mpr hvy_not
  have hyv_ne : y ≠ y₀ := hD.multipartite.isLoopless.ne_of_adj hyv
  rcases hx_mem with hxM | hvx
  · have hxv_ne : x ≠ y₀ := by
      rintro rfl
      exact hy_notMem (.inr hxy)
    by_cases h3 : ∃ a ∈ D.outNeighborSet y₀, ∃ w ∉ S, D.Adj a w
    · obtain ⟨a, ha_out, w, hwS, haw⟩ := h3
      have hw_part : part w ≠ part y₀ := fun h ↦ hwS (.inl h)
      have hvw_not : ¬ D.Adj y₀ w := fun h ↦ hwS (.inr h)
      have hwv : D.Adj w y₀ := (hD.multipartite.adj_iff_not_adj hw_part).mpr hvw_not
      have hnd : ([y₀, a, w] : List V).Nodup := List.nodup_cons.mpr
        ⟨by simp [hD.multipartite.isLoopless.ne_of_adj ha_out,
            (hD.multipartite.isLoopless.ne_of_adj hwv).symm],
          List.nodup_cons.mpr
            ⟨by simp [hD.multipartite.isLoopless.ne_of_adj haw], List.nodup_singleton w⟩⟩
      exact ⟨[y₀, a, w], isDirectedCycle_of_cons_isChain hnd (List.isChain_cons_cons.mpr
        ⟨ha_out, List.isChain_cons_cons.mpr ⟨haw, List.isChain_cons_cons.mpr
          ⟨hwv, List.isChain_singleton y₀⟩⟩⟩), by simp, by simp, List.mem_cons_self⟩
    · push Not at h3
      let T : Set V := insert y₀ (D.outNeighborSet y₀)
      have hyT : y ∉ T := by
        rintro (rfl | hvy)
        exacts [hyv_ne rfl, hvy_not hvy]
      obtain ⟨a, haT, b, hbT, hab⟩ :=
        hstrong.exists_adj_mem_notMem (S := T) ⟨y₀, Set.mem_insert y₀ _⟩
          fun hall ↦ hyT (hall ▸ Set.mem_univ y)
      have ha_out : D.Adj y₀ a := haT.resolve_left fun hay₀ ↦ hbT (.inr (hay₀ ▸ hab))
      have hbS : b ∈ S := by
        by_contra hb_notS
        exact h3 a ha_out b hb_notS hab
      have hbM : part b = part y₀ :=
        hbS.resolve_right fun hvb ↦ hbT (.inr hvb)
      have hbv_ne : b ≠ y₀ := fun heq ↦ hbT (heq ▸ Set.mem_insert y₀ _)
      have hbx : b = x := by
        rcases monoC3_size_le_two hD b y₀ x hbM hxM.symm with rfl | rfl | rfl
        · exact (hbv_ne rfl).elim
        · rfl
        · exact (hxv_ne rfl).elim
      subst b
      have hay_ne : a ≠ y := fun heq ↦ hy_notMem (.inr (heq ▸ ha_out))
      have hnd : ([y₀, a, x, y] : List V).Nodup := List.nodup_cons.mpr
        ⟨by simp [hD.multipartite.isLoopless.ne_of_adj ha_out, hxv_ne.symm, hyv_ne.symm],
          List.nodup_cons.mpr
            ⟨by simp [hD.multipartite.isLoopless.ne_of_adj hab, hay_ne],
              List.nodup_cons.mpr
                ⟨by simp [hD.multipartite.isLoopless.ne_of_adj hxy], List.nodup_singleton y⟩⟩⟩
      exact ⟨[y₀, a, x, y], isDirectedCycle_of_cons_isChain hnd (List.isChain_cons_cons.mpr
        ⟨ha_out, List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr
          ⟨hxy, List.isChain_cons_cons.mpr ⟨hyv, List.isChain_singleton y₀⟩⟩⟩⟩),
        by simp, by simp, List.mem_cons_self⟩
  · have hnd : ([y₀, x, y] : List V).Nodup := List.nodup_cons.mpr
      ⟨by simp [hD.multipartite.isLoopless.ne_of_adj hvx, hyv_ne.symm],
        List.nodup_cons.mpr
          ⟨by simp [hD.multipartite.isLoopless.ne_of_adj hxy], List.nodup_singleton y⟩⟩
    exact ⟨[y₀, x, y], isDirectedCycle_of_cons_isChain hnd (List.isChain_cons_cons.mpr
      ⟨hvx, List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr
        ⟨hyv, List.isChain_singleton y₀⟩⟩⟩), by simp, by simp, List.mem_cons_self⟩

private lemma extend_cycle_monoC3Free [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (hstrong : D.IsStronglyConnected)
    {C : List V} (hC : D.IsDirectedCycle C) (hk3 : 3 ≤ C.length)
    (hlt : C.length < Fintype.card V) {v : V} (hv : v ∈ C) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length + 1 ∧ v ∈ C' := by
  classical
  let U : Set V := {u | u ∈ C}
  have hex_out : ∃ w₀ : V, w₀ ∉ U := by
    by_contra hall; push Not at hall
    have hle : Fintype.card V ≤ C.length := by
      rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hC.nodup]
      exact Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hall x)
    omega
  obtain ⟨w₀, hw₀⟩ := hex_out
  by_cases hmixed : ∃ w ∉ U, (∃ u ∈ U, D.Adj u w) ∧ (∃ u' ∈ U, D.Adj w u')
  · obtain ⟨w, hwU, ⟨u, huU, huw⟩, ⟨u', hu'U, hwu'⟩⟩ := hmixed
    have hnu'w : ¬ D.Adj u' w := hD.multipartite.isOriented.not_adj_symm hwu'
    by_cases hmate : ∃ z₀ ∈ U, part z₀ = part w
    · obtain ⟨z₀, hz₀U, hpart_z₀⟩ := hmate
      have hz₀_ne_w : z₀ ≠ w := fun heq ↦ hwU (heq ▸ hz₀U)
      obtain ⟨xs, hlen, hC_rot, hperm⟩ := rotate_cycle_head_eq hC hz₀U
      rcases xs with _ | ⟨z₁, rest⟩
      · simp at hlen; omega
      have hchain_rot : (z₀ :: z₁ :: rest).IsChain D.Adj := hC_rot.isChain
      obtain ⟨hz₀₁, hchain_tail⟩ := List.isChain_cons_cons.mp hchain_rot
      have hz₁w : D.Adj z₁ w := hD.in_of_adj_of_mate hz₀_ne_w hpart_z₀ hz₀₁
      have hpart_tail : ∀ z ∈ z₁ :: rest, part z ≠ part w := by
        intro z hz_mem hpart_z
        have hzU : z ∈ U := hperm.subset (List.mem_cons_of_mem z₀ hz_mem)
        have hz_ne_w : z ≠ w := fun heq ↦ hwU (heq ▸ hzU)
        have hz_ne_z₀ : z ≠ z₀ := fun hz_eq ↦
          (List.nodup_cons.mp hC_rot.nodup).1 (hz_eq ▸ hz_mem)
        rcases monoC3_size_le_two hD z z₀ w (hpart_z.trans hpart_z₀.symm) hpart_z₀ with
          rfl | rfl | rfl
        exacts [hz_ne_z₀ rfl, hz_ne_w rfl, hz₀_ne_w rfl]
      have hu'_tail : u' ∈ rest := by
        have hu'_rot : u' ∈ z₀ :: z₁ :: rest := hperm.symm.subset hu'U
        have hu'_ne_z₀ : u' ≠ z₀ := fun heq ↦
          (hD.multipartite.ne_part_of_adj hwu') (hpart_z₀.symm.trans (congrArg part heq).symm)
        have hu'_ne_z₁ : u' ≠ z₁ := fun heq ↦ hnu'w (heq ▸ hz₁w)
        exact ((List.mem_cons.mp hu'_rot).resolve_left hu'_ne_z₀ |>
          List.mem_cons.mp).resolve_left hu'_ne_z₁
      obtain ⟨rest', hperm_r, hchain_r, hlast_r⟩ :=
        insert_into_chain_monoC3Free hD rest hchain_tail hpart_tail hz₁w ⟨u', hu'_tail, hnu'w⟩
      let C' : List V := z₀ :: z₁ :: rest'
      have hC'perm : C'.Perm (w :: z₀ :: z₁ :: rest) :=
        ((hperm_r.cons z₁).cons z₀).trans
          (((List.Perm.swap w z₁ rest).cons z₀).trans
            (List.Perm.swap w z₀ (z₁ :: rest)))
      have hC'nd : C'.Nodup :=
        hC'perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h ↦ hwU (hperm.subset h), hC_rot.nodup⟩)
      have hC'ne : C' ≠ [] := List.cons_ne_nil z₀ _
      have hC'close : D.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
        have hlast_eq : C'.getLast hC'ne = (z₀ :: z₁ :: rest).getLast hC_rot.ne_nil := by
          rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, ← List.getLast?_eq_some_getLast]
          change (z₀ :: z₁ :: rest').getLast? = (z₀ :: z₁ :: rest).getLast?
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
          cases rest' with
          | nil => exact (List.not_mem_nil (hperm_r.symm.subset List.mem_cons_self)).elim
          | cons a as =>
            cases rest with
            | nil => exact (List.not_mem_nil hu'_tail).elim
            | cons b bs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact hlast_r
        rw [hlast_eq]
        exact hC_rot.adj_getLast_head
      refine ⟨C', ⟨hC'ne, hC'nd, List.isChain_cons_cons.mpr ⟨hz₀₁, hchain_r⟩, hC'close⟩, ?_, ?_⟩
      · rw [hC'perm.length_eq, List.length_cons, hlen]
      · exact hC'perm.symm.subset (List.mem_cons_of_mem w (hperm.symm.subset hv))
    · push Not at hmate
      obtain ⟨xs, hlen, hC_rot, hperm⟩ := rotate_cycle_head_eq hC huU
      have hchain_ext : (u :: (xs ++ [u])).IsChain D.Adj := by
        rw [← List.cons_append, List.isChain_append]
        refine ⟨hC_rot.isChain, List.isChain_singleton u, fun a ha b hb ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast hC_rot.ne_nil] at ha
        injection ha with ha_eq
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha_eq, ← hb]
        exact hC_rot.adj_getLast_head
      have hpart_all : ∀ z ∈ u :: (xs ++ [u]), part z ≠ part w := by
        intro z hz
        have hzU : z ∈ U := by
          rcases List.mem_cons.mp hz with rfl | hzx
          · exact huU
          · rcases List.mem_append.mp hzx with h1 | h2
            · exact hperm.subset (List.mem_cons_of_mem u h1)
            · rw [List.mem_singleton.mp h2]; exact huU
        exact hmate z hzU
      have hu'_mem : u' ∈ xs ++ [u] := by
        have hu'_rot : u' ∈ u :: xs := hperm.symm.subset hu'U
        have hu'_ne : u' ≠ u := fun heq ↦ hnu'w (heq ▸ huw)
        exact List.mem_append_left [u] ((List.mem_cons.mp hu'_rot).resolve_left hu'_ne)
      obtain ⟨ys', hperm_y, hchain_y, hlast_y⟩ :=
        insert_into_chain_monoC3Free hD (xs ++ [u]) hchain_ext hpart_all huw ⟨u', hu'_mem, hnu'w⟩
      have hys'_ne : ys' ≠ [] := fun hnil ↦
        List.not_mem_nil (hnil ▸ hperm_y.symm.subset List.mem_cons_self)
      have hys'_last : ys'.getLast hys'_ne = u := by
        rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, hlast_y]
        exact List.getLast?_concat
      let xs' : List V := ys'.dropLast
      have hys'_eq : xs' ++ [u] = ys' := by
        rw [← hys'_last]; exact List.dropLast_append_getLast hys'_ne
      have hxs'_perm : xs'.Perm (w :: xs) := by
        have h1 : (xs' ++ [u]).Perm ((w :: xs) ++ [u]) := hys'_eq ▸ hperm_y
        exact (List.perm_append_right_iff [u]).mp h1
      have hC'perm : (u :: xs').Perm (w :: u :: xs) :=
        (hxs'_perm.cons u).trans (List.Perm.swap w u xs)
      have hC'nd : (u :: xs').Nodup :=
        hC'perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h ↦ hwU (hperm.subset h), hC_rot.nodup⟩)
      have hchain_y' : (u :: (xs' ++ [u])).IsChain D.Adj := by rwa [hys'_eq]
      refine ⟨u :: xs', isDirectedCycle_of_cons_isChain hC'nd hchain_y', ?_, ?_⟩
      · rw [hC'perm.length_eq, List.length_cons, hlen]
      · exact hC'perm.symm.subset (List.mem_cons_of_mem w (hperm.symm.subset hv))
  · have hdich : ∀ w ∉ U, (∀ u ∈ U, D.Adj w u) ∨
        ((∀ u ∈ U, part u ≠ part w → D.Adj u w) ∧ (∀ u ∈ U, ¬ D.Adj w u)) := by
      intro w hwU
      by_cases hex_in : ∃ u ∈ U, D.Adj u w
      · have hno : ∀ u' ∈ U, ¬ D.Adj w u' := fun u' hu'U hwu' ↦
          hmixed ⟨w, hwU, hex_in, ⟨u', hu'U, hwu'⟩⟩
        exact .inr ⟨fun u' hu'U hne ↦ (hD.multipartite.adj_iff_not_adj hne).mpr (hno u' hu'U), hno⟩
      · push Not at hex_in
        have hno_mate : ∀ z ∈ U, part z ≠ part w := by
          intro z hzU hpart_z
          have hz_ne_w : z ≠ w := fun heq ↦ hwU (heq ▸ hzU)
          obtain ⟨z', hz'U, hzz'⟩ := exists_succ_in_cycle hC (by omega) hzU
          exact hex_in z' hz'U (hD.in_of_adj_of_mate hz_ne_w hpart_z hzz')
        exact .inl fun u huU ↦
          (hD.multipartite.adj_iff_not_adj (hno_mate u huU).symm).mpr (hex_in u huU)
    let Win : Set V := {w | w ∉ U ∧ ∀ u ∈ U, D.Adj w u}
    let Wout : Set V :=
      {w | w ∉ U ∧ (∀ u ∈ U, part u ≠ part w → D.Adj u w) ∧ (∀ u ∈ U, ¬ D.Adj w u)}
    obtain ⟨u₁, hu₁U, y₀, hy₀U, hu₁y₀⟩ :=
      hstrong.exists_adj_mem_notMem (S := U) ⟨v, hv⟩ fun hall ↦ hw₀ (hall ▸ Set.mem_univ w₀)
    have hy₀_out : y₀ ∈ Wout := ⟨hy₀U, (hdich y₀ hy₀U).resolve_left fun h ↦
      hD.multipartite.isOriented.not_adj_symm hu₁y₀ (h u₁ hu₁U)⟩
    obtain ⟨x₀, hx₀U, u₂, hu₂_nc, hx₀u₂⟩ :=
      hstrong.exists_adj_mem_notMem (S := Uᶜ) ⟨w₀, hw₀⟩
        fun hall ↦ (hall ▸ Set.mem_univ v : v ∈ Uᶜ) hv
    have hx₀_in : x₀ ∈ Win := ⟨hx₀U, (hdich x₀ hx₀U).resolve_right fun h ↦
      h.2 u₂ (Classical.not_not.mp hu₂_nc) hx₀u₂⟩
    have hy₀_not_in : y₀ ∈ Winᶜ := fun hy_in ↦ hy₀_out.2.2 v hv (hy_in.2 v hv)
    obtain ⟨y, hy_not_in, x, hx_not_compl, hyx⟩ :=
      hstrong.exists_adj_mem_notMem (S := Winᶜ) ⟨y₀, hy₀_not_in⟩
        fun hall ↦ (hall ▸ Set.mem_univ x₀ : x₀ ∈ Winᶜ) hx₀_in
    have hx_in : x ∈ Win := Classical.not_not.mp hx_not_compl
    have hy_not_U : y ∉ U := fun hyU ↦ hD.multipartite.isOriented.not_adj_symm hyx (hx_in.2 y hyU)
    have hy_out : y ∈ Wout :=
      ⟨hy_not_U, (hdich y hy_not_U).resolve_left fun h ↦ hy_not_in ⟨hy_not_U, h⟩⟩
    obtain ⟨xs, hlen, hC_rot, hperm⟩ := rotate_cycle_head_eq hC hv
    rcases xs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    have hU_eq : ∀ z, z ∈ v :: c₁ :: c₂ :: rest ↔ z ∈ U := fun z ↦ hperm.mem_iff
    have hvU : v ∈ U := (hU_eq v).mp List.mem_cons_self
    have hc₁U : c₁ ∈ U := (hU_eq c₁).mp (List.mem_cons_of_mem v List.mem_cons_self)
    have hc₂U : c₂ ∈ U := (hU_eq c₂).mp (List.mem_cons_of_mem v (List.mem_cons_of_mem c₁
      List.mem_cons_self))
    have hsub_nd : (v :: c₂ :: rest).Nodup :=
      hC_rot.nodup.sublist (List.cons_sublist_cons.mpr (List.sublist_cons_self c₁ (c₂ :: rest)))
    have hrest_U : ∀ z ∈ rest, z ∈ U := fun z hz ↦
      (hU_eq z).mp (List.mem_cons_of_mem v (List.mem_cons_of_mem c₁ (List.mem_cons_of_mem c₂ hz)))
    by_cases hvy_part : part v ≠ part y
    · let C' : List V := v :: y :: x :: c₂ :: rest
      have hc₂_rest_U : ∀ z ∈ c₂ :: rest, z ∈ U := fun z hz ↦
        (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hc₂U) (hrest_U z)
      have hC'nd : C'.Nodup := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, fun hx_mem ↦ hx_in.1 (hc₂_rest_U x hx_mem), (List.nodup_cons.mp hsub_nd).2⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hy_out.1 hvU
          · rcases List.mem_cons.mp hmem' with rfl | hmem''
            exacts [hx_in.1 hvU, (List.nodup_cons.mp hsub_nd).1 hmem'']
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          exacts [hD.multipartite.isLoopless.not_adj_self y hyx, hy_out.1 (hc₂_rest_U y hmem')]
      have hchain_tail : (c₂ :: rest).IsChain D.Adj :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC_rot.isChain).2).2
      have hC'chain : C'.IsChain D.Adj :=
        List.isChain_cons_cons.mpr ⟨hy_out.2.1 v hvU hvy_part, List.isChain_cons_cons.mpr ⟨hyx,
          List.isChain_cons_cons.mpr ⟨hx_in.2 c₂ hc₂U, hchain_tail⟩⟩⟩
      have hC'ne : C' ≠ [] := List.cons_ne_nil v _
      have hC'close : D.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
        have hlast_eq : C'.getLast hC'ne = (v :: c₁ :: c₂ :: rest).getLast hC_rot.ne_nil := by
          rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, ← List.getLast?_eq_some_getLast]
          change (v :: y :: x :: c₂ :: rest).getLast? = (v :: c₁ :: c₂ :: rest).getLast?
          simp only [List.getLast?_cons_cons]
        rw [hlast_eq]
        exact hC_rot.adj_getLast_head
      exact ⟨C', ⟨hC'ne, hC'nd, hC'chain, hC'close⟩, by simp [C', ← hlen], List.mem_cons_self⟩
    · have hvy_eq : part v = part y := Classical.not_not.mp hvy_part
      have hc₁y_part : part c₁ ≠ part y := by
        intro heq
        have hc₁_ne_v : c₁ ≠ v := fun h ↦
          (List.nodup_cons.mp hC_rot.nodup).1 (h ▸ List.mem_cons_self)
        have hc₁_ne_y : c₁ ≠ y := fun h ↦ hy_out.1 (h ▸ hc₁U)
        have hv_ne_y : v ≠ y := fun h ↦ hy_out.1 (h ▸ hvU)
        rcases monoC3_size_le_two hD c₁ v y (heq.trans hvy_eq.symm) hvy_eq with rfl | rfl | rfl
        exacts [hc₁_ne_v rfl, hc₁_ne_y rfl, hv_ne_y rfl]
      let C' : List V := v :: c₁ :: y :: x :: rest
      have hvc₁_rest_nd : (v :: c₁ :: rest).Nodup :=
        hC_rot.nodup.sublist (List.cons_sublist_cons.mpr (List.cons_sublist_cons.mpr
          (List.sublist_cons_self c₂ rest)))
      have hC'nd : C'.Nodup := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ?_, fun hx_mem ↦ hx_in.1 (hrest_U x hx_mem),
          (List.nodup_cons.mp (List.nodup_cons.mp hvc₁_rest_nd).2).2⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact (List.nodup_cons.mp hvc₁_rest_nd).1 List.mem_cons_self
          · rcases List.mem_cons.mp hmem' with rfl | hmem''
            · exact hy_out.1 hvU
            · rcases List.mem_cons.mp hmem'' with rfl | hmem'''
              exacts [hx_in.1 hvU,
                (List.nodup_cons.mp hvc₁_rest_nd).1 (List.mem_cons_of_mem c₁ hmem''')]
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hy_out.1 hc₁U
          · rcases List.mem_cons.mp hmem' with rfl | hmem''
            exacts [hx_in.1 hc₁U,
              (List.nodup_cons.mp (List.nodup_cons.mp hvc₁_rest_nd).2).1 hmem'']
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          exacts [hD.multipartite.isLoopless.not_adj_self y hyx, hy_out.1 (hrest_U y hmem')]
      obtain ⟨hvc₁, hc₁_tail⟩ := List.isChain_cons_cons.mp hC_rot.isChain
      obtain ⟨-, hc₂_tail⟩ := List.isChain_cons_cons.mp hc₁_tail
      have hchain_rest : rest.IsChain D.Adj := hc₂_tail.tail
      have hC'ne : C' ≠ [] := List.cons_ne_nil v _
      cases rest with
      | nil =>
        have hC'chain : C'.IsChain D.Adj := List.isChain_cons_cons.mpr ⟨hvc₁,
          List.isChain_cons_cons.mpr ⟨hy_out.2.1 c₁ hc₁U hc₁y_part,
            List.isChain_cons_cons.mpr ⟨hyx, List.isChain_singleton x⟩⟩⟩
        have hC'close : D.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
          change D.Adj x v
          exact hx_in.2 v hvU
        exact ⟨C', ⟨hC'ne, hC'nd, hC'chain, hC'close⟩, by simp [C', ← hlen], List.mem_cons_self⟩
      | cons c₃ rest' =>
        have hc₃U : c₃ ∈ U := hrest_U c₃ List.mem_cons_self
        have hC'chain : C'.IsChain D.Adj := List.isChain_cons_cons.mpr ⟨hvc₁,
          List.isChain_cons_cons.mpr ⟨hy_out.2.1 c₁ hc₁U hc₁y_part,
            List.isChain_cons_cons.mpr ⟨hyx, List.isChain_cons_cons.mpr
              ⟨hx_in.2 c₃ hc₃U, hchain_rest⟩⟩⟩⟩
        have hC'close : D.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
          have hlast_eq : C'.getLast hC'ne =
              (v :: c₁ :: c₂ :: c₃ :: rest').getLast hC_rot.ne_nil := by
            rw [← Option.some_inj, ← List.getLast?_eq_some_getLast,
              ← List.getLast?_eq_some_getLast]
            change (v :: c₁ :: y :: x :: c₃ :: rest').getLast? =
              (v :: c₁ :: c₂ :: c₃ :: rest').getLast?
            simp only [List.getLast?_cons_cons]
          rw [hlast_eq]
          exact hC_rot.adj_getLast_head
        exact ⟨C', ⟨hC'ne, hC'nd, hC'chain, hC'close⟩, by simp [C', ← hlen], List.mem_cons_self⟩

/-- **Lemma**: in a strongly connected finite mono-$C_3$-free tournament
`D` on at least `4` vertices, every vertex `v` belongs to a directed cycle of every length `k`
with `4 ≤ k ≤ Fintype.card V`. -/
theorem lem_d_cycle [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (hstrong : D.IsStronglyConnected)
    (hcard : 4 ≤ Fintype.card V) (v : V) {k : ℕ} (hk4 : 4 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = k ∧ v ∈ C := by
  have hstep : ∀ d : ℕ, (∃ C : List V, D.IsDirectedCycle C ∧ C.length + d = k ∧ 3 ≤ C.length ∧
      v ∈ C) → ∃ C : List V, D.IsDirectedCycle C ∧ C.length = k ∧ v ∈ C := by
    intro d
    induction d with
    | zero => rintro ⟨C, hC, hlen, -, hv⟩; exact ⟨C, hC, hlen, hv⟩
    | succ d ih =>
      rintro ⟨C, hC, hlen, hk3, hv⟩
      obtain ⟨C', hC', hlen', hv'⟩ :=
        extend_cycle_monoC3Free hD hstrong hC hk3 (by omega) hv
      exact ih ⟨C', hC', by omega, by omega, hv'⟩
  obtain ⟨C₀, hC₀, hk3, hk4', hv₀⟩ :=
    exists_short_base_cycle_monoC3Free hD hstrong (by omega) v
  exact hstep (k - C₀.length) ⟨C₀, hC₀, by omega, hk3, hv₀⟩

/-- Reverse topological SCC decomposition for finite mono-$C_3$-free tournaments: there exist
`p : ℕ` and an equivalence `e : D.SCC ≃ Fin (p + 1)` such that no arc goes from `D_i` to `D_j`
for `i < j` (equivalently, `D_j` beats or shares a part with `D_i`) and `D_0` is a sink SCC. -/
theorem exists_scc_decomposition_monoC3Free [Finite V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) :
    ∃ (p : ℕ) (e : D.SCC ≃ Fin (p + 1)),
      (∀ ⦃i j : Fin (p + 1)⦄, i < j →
        ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier →
          ¬ D.Adj u v) ∧
      (∀ ⦃i j : Fin (p + 1)⦄, i < j →
        ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier →
          D.Adj v u ∨ part u = part v) ∧
      (e.symm 0).IsSink := by
  obtain ⟨v₀⟩ := hD.multipartite.nonempty
  have : Nonempty D.SCC := ⟨D.toSCC v₀⟩
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  have hpos : 0 < Nat.card D.SCC := Nat.card_pos
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨e₀, -, -, hle⟩ := D.exists_scc_equiv_fin_anti
  let e : D.SCC ≃ Fin (p + 1) := e₀.trans (finCongr hp)
  have hno : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier → ¬ D.Adj u v := by
    intro i j hij u hu v hv hadj
    have hle_scc : D.toSCC u ≤ D.toSCC v := Digraph.toSCC_le_of_adj hadj
    rw [Digraph.SCC.mem_carrier.mp hu, Digraph.SCC.mem_carrier.mp hv] at hle_scc
    have hle_e₀ : e₀ (e.symm j) ≤ e₀ (e.symm i) := hle hle_scc
    have hle_e : j ≤ i := by
      have : (finCongr hp) (e₀ (e.symm j)) ≤ (finCongr hp) (e₀ (e.symm i)) :=
        Fin.le_def.mpr hle_e₀
      simpa [e] using this
    exact not_le_of_gt hij hle_e
  have hdich : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier →
        D.Adj v u ∨ part u = part v := by
    intro i j hij u hu v hv
    by_cases hpart : part u = part v
    · exact .inr hpart
    · exact .inl ((hD.multipartite.adj_iff_not_adj (Ne.symm hpart)).mpr (hno hij hu hv))
  have hsink : (e.symm 0).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu v huv
    let j : Fin (p + 1) := e (D.toSCC v)
    by_cases hj : j = 0
    · rw [Digraph.SCC.mem_carrier]
      exact e.injective (hj.trans (e.apply_symm_apply 0).symm)
    · have h0j : (0 : Fin (p + 1)) < j := Fin.pos_of_ne_zero hj
      exact (hno h0j hu (by simp [j]) huv).elim
  exact ⟨p, e, hno, hdich, hsink⟩

private lemma isStronglyConnected_of_scc_equiv_fin_one {D : Digraph V}
    (e : D.SCC ≃ Fin 1) : D.IsStronglyConnected := by
  intro u v
  exact (Digraph.toSCC_eq_iff.mp (e.injective (Subsingleton.elim _ _))).1

private lemma isSink_zero_of_scc_ord {D : Digraph V} {p : ℕ} (e : D.SCC ≃ Fin (p + 1))
    (hord : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier → ¬ D.Adj u v) :
    (e.symm 0).IsSink := by
  rw [Digraph.SCC.isSink_iff_forall_adj]
  intro u hu v huv
  let j : Fin (p + 1) := e (D.toSCC v)
  by_cases hj : j = 0
  · rw [Digraph.SCC.mem_carrier]
    exact e.injective (hj.trans (e.apply_symm_apply 0).symm)
  · exact (hord (Fin.pos_of_ne_zero hj) hu (by simp [j]) huv).elim

private lemma tournament_and_between_of_size_two_in_sink {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {p : ℕ} (e : D.SCC ≃ Fin (p + 1))
    (hord : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier → ¬ D.Adj u v)
    (hsink2 : ∀ ⦃x y : V⦄, x ≠ y → part x = part y →
      x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier) :
    (D.induce {v : V | v ∉ (e.symm 0).carrier}).IsTournament ∧
      (∀ ⦃i j : Fin (p + 1)⦄, i < j →
        ∀ ⦃x : V⦄, x ∈ (e.symm j).carrier → ∀ ⦃y : V⦄, y ∈ (e.symm i).carrier → D.Adj x y) := by
  refine ⟨?_, ?_⟩
  · rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hD.multipartite.isLoopless.induce _, fun u v huv ↦ ?_⟩
    have huv_ne : u.1 ≠ v.1 := fun heq ↦ huv (Subtype.ext heq)
    have hpart_ne : part u.1 ≠ part v.1 := fun hpart ↦ u.2 (hsink2 huv_ne hpart).1
    simp only [Digraph.induce_adj]
    exact hD.multipartite.adj_iff_not_adj hpart_ne
  · intro i j hij x hx y hy
    have hne : x ≠ y := by
      intro heq
      subst heq
      exact hij.ne ((Digraph.SCC.mem_carrier.mp hy).symm.trans (Digraph.SCC.mem_carrier.mp hx)
        |> e.symm.injective)
    have hx_not0 : x ∉ (e.symm 0).carrier := by
      intro hx0
      have hj0 : j = 0 := e.symm.injective
        ((Digraph.SCC.mem_carrier.mp hx).symm.trans (Digraph.SCC.mem_carrier.mp hx0))
      have : (0 : Fin (p + 1)) ≤ i := Fin.zero_le i
      exact not_le_of_gt hij (hj0 ▸ this)
    have hpart_ne : part x ≠ part y := fun hpart ↦ hx_not0 (hsink2 hne hpart).1
    exact (hD.multipartite.adj_iff_not_adj hpart_ne).mpr (hord hij hy hx)

/-- **Lemma (`\label{Lem:D-cycle+}` (a))**: every strongly connected finite mono-$C_3$-free
tournament on at least `3` vertices contains a directed Hamiltonian cycle. -/
theorem lem_d_cycle_plus_a [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (hcard : 3 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = Fintype.card V := by
  classical
  rcases Nat.eq_or_lt_of_le hcard with h3 | h4
  · obtain ⟨v₀⟩ := hD.multipartite.nonempty
    have hs_ne : ({v₀} : Set V) ≠ Set.univ := by
      intro hall
      have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
        have ha : a ∈ ({v₀} : Set V) := hall ▸ Set.mem_univ a
        have hb : b ∈ ({v₀} : Set V) := hall ▸ Set.mem_univ b
        exact ha.trans hb.symm
      omega
    obtain ⟨a, ha, v₁, hv₁_not, hv₀₁⟩ :=
      hstrong.exists_adj_mem_notMem (S := ({v₀} : Set V)) ⟨v₀, rfl⟩ hs_ne
    have ha_eq : a = v₀ := ha
    subst a
    have hv₁_ne : v₁ ≠ v₀ := hv₁_not
    obtain ⟨v₂, hv₂_not, b, hb_nc, hv₂b⟩ :=
      hstrong.exists_adj_mem_notMem (S := ({v₀} : Set V)ᶜ) ⟨v₁, hv₁_ne⟩
        fun hall ↦ (hall ▸ Set.mem_univ v₀ : v₀ ∈ ({v₀} : Set V)ᶜ) rfl
    have hb_eq : b = v₀ := Classical.not_not.mp hb_nc
    subst b
    have hv₂_ne0 : v₂ ≠ v₀ := hv₂_not
    have hv₂_ne1 : v₂ ≠ v₁ := fun heq ↦
      hD.multipartite.isOriented.not_adj_symm hv₀₁ (heq ▸ hv₂b)
    have hnd : ([v₀, v₁, v₂] : List V).Nodup := List.nodup_cons.mpr
      ⟨by simp [hv₁_ne.symm, hv₂_ne0.symm], List.nodup_cons.mpr
        ⟨by simp [hv₂_ne1.symm], List.nodup_singleton v₂⟩⟩
    have hfin_univ : ([v₀, v₁, v₂] : List V).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hnd).trans (by simp [h3]))
    have hpair_ne : ({v₀, v₁} : Set V) ≠ Set.univ := fun hall ↦ by
      have hv₂_in : v₂ ∈ ({v₀, v₁} : Set V) := hall ▸ Set.mem_univ v₂
      rcases hv₂_in with h | h
      exacts [hv₂_ne0 h, hv₂_ne1 h]
    obtain ⟨x, hx_mem, y, hy_not, hxy⟩ :=
      hstrong.exists_adj_mem_notMem (S := ({v₀, v₁} : Set V)) ⟨v₀, .inl rfl⟩ hpair_ne
    have hy_eq : y = v₂ := by
      have hy_in : y ∈ ([v₀, v₁, v₂] : List V) := by
        rw [← List.mem_toFinset, hfin_univ]; exact Finset.mem_univ y
      rcases List.mem_cons.mp hy_in with rfl | hy'
      · exact (hy_not (.inl rfl)).elim
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact (hy_not (.inr rfl)).elim
        · exact List.mem_singleton.mp hy''
    subst y
    have hx_eq : x = v₁ := by
      rcases hx_mem with rfl | rfl
      · exact (hD.multipartite.isOriented.not_adj_symm hxy hv₂b).elim
      · rfl
    subst x
    exact ⟨[v₀, v₁, v₂], isDirectedCycle_of_cons_isChain hnd (List.isChain_cons_cons.mpr
      ⟨hv₀₁, List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr
        ⟨hv₂b, List.isChain_singleton v₀⟩⟩⟩), by simp [h3]⟩
  · obtain ⟨v⟩ := hD.multipartite.nonempty
    obtain ⟨C, hC, hlen, -⟩ := lem_d_cycle hD hstrong (by omega) v (by omega) le_rfl
    exact ⟨C, hC, hlen⟩

/-- **Lemma (`\label{Lem:D-cycle+}` (b))**: if a finite mono-$C_3$-free tournament `D` has at
least two SCCs (`1 ≤ p`) and `1 ≤ D.outDegree v` for all `v`, then every partite set of size `2`
lies in the sink component `D_0`, `D - D_0` is a tournament, and `D_j → D_i` for `i < j`. -/
theorem lem_d_cycle_plus_b [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {p : ℕ} (e : D.SCC ≃ Fin (p + 1))
    (hord : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier → ¬ D.Adj u v)
    (_hp : 1 ≤ p) (hout : ∀ v : V, 1 ≤ D.outDegree v) :
    (∀ ⦃x y : V⦄, x ≠ y → part x = part y →
      x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier) ∧
    (D.induce {v : V | v ∉ (e.symm 0).carrier}).IsTournament ∧
    (∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃x : V⦄, x ∈ (e.symm j).carrier → ∀ ⦃y : V⦄, y ∈ (e.symm i).carrier → D.Adj x y) := by
  have hsink := isSink_zero_of_scc_ord e hord
  have hno_from0 : ∀ ⦃z w : V⦄, z ∈ (e.symm 0).carrier → w ∉ (e.symm 0).carrier →
      ¬ D.Adj z w := fun z w hz hw hzw ↦ hw (hsink.mem_carrier_of_adj hz hzw)
  have hsink2 : ∀ ⦃x y : V⦄, x ≠ y → part x = part y →
      x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier := by
    intro x y hxy hpart
    by_cases hx0 : x ∈ (e.symm 0).carrier
    · refine ⟨hx0, ?_⟩
      by_contra hy0
      obtain ⟨z, hxz⟩ := Digraph.outDegree_pos_iff.mp (hout x)
      have hz0 : z ∈ (e.symm 0).carrier := hsink.mem_carrier_of_adj hx0 hxz
      have hpart_zy : part z ≠ part y := hpart ▸ (hD.multipartite.ne_part_of_adj hxz).symm
      have hyz : D.Adj y z :=
        (hD.multipartite.adj_iff_not_adj hpart_zy.symm).mpr (hno_from0 hz0 hy0)
      exact (Set.disjoint_left.mp (monoC3_disjoint hD x y hxy hpart)) hxz hyz
    · by_cases hy0 : y ∈ (e.symm 0).carrier
      · obtain ⟨z, hyz⟩ := Digraph.outDegree_pos_iff.mp (hout y)
        have hz0 : z ∈ (e.symm 0).carrier := hsink.mem_carrier_of_adj hy0 hyz
        have hpart_zx : part z ≠ part x := hpart.symm ▸ (hD.multipartite.ne_part_of_adj hyz).symm
        have hxz : D.Adj x z :=
          (hD.multipartite.adj_iff_not_adj hpart_zx.symm).mpr (hno_from0 hz0 hx0)
        exact ((Set.disjoint_left.mp (monoC3_disjoint hD x y hxy hpart)) hxz hyz).elim
      · obtain ⟨z, hz0⟩ := (e.symm 0).carrier_nonempty
        have hz_ne_x : z ≠ x := fun h ↦ hx0 (h ▸ hz0)
        have hz_ne_y : z ≠ y := fun h ↦ hy0 (h ▸ hz0)
        have hpart_zx : part z ≠ part x := fun h ↦ by
          rcases monoC3_size_le_two hD z x y h hpart with rfl | rfl | rfl
          exacts [hz_ne_x rfl, hz_ne_y rfl, hxy rfl]
        have hpart_zy : part z ≠ part y := hpart ▸ hpart_zx
        have hxz : D.Adj x z :=
          (hD.multipartite.adj_iff_not_adj hpart_zx.symm).mpr (hno_from0 hz0 hx0)
        have hyz : D.Adj y z :=
          (hD.multipartite.adj_iff_not_adj hpart_zy.symm).mpr (hno_from0 hz0 hy0)
        exact ((Set.disjoint_left.mp (monoC3_disjoint hD x y hxy hpart)) hxz hyz).elim
  exact ⟨hsink2, tournament_and_between_of_size_two_in_sink hD e hord hsink2⟩

/-- **Lemma (`\label{Lem:D-cycle+}` (c))**: every finite mono-$C_3$-free tournament `D` on at
least `3` vertices with `1 ≤ D.outDegree v` for all `v` contains a directed Hamiltonian path. -/
theorem lem_d_cycle_plus_c [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (hcard : 3 ≤ Fintype.card V)
    (hout : ∀ v : V, 1 ≤ D.outDegree v) :
    ∃ P : List V, D.IsDirectedPath P ∧ P.length = Fintype.card V := by
  classical
  obtain ⟨p, e, hord, -, hsink⟩ := exists_scc_decomposition_monoC3Free hD
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨C, hC, hlen⟩ :=
      lem_d_cycle_plus_a hD hcard (isStronglyConnected_of_scc_equiv_fin_one e)
    exact ⟨C, hC.isDirectedPath, hlen⟩
  · obtain ⟨-, htourn, hdj⟩ := lem_d_cycle_plus_b hD e hord hp hout
    let S₀ : Set V := (e.symm 0).carrier
    let U : Set V := {v : V | v ∉ S₀}
    obtain ⟨v₀, hv₀⟩ := (e.symm 0).carrier_nonempty
    obtain ⟨v₁, hv₀₁⟩ := Digraph.outDegree_pos_iff.mp (hout v₀)
    have hv₁ : v₁ ∈ S₀ := hsink.mem_carrier_of_adj hv₀ hv₀₁
    have hnt0 : ∃ a ∈ S₀, ∃ b ∈ S₀, part a ≠ part b :=
      ⟨v₀, hv₀, v₁, hv₁, hD.multipartite.ne_part_of_adj hv₀₁⟩
    have hD₀ := hD.induce S₀ hnt0
    have hstrong₀ : (D.induce S₀).IsStronglyConnected :=
      Digraph.isStronglyConnected_induce_scc (e.symm 0)
    have hcard₀ : 3 ≤ Fintype.card S₀ := by
      obtain ⟨v₂, hv₁₂⟩ := Digraph.outDegree_pos_iff.mp (hout v₁)
      have hv₂ : v₂ ∈ S₀ := hsink.mem_carrier_of_adj hv₁ hv₁₂
      have h01 : v₀ ≠ v₁ := hD.multipartite.isLoopless.ne_of_adj hv₀₁
      have h12 : v₁ ≠ v₂ := hD.multipartite.isLoopless.ne_of_adj hv₁₂
      have h02 : v₀ ≠ v₂ := fun heq ↦
        hD.multipartite.isOriented.not_adj_symm hv₀₁ (heq ▸ hv₁₂)
      have hsub : ({⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩} : Finset S₀) ⊆ Finset.univ :=
        Finset.subset_univ _
      have h3 : ({⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩} : Finset S₀).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, h12]
        · simp [Subtype.ext_iff, h01, h02]
      exact h3 ▸ (Finset.card_le_card hsub).trans_eq Finset.card_univ
    obtain ⟨C₀, hC₀, hlen₀⟩ := lem_d_cycle_plus_a hD₀ hcard₀ hstrong₀
    let P₀ : List V := C₀.map Subtype.val
    have hP₀ : D.IsDirectedPath P₀ := hC₀.isDirectedPath.map_subtypeVal
    have hP₀_len : P₀.length = Fintype.card {x : V // x ∈ S₀} := by
      rw [List.length_map, hlen₀]
    have hP₀_mem : ∀ z ∈ P₀, z ∈ S₀ := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
      exact w.2
    obtain ⟨u₁, hu₁⟩ := (e.symm ⟨1, by omega⟩).carrier_nonempty
    have hu₁U : u₁ ∈ U := by
      intro hu₁0
      have h01 : (⟨1, by omega⟩ : Fin (p + 1)) = 0 := e.symm.injective
        ((Digraph.SCC.mem_carrier.mp hu₁).symm.trans (Digraph.SCC.mem_carrier.mp hu₁0))
      simp [Fin.ext_iff] at h01
    obtain ⟨l, hl_nd, hl_mem, hl_len, hl_chain⟩ := htourn.exists_hamiltonian_chain
    have hl_ne : l ≠ [] := fun hnil ↦ by
      have : (⟨u₁, hu₁U⟩ : U) ∈ l := hl_mem ⟨u₁, hu₁U⟩
      simp [hnil] at this
    let P₁ : List V := l.map Subtype.val
    have hP₁ : D.IsDirectedPath P₁ :=
      Digraph.IsDirectedPath.map_subtypeVal ⟨hl_ne, hl_nd, hl_chain⟩
    have hP₁_len : P₁.length = Fintype.card {x : V // ¬ x ∈ S₀} := by
      rw [List.length_map, hl_len]
      exact Fintype.card_congr (Equiv.refl _)
    have hP₁_mem : ∀ z ∈ P₁, z ∈ U := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
      exact w.2
    have hdisj : List.Disjoint P₁ P₀ := fun z hz₁ hz₀ ↦ hP₁_mem z hz₁ (hP₀_mem z hz₀)
    have hnd_all : (P₁ ++ P₀).Nodup :=
      List.nodup_append.mpr ⟨hP₁.nodup, hP₀.nodup, List.disjoint_iff_ne.mp hdisj⟩
    have hchain_all : (P₁ ++ P₀).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨hP₁.isChain, hP₀.isChain, fun a ha b hb ↦ ?_⟩
      have haU : a ∈ U := hP₁_mem a (List.mem_of_getLast? ha)
      have hbS₀ : b ∈ S₀ := hP₀_mem b (List.mem_of_head? hb)
      let j : Fin (p + 1) := e (D.toSCC a)
      have hj0 : j ≠ 0 := by
        intro hj
        apply haU
        rw [show S₀ = (e.symm 0).carrier from rfl, Digraph.SCC.mem_carrier]
        exact e.injective (hj.trans (e.apply_symm_apply 0).symm)
      exact hdj (Fin.pos_of_ne_zero hj0) (by simp [j]) hbS₀
    refine ⟨P₁ ++ P₀, ⟨List.append_ne_nil_of_left_ne_nil hP₁.ne_nil P₀, hnd_all, hchain_all⟩, ?_⟩
    rw [List.length_append, hP₁_len, hP₀_len]
    have hsub : Fintype.card {x : V // ¬ x ∈ S₀} =
        Fintype.card V - Fintype.card {x : V // x ∈ S₀} := by
      convert Fintype.card_subtype_compl (· ∈ S₀)
    have hle : Fintype.card {x : V // x ∈ S₀} ≤ Fintype.card V := by
      convert Fintype.card_subtype_le (· ∈ S₀)
    omega

/-- **Lemma (`\label{Lem:D-cycle+}` (d))**: if a mono-$C_3$-free tournament `D` has at least two
partite sets of size `2`, then all partite sets of size `2` are contained in `D_0`, `D - D_0` is
a tournament, and `D_j → D_i` for `0 ≤ i < j ≤ p`. -/
theorem lem_d_cycle_plus_d {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {p : ℕ} (e : D.SCC ≃ Fin (p + 1))
    (hord : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier → ¬ D.Adj u v)
    (htwo : ∃ x₁ y₁ x₂ y₂ : V,
      x₁ ≠ y₁ ∧ part x₁ = part y₁ ∧ x₂ ≠ y₂ ∧ part x₂ = part y₂ ∧ part x₁ ≠ part x₂) :
    (∀ ⦃x y : V⦄, x ≠ y → part x = part y →
      x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier) ∧
    (D.induce {v : V | v ∉ (e.symm 0).carrier}).IsTournament ∧
    (∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃x : V⦄, x ∈ (e.symm j).carrier → ∀ ⦃y : V⦄, y ∈ (e.symm i).carrier → D.Adj x y) := by
  have hsame_scc : ∀ ⦃a₁ a₂ b₁ b₂ : V⦄,
      a₁ ≠ a₂ → part a₁ = part a₂ →
      b₁ ≠ b₂ → part b₁ = part b₂ →
      part a₁ ≠ part b₁ →
      D.toSCC a₁ = D.toSCC a₂ ∧ D.toSCC a₁ = D.toSCC b₁ ∧ D.toSCC a₁ = D.toSCC b₂ := by
    intro a₁ a₂ b₁ b₂ ha hpa hb hpb hab
    have hcyc : ∀ {u₁ u₂ v₁ v₂ : V},
        u₁ ≠ u₂ → part u₁ = part u₂ → v₁ ≠ v₂ → part v₁ = part v₂ →
        part u₁ ≠ part v₁ → D.Adj u₁ v₁ →
        D.toSCC u₁ = D.toSCC u₂ ∧ D.toSCC u₁ = D.toSCC v₁ ∧ D.toSCC u₁ = D.toSCC v₂ := by
      intro u₁ u₂ v₁ v₂ hu hpu hv hpv huv hu₁v₁
      have hv₁u₂ : D.Adj v₁ u₂ := hD.in_of_adj_of_mate hu hpu hu₁v₁
      have hpu₂v₂ : part u₂ ≠ part v₂ := fun heq ↦ huv (hpu.trans (heq.trans hpv.symm))
      have hu₂v₂ : D.Adj u₂ v₂ :=
        (hD.multipartite.adj_iff_not_adj hpu₂v₂).mpr fun hv₂u₂ ↦
          (Set.disjoint_left.mp (monoC3_disjoint hD v₁ v₂ hv hpv)) hv₁u₂ hv₂u₂
      have hv₂u₁ : D.Adj v₂ u₁ := hD.in_of_adj_of_mate hu.symm hpu.symm hu₂v₂
      have r12 : Relation.ReflTransGen D.Adj u₁ u₂ :=
        (Relation.ReflTransGen.single hu₁v₁).tail hv₁u₂
      have r21 : Relation.ReflTransGen D.Adj u₂ u₁ :=
        (Relation.ReflTransGen.single hu₂v₂).tail hv₂u₁
      have rv1 : Relation.ReflTransGen D.Adj v₁ u₁ :=
        ((Relation.ReflTransGen.single hv₁u₂).tail hu₂v₂).tail hv₂u₁
      have ru2 : Relation.ReflTransGen D.Adj u₁ v₂ :=
        ((Relation.ReflTransGen.single hu₁v₁).tail hv₁u₂).tail hu₂v₂
      exact ⟨Digraph.toSCC_eq_iff.mpr ⟨r12, r21⟩,
        Digraph.toSCC_eq_iff.mpr ⟨Relation.ReflTransGen.single hu₁v₁, rv1⟩,
        Digraph.toSCC_eq_iff.mpr ⟨ru2, Relation.ReflTransGen.single hv₂u₁⟩⟩
    rcases hD.multipartite.adj_or_adj_of_ne_part hab with ha₁b₁ | hb₁a₁
    · exact hcyc ha hpa hb hpb hab ha₁b₁
    · obtain ⟨hb12, hba, hb1a2⟩ := hcyc hb hpb ha hpa hab.symm hb₁a₁
      exact ⟨hba.symm.trans hb1a2, hba.symm, hba.symm.trans hb12⟩
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hp₁, hx₂, hp₂, h12⟩ := htwo
  obtain ⟨hs_x₁y₁, hs_x₁x₂, _⟩ := hsame_scc hx₁ hp₁ hx₂ hp₂ h12
  have hk0 : e (D.toSCC x₁) = 0 := by
    by_contra hk_ne
    have hk_pos : (0 : Fin (p + 1)) < e (D.toSCC x₁) := Fin.pos_of_ne_zero hk_ne
    obtain ⟨z, hz0⟩ := (e.symm 0).carrier_nonempty
    have hz_ne_x₁ : z ≠ x₁ := by
      intro heq
      have h0 : (0 : Fin (p + 1)) = e (D.toSCC x₁) := e.symm.injective
        ((Digraph.SCC.mem_carrier.mp hz0).symm.trans
          ((congrArg D.toSCC heq).trans (e.symm_apply_apply (D.toSCC x₁)).symm))
      exact hk_ne h0.symm
    have hz_ne_y₁ : z ≠ y₁ := by
      intro heq
      have h0 : (0 : Fin (p + 1)) = e (D.toSCC x₁) := e.symm.injective
        ((Digraph.SCC.mem_carrier.mp hz0).symm.trans
          (((congrArg D.toSCC heq).trans hs_x₁y₁.symm).trans
            (e.symm_apply_apply (D.toSCC x₁)).symm))
      exact hk_ne h0.symm
    have hpart_zx₁ : part z ≠ part x₁ := fun h ↦ by
      rcases monoC3_size_le_two hD z x₁ y₁ h hp₁ with rfl | rfl | rfl
      exacts [hz_ne_x₁ rfl, hz_ne_y₁ rfl, hx₁ rfl]
    have hpart_zy₁ : part z ≠ part y₁ := hp₁ ▸ hpart_zx₁
    have hx₁z : D.Adj x₁ z := (hD.multipartite.adj_iff_not_adj hpart_zx₁.symm).mpr
      (hord hk_pos hz0 (by simp))
    have hy₁z : D.Adj y₁ z := (hD.multipartite.adj_iff_not_adj hpart_zy₁.symm).mpr
      (hord hk_pos hz0 (by simp [hs_x₁y₁]))
    exact (Set.disjoint_left.mp (monoC3_disjoint hD x₁ y₁ hx₁ hp₁)) hx₁z hy₁z
  have hs0 : D.toSCC x₁ = e.symm 0 := e.injective (hk0.trans (e.apply_symm_apply 0).symm)
  have hsink2 : ∀ ⦃x y : V⦄, x ≠ y → part x = part y →
      x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier := by
    intro x y hxy hp
    by_cases hpx₁ : part x = part x₁
    · obtain ⟨h_xy, h_xx₂, _⟩ := hsame_scc hxy hp hx₂ hp₂ (hpx₁.symm ▸ h12)
      have hx_scc : D.toSCC x = D.toSCC x₁ := h_xx₂.trans hs_x₁x₂.symm
      exact ⟨Digraph.SCC.mem_carrier.mpr (hx_scc.trans hs0),
        Digraph.SCC.mem_carrier.mpr (h_xy.symm.trans (hx_scc.trans hs0))⟩
    · obtain ⟨h_xy, h_xx₁, _⟩ := hsame_scc hxy hp hx₁ hp₁ hpx₁
      exact ⟨Digraph.SCC.mem_carrier.mpr (h_xx₁.trans hs0),
        Digraph.SCC.mem_carrier.mpr (h_xy.symm.trans (h_xx₁.trans hs0))⟩
  exact ⟨hsink2, tournament_and_between_of_size_two_in_sink hD e hord hsink2⟩

/-- **Lemma**: combined 4-part decomposition for a finite
mono-$C_3$-free tournament `D` on at least `3` vertices with reverse topological SCC ordering
`e : D.SCC ≃ Fin (p + 1)`. -/
theorem lem_d_cycle_plus [Fintype V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) (hcard : 3 ≤ Fintype.card V)
    {p : ℕ} (e : D.SCC ≃ Fin (p + 1))
    (hord : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃u : V⦄, u ∈ (e.symm i).carrier → ∀ ⦃v : V⦄, v ∈ (e.symm j).carrier → ¬ D.Adj u v) :
    (p = 0 → ∃ C : List V, D.IsDirectedCycle C ∧ C.length = Fintype.card V) ∧
    (1 ≤ p → (∀ v : V, 1 ≤ D.outDegree v) →
      (∀ ⦃x y : V⦄, x ≠ y → part x = part y →
        x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier) ∧
      (D.induce {v : V | v ∉ (e.symm 0).carrier}).IsTournament ∧
      (∀ ⦃i j : Fin (p + 1)⦄, i < j →
        ∀ ⦃x : V⦄, x ∈ (e.symm j).carrier → ∀ ⦃y : V⦄, y ∈ (e.symm i).carrier → D.Adj x y)) ∧
    ((∀ v : V, 1 ≤ D.outDegree v) →
      ∃ P : List V, D.IsDirectedPath P ∧ P.length = Fintype.card V) ∧
    ((∃ x₁ y₁ x₂ y₂ : V,
        x₁ ≠ y₁ ∧ part x₁ = part y₁ ∧ x₂ ≠ y₂ ∧ part x₂ = part y₂ ∧ part x₁ ≠ part x₂) →
      (∀ ⦃x y : V⦄, x ≠ y → part x = part y →
        x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier) ∧
      (D.induce {v : V | v ∉ (e.symm 0).carrier}).IsTournament ∧
      (∀ ⦃i j : Fin (p + 1)⦄, i < j →
        ∀ ⦃x : V⦄, x ∈ (e.symm j).carrier → ∀ ⦃y : V⦄, y ∈ (e.symm i).carrier → D.Adj x y)) :=
  ⟨fun hp ↦ by
    subst hp
    exact lem_d_cycle_plus_a hD hcard (isStronglyConnected_of_scc_equiv_fin_one e),
   fun hp hout ↦ lem_d_cycle_plus_b hD e hord hp hout,
   fun hout ↦ lem_d_cycle_plus_c hD hcard hout,
   fun htwo ↦ lem_d_cycle_plus_d hD e hord htwo⟩

private lemma insert_into_directed_path_aux {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {v : V} :
    ∀ (P : List V),
      P ≠ [] →
      P.IsChain D.Adj →
      v ∉ P →
      (∃ u ∈ P, D.Adj v u) →
      ∃ P' : List V,
        P'.Perm (v :: P) ∧ P'.IsChain D.Adj ∧ P'.getLast? = P.getLast? ∧
          ((P'.head? = some v ∧ ∃ u, P.head? = some u ∧ D.Adj v u) ∨
            P'.head? = P.head?)
  | [], hne, _, _, _ => (hne rfl).elim
  | x :: xs, _, hchain, hv_not, ⟨u, hu_mem, hvu⟩ => by
    by_cases hvx : D.Adj v x
    · refine ⟨v :: x :: xs, .refl _, List.isChain_cons_cons.mpr ⟨hvx, hchain⟩, ?_,
        .inl ⟨rfl, x, rfl, hvx⟩⟩
      cases xs with
      | nil => rfl
      | cons y ys => rw [List.getLast?_cons_cons]
    · have hu_xs : u ∈ xs := (List.mem_cons.mp hu_mem).resolve_left fun hux ↦ hvx (hux ▸ hvu)
      cases xs with
      | nil => exact (List.not_mem_nil hu_xs).elim
      | cons y ys =>
        obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hchain
        have hv_xs : v ∉ y :: ys := fun hmem ↦ hv_not (List.mem_cons_of_mem x hmem)
        obtain ⟨xs', hperm, hchain', hlast', hhead'⟩ :=
          insert_into_directed_path_aux hD (y :: ys) (List.cons_ne_nil y ys) htail hv_xs
            ⟨u, hu_xs, hvu⟩
        have hxs'_ne : xs' ≠ [] := fun hnil ↦
          List.not_mem_nil (hnil ▸ hperm.symm.subset List.mem_cons_self)
        cases hxs' : xs' with
        | nil => exact (hxs'_ne hxs').elim
        | cons z zs =>
          have hxz : D.Adj x z := by
            rcases hhead' with ⟨hhead_v, w, hw, hzw⟩ | hhead_y
            · have hz_eq : z = v := by simpa [hxs'] using hhead_v
              have hw_eq : w = y := (Option.some.inj (by simpa using hw)).symm
              have hvy : D.Adj v y := hw_eq ▸ hzw
              have hvx_ne : v ≠ x := fun heq ↦ hv_not (heq ▸ List.mem_cons_self)
              have hpart_xv : part x ≠ part v := fun hpart ↦
                (Set.disjoint_left.mp (monoC3_disjoint hD x v hvx_ne.symm hpart)) hxy hvy
              rw [hz_eq]
              exact (hD.multipartite.adj_iff_not_adj hpart_xv).mpr hvx
            · have hz_eq : z = y := by simpa [hxs'] using hhead_y
              exact hz_eq ▸ hxy
          refine ⟨x :: z :: zs, ((hxs' ▸ hperm).cons x).trans (List.Perm.swap v x (y :: ys)),
            List.isChain_cons_cons.mpr ⟨hxz, hxs' ▸ hchain'⟩, ?_, .inr rfl⟩
          rw [List.getLast?_cons_cons, ← hxs', hlast', List.getLast?_cons_cons]

/-- **Lemma**: given a directed path `P` in a mono-$C_3$-free tournament `D`
and an external vertex `v ∉ P` beating some vertex `P[i]`, there exists a directed path `P'` on
`v :: P` sharing the same terminal vertex `P'.getLast? = P.getLast?`. -/
theorem lem_d_path {D : Digraph V} {part : V → ι} (hD : IsMonoC3FreeTournament D part)
    {P : List V} (hP : D.IsDirectedPath P) {v : V} (hv : v ∉ P)
    {i : ℕ} (hi : i < P.length) (hadj : D.Adj v (P[i]'hi)) :
    ∃ P' : List V, D.IsDirectedPath P' ∧ P'.Perm (v :: P) ∧ P'.getLast? = P.getLast? := by
  obtain ⟨P', hperm, hchain, hlast, -⟩ :=
    insert_into_directed_path_aux hD P hP.ne_nil hP.isChain hv ⟨P[i]'hi, List.getElem_mem hi, hadj⟩
  have hne : P' ≠ [] := fun hnil ↦
    List.not_mem_nil (hnil ▸ hperm.symm.subset List.mem_cons_self)
  have hnd : P'.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hv, hP.nodup⟩)
  exact ⟨P', ⟨hne, hnd, hchain⟩, hperm, hlast⟩

end MonoC3CycleAndPath

end Papers.arxiv_2403_09082
