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
public import Papers.arxiv_2403_09082.MonoC3Tournament

/-!
# Directed Spider Trees in Mono-$C_3$-Free Tournaments

Direct formalization of Section 3 (Part 2) of Ruonan Li, Ruhui Lu, Xueli Su, and Shenggui Zhang,
*"The absence of monochromatic triangle implies various properly colored spanning trees"*
(`arXiv:2403.09082v3`, *Discrete Mathematics*, DOI `10.1016/j.disc.2026.115131`).

## Main declarations

- `claim_d_2`: lifting a directed tree star $T^*_{\ell'_2, \dots, \ell'_k}$ from the sink SCC
  $D_0$ to a directed tree star $T^*_{\ell_2, \dots, \ell_k}$ in $D$ using the tournament
  $U = V(D) \setminus V(D_0)$.
- `claim_merge`: extending $k - 1$ disjoint directed paths in $N^+_{D_0}(v)$ with high
  out-degree into $N^-_{D_0}(v)$ and a dominating vertex set $W$ into a directed tree star
  $T^*_{q_2, \dots, q_k}$ with $q_i = \max(\ell'_i, 2)$.
- `claim_two_cases`: prefix/suffix splitting dichotomy for the strongly connected components of
  $D_0[A']$.
- `thm_d_spider`: every finite mono-$C_3$-free tournament $D$ on at least
  $\sum_{i=2}^k \ell_i + 2k^2 + 2k + 6$ vertices with minimum out-degree at least $2$ contains
  $T^*_{\ell_2, \dots, \ell_k}$.

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`): Section 3 Part 2
  (`lines 267-380`), and
  `\label{Cl:two-cases}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09082

section DirectedSpider

variable {V ι : Type*}

private lemma monoC3_size_le_two {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) :
    ∀ x y z : V, part x = part y → part y = part z → x = y ∨ x = z ∨ y = z :=
  (isMonoC3FreeTournament_iff.mp hD).2.1

private lemma outDegree_eq_card_filter [Fintype V] {D : Digraph V} [DecidableRel D.Adj] (v : V) :
    D.outDegree v = (Finset.univ.filter (D.Adj v)).card := by
  rw [Digraph.outDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext u; simp

private lemma inDegree_eq_card_filter [Fintype V] {D : Digraph V} [DecidableRel D.Adj] (v : V) :
    D.inDegree v = (Finset.univ.filter (fun u ↦ D.Adj u v)).card := by
  rw [Digraph.inDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext u; simp

private lemma exists_ne_part_of_three_le_card {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {S : Finset V} (h3 : 3 ≤ S.card) :
    ∃ a ∈ (S : Set V), ∃ b ∈ (S : Set V), part a ≠ part b := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne : (S \ {x, y}).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.le_card_sdiff ({x, y} : Finset V) S
    have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
  push Not at hz
  by_cases hp1 : part x = part y
  · by_cases hp2 : part y = part z
    · rcases monoC3_size_le_two hD x y z hp1 hp2 with h | h | h
      exacts [(hxy h).elim, (hz.2.1 h.symm).elim, (hz.2.2 h.symm).elim]
    · exact ⟨y, hy, z, hz.1, hp2⟩
  · exact ⟨x, hx, y, hy, hp1⟩

private lemma directedTreeStar_truncate {k : ℕ} {D : Digraph V} {u x y : V}
    {L : Fin (k - 1) → List V} {q ℓ' : Fin (k - 1) → ℕ}
    (hT : DirectedTreeStar D u x y L q) (hle : ∀ i, ℓ' i ≤ q i) :
    DirectedTreeStar D u x y (fun i ↦ (L i).drop (q i - ℓ' i)) ℓ' := by
  rcases directedTreeStar_iff.mp hT with ⟨hxy, hux, huy, hpath, hlen, hlast, hnot, hdisj⟩
  rw [directedTreeStar_iff]
  refine ⟨hxy, hux, huy, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (hpath i).drop (by have := hlen i; have := hle i; omega)
  · intro i; rw [List.length_drop, hlen i]; have := hle i; omega
  · intro i
    rw [List.getLast?_drop]
    have hne : ¬ (L i).length ≤ q i - ℓ' i := by have := hlen i; have := hle i; omega
    simp [hne, hlast i]
  · intro i
    exact ⟨fun hx ↦ (hnot i).1 (List.mem_of_mem_drop hx),
      fun hy ↦ (hnot i).2 (List.mem_of_mem_drop hy)⟩
  · intro i j hij z hzi hzj
    exact hdisj i j hij z (List.mem_of_mem_drop hzi) (List.mem_of_mem_drop hzj)

private lemma exists_between_sum_eq {m : ℕ} (low hi : Fin m → ℕ)
    (hle : ∀ i, low i ≤ hi i) (s : ℕ)
    (hs_lo : ∑ i : Fin m, low i ≤ s) (hs_hi : s ≤ ∑ i : Fin m, hi i) :
    ∃ b : Fin m → ℕ, (∀ i, low i ≤ b i ∧ b i ≤ hi i) ∧ ∑ i : Fin m, b i = s := by
  suffices h : ∀ d : ℕ, ∀ hi' : Fin m → ℕ, (∀ i, low i ≤ hi' i) →
      ∑ i : Fin m, hi' i = s + d →
      ∃ b : Fin m → ℕ, (∀ i, low i ≤ b i ∧ b i ≤ hi' i) ∧ ∑ i : Fin m, b i = s by
    exact h ((∑ i, hi i) - s) hi hle (by omega)
  intro d
  induction d with
  | zero => intro hi' hle' hsum'; exact ⟨hi', fun i ↦ ⟨hle' i, le_rfl⟩, by omega⟩
  | succ d ih =>
    intro hi' hle' hsum'
    have hex : ∃ i₀ : Fin m, low i₀ < hi' i₀ := by
      by_contra hall; push Not at hall
      have hge : ∑ i : Fin m, hi' i ≤ ∑ i : Fin m, low i := Finset.sum_le_sum fun i _ ↦ hall i
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let hi'' : Fin m → ℕ := Function.update hi' i₀ (hi' i₀ - 1)
    have hle'' : ∀ i, low i ≤ hi'' i := fun i ↦ by
      by_cases h : i = i₀
      · subst h; simp only [hi'', Function.update_self]; omega
      · simp only [hi'', Function.update_of_ne h]; exact hle' i
    have hsum'' : ∑ i : Fin m, hi'' i = s + d := by
      have hupd := Finset.sum_update_of_mem (Finset.mem_univ i₀) hi' (hi' i₀ - 1)
      have h2 : ∑ i ∈ Finset.univ.erase i₀, hi' i + hi' i₀ = ∑ i : Fin m, hi' i :=
        Finset.sum_erase_add _ _ (Finset.mem_univ i₀)
      rw [← Finset.sdiff_singleton_eq_erase] at h2
      change ∑ i : Fin m, Function.update hi' i₀ (hi' i₀ - 1) i = s + d
      rw [hupd]; omega
    obtain ⟨b, hb, hsb⟩ := ih hi'' hle'' hsum''
    refine ⟨b, fun i ↦ ⟨(hb i).1, (hb i).2.trans ?_⟩, hsb⟩
    by_cases h : i = i₀
    · subst h; simp only [hi'', Function.update_self]; omega
    · simp only [hi'', Function.update_of_ne h]; exact le_rfl

private def sliceOffset {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), r j

private def sliceAt {m : ℕ} (P : List V) (r : Fin m → ℕ) (i : Fin m) : List V :=
  (P.drop (sliceOffset r i)).take (r i)

private lemma sliceOffset_add_le_sum {m : ℕ} (r : Fin m → ℕ) (i : Fin m) :
    sliceOffset r i + r i ≤ ∑ j : Fin m, r j := by
  have hmem : i ∉ Finset.univ.filter (· < i) := by simp
  have h1 : ∑ j ∈ insert i (Finset.univ.filter (· < i)), r j ≤ ∑ j : Fin m, r j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert hmem] at h1
  unfold sliceOffset; omega

private lemma sliceOffset_add_le_of_lt {m : ℕ} (r : Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    sliceOffset r i + r i ≤ sliceOffset r j := by
  have hmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.elim (fun h ↦ h ▸ hij) fun h ↦ lt_trans h hij
  have h1 := Finset.sum_le_sum_of_subset (f := r) hsub
  rw [Finset.sum_insert hmem] at h1
  unfold sliceOffset; omega

private lemma sliceAt_length {m : ℕ} {P : List V} {r : Fin m → ℕ}
    (hsum : ∑ j : Fin m, r j ≤ P.length) (i : Fin m) :
    (sliceAt P r i).length = r i := by
  have hle : sliceOffset r i + r i ≤ P.length := (sliceOffset_add_le_sum r i).trans hsum
  simp only [sliceAt, List.length_take, List.length_drop]; omega

private lemma sliceAt_nodup {m : ℕ} {P : List V} (hnd : P.Nodup) (r : Fin m → ℕ) (i : Fin m) :
    (sliceAt P r i).Nodup :=
  (hnd.sublist (List.drop_sublist _ P)).sublist (List.take_sublist _ _)

private lemma sliceAt_isChain {m : ℕ} {R : V → V → Prop} {P : List V} (hc : P.IsChain R)
    (r : Fin m → ℕ) (i : Fin m) : (sliceAt P r i).IsChain R :=
  (hc.drop _).take _

private lemma sliceAt_subset {m : ℕ} {P : List V} (r : Fin m → ℕ) (i : Fin m) :
    ∀ z ∈ sliceAt P r i, z ∈ P :=
  fun _ hz ↦ List.mem_of_mem_drop (List.mem_of_mem_take hz)

private lemma sliceAt_getElem {m : ℕ} {P : List V} {r : Fin m → ℕ}
    (hsum : ∑ j : Fin m, r j ≤ P.length) (i : Fin m) {t : ℕ} (ht : t < (sliceAt P r i).length) :
    (sliceAt P r i)[t]'ht = P[sliceOffset r i + t]'(by
      have h1 := sliceAt_length hsum i; have h2 := sliceOffset_add_le_sum r i; omega) := by
  simp only [sliceAt, List.getElem_take, List.getElem_drop]

private lemma sliceAt_disjoint {m : ℕ} {P : List V} (hnd : P.Nodup) {r : Fin m → ℕ}
    (hsum : ∑ j : Fin m, r j ≤ P.length) {i j : Fin m} (hij : i ≠ j) :
    List.Disjoint (sliceAt P r i) (sliceAt P r j) := by
  intro z hzi hzj
  obtain ⟨t₁, ht₁, hz₁⟩ := List.getElem_of_mem hzi
  obtain ⟨t₂, ht₂, hz₂⟩ := List.getElem_of_mem hzj
  rw [sliceAt_getElem hsum i ht₁] at hz₁
  rw [sliceAt_getElem hsum j ht₂] at hz₂
  have hl₁ := sliceAt_length hsum i
  have hl₂ := sliceAt_length hsum j
  have hlt₁ : sliceOffset r i + t₁ < P.length := by have := sliceOffset_add_le_sum r i; omega
  have hlt₂ : sliceOffset r j + t₂ < P.length := by have := sliceOffset_add_le_sum r j; omega
  have heq : (⟨sliceOffset r i + t₁, hlt₁⟩ : Fin P.length) = ⟨sliceOffset r j + t₂, hlt₂⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) (hz₁.trans hz₂.symm)
  have heq' : sliceOffset r i + t₁ = sliceOffset r j + t₂ := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := sliceOffset_add_le_of_lt r hlt; omega
  · have := sliceOffset_add_le_of_lt r hgt; omega

private lemma sliceAt_getLast {m : ℕ} {P : List V} {r : Fin m → ℕ}
    (hsum : ∑ j : Fin m, r j ≤ P.length) (i : Fin m) (hpos : 0 < r i)
    (hne : sliceAt P r i ≠ []) :
    (sliceAt P r i).getLast hne =
      P[sliceOffset r i + r i - 1]'(by have := sliceOffset_add_le_sum r i; omega) := by
  rw [List.getLast_eq_getElem, sliceAt_getElem hsum i]
  congr 1; rw [sliceAt_length hsum i]; omega

private lemma directedTreeStar_of_slice_append {k : ℕ} {D : Digraph V} {u x y : V}
    {P : List V} (hnd : P.Nodup) (hch : P.IsChain D.Adj)
    {ℓ : Fin (k - 1) → ℕ} (hsum : ∑ i : Fin (k - 1), ℓ i ≤ P.length)
    (hxy : x ≠ y) (hux : D.Adj u x) (huy : D.Adj u y) (hloop : D.IsLoopless)
    (hu_not : u ∉ P) (hx_not : x ∉ P) (hy_not : y ∉ P) (h_to_u : ∀ z ∈ P, D.Adj z u) :
    DirectedTreeStar D u x y (fun i ↦ sliceAt P ℓ i ++ [u]) ℓ := by
  rw [directedTreeStar_iff]
  refine ⟨hxy, hux, huy, ?_, fun i ↦ by simp [sliceAt_length hsum i],
    fun i ↦ by simp, ?_, ?_⟩
  · intro i
    have hnd_i : (sliceAt P ℓ i ++ [u]).Nodup :=
      List.nodup_append.mpr ⟨sliceAt_nodup hnd ℓ i, List.nodup_singleton u,
        fun a ha b hb h ↦ hu_not (sliceAt_subset ℓ i u ((List.mem_singleton.mp hb ▸ h) ▸ ha))⟩
    have hch_i : (sliceAt P ℓ i ++ [u]).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨sliceAt_isChain hch ℓ i, List.isChain_singleton u, fun a ha b hb ↦ ?_⟩
      have hb_eq : b = u := Option.some.inj (by simpa using hb.symm)
      rw [hb_eq]; exact h_to_u a (sliceAt_subset ℓ i a (List.mem_of_getLast? ha))
    exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u []), hnd_i, hch_i⟩
  · intro i
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hx_not (sliceAt_subset ℓ i x h1)
      · exact hloop.not_adj_self u (List.mem_singleton.mp h2 ▸ hux)
    · rcases List.mem_append.mp hy with h1 | h2
      · exact hy_not (sliceAt_subset ℓ i y h1)
      · exact hloop.not_adj_self u (List.mem_singleton.mp h2 ▸ huy)
  · intro i j hij z hzi hzj
    rcases List.mem_append.mp hzi with h1 | h2 <;>
      rcases List.mem_append.mp hzj with h3 | h4
    · exact (sliceAt_disjoint hnd hsum hij h1 h3).elim
    · exact List.mem_singleton.mp h4
    · exact List.mem_singleton.mp h2
    · exact List.mem_singleton.mp h2

private lemma extend_path_by_finset {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {L : List V} (hL : D.IsDirectedPath L)
    (S : Finset V) (hdisj : ∀ s ∈ S, s ∉ L) (hadj : ∀ s ∈ S, ∃ u ∈ L, D.Adj s u) :
    ∃ L' : List V, D.IsDirectedPath L' ∧ L'.length = L.length + S.card ∧
      L'.getLast? = L.getLast? ∧ ∀ z, z ∈ L' ↔ z ∈ L ∨ z ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨L, hL, by simp, rfl, fun z ↦ by simp⟩
  | @insert s S' hs ih =>
    obtain ⟨L₁, hL₁, hlen₁, hlast₁, hmem₁⟩ := ih
      (fun x hx ↦ hdisj x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hadj x (Finset.mem_insert_of_mem hx))
    have hsL₁ : s ∉ L₁ := fun hmem ↦
      ((hmem₁ s).mp hmem).elim (hdisj s (Finset.mem_insert_self s S')) hs
    obtain ⟨u, huL, hsu⟩ := hadj s (Finset.mem_insert_self s S')
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hmem₁ u).mpr (.inl huL))
    obtain ⟨L', hL', hperm, hlast'⟩ := lem_d_path hD hL₁ hsL₁ hidx hsu
    refine ⟨L', hL', ?_, hlast'.trans hlast₁, fun z ↦ ?_⟩
    · rw [hperm.length_eq, List.length_cons, hlen₁, Finset.card_insert_of_notMem hs]; omega
    · rw [hperm.mem_iff, List.mem_cons, hmem₁, Finset.mem_insert]; tauto

private lemma exists_min_outDegree_bound [Fintype V] [Nonempty V] {D : Digraph V}
    (hor : D.IsOriented) :
    ∃ v : V, (∀ w : V, D.outDegree v ≤ D.outDegree w) ∧
      2 * D.outDegree v + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨v, -, hv_min⟩ := Finset.exists_min_image Finset.univ (fun w : V ↦ D.outDegree w)
    Finset.univ_nonempty
  have hv : ∀ w : V, D.outDegree v ≤ D.outDegree w := fun w ↦ hv_min w (Finset.mem_univ w)
  have hdeg_le : ∀ w : V, D.outDegree w + D.inDegree w ≤ Fintype.card V - 1 := by
    intro w
    rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
    have hdisj : Disjoint (Finset.univ.filter (D.Adj w))
        (Finset.univ.filter (fun u ↦ D.Adj u w)) := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hor.not_adj_symm (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    have hsub : Finset.univ.filter (D.Adj w) ∪ Finset.univ.filter (fun u ↦ D.Adj u w) ⊆
        Finset.univ.erase w := by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hu ⊢
      exact ⟨hu.elim (fun h ↦ (hor.isLoopless.ne_of_adj h).symm) hor.isLoopless.ne_of_adj, trivial⟩
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_erase_of_mem])
  have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hdeg_le w
  rw [Finset.sum_add_distrib, ← Digraph.sum_outDegree_eq_sum_inDegree, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hsum_le
  have hmin_sum : Fintype.card V * D.outDegree v ≤ ∑ w : V, D.outDegree w := by
    calc Fintype.card V * D.outDegree v = ∑ _w : V, D.outDegree v := by simp [Finset.sum_const]
      _ ≤ ∑ w : V, D.outDegree w := Finset.sum_le_sum fun w _ ↦ hv w
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hle : 2 * D.outDegree v ≤ Fintype.card V - 1 :=
    Nat.le_of_mul_le_mul_left (by linarith) hcard_pos
  exact ⟨v, hv, by omega⟩

private lemma exists_greedy_matching {m : ℕ} (N : Fin m → Finset V)
    (hcard : ∀ i, m ≤ (N i).card) :
    ∃ b : Fin m → V, Function.Injective b ∧ ∀ i, b i ∈ N i := by
  classical
  suffices h : ∀ r : ℕ, (hr : r ≤ m) →
      ∃ b : Fin r → V, Function.Injective b ∧
        ∀ i : Fin r, b i ∈ N ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ from h m le_rfl
  intro r
  induction r with
  | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro hr
    obtain ⟨b₀, hinj₀, hmem₀⟩ := ih (Nat.le_of_succ_le hr)
    let used : Finset V := Finset.univ.image b₀
    let i_last : Fin m := ⟨r, hr⟩
    have hne : (N i_last \ used).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.le_card_sdiff used (N i_last)
      have h2 : used.card ≤ r := (Finset.card_image_le).trans (by simp)
      have h3 := hcard i_last
      omega
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_sdiff] at hx
    let b : Fin (r + 1) → V := fun i ↦ if hi : i.1 < r then b₀ ⟨i.1, hi⟩ else x
    refine ⟨b, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
      · simp only [b, hi, hj, ↓reduceDIte] at hij
        exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (hinj₀ hij))
      · simp only [b, hi, hj, ↓reduceDIte] at hij
        exact (hx.2 (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩)).elim
      · simp only [b, hi, hj, ↓reduceDIte] at hij
        exact (hx.2 (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩)).elim
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.1 < r
      · simp only [b, hi, ↓reduceDIte]; exact hmem₀ ⟨i.1, hi⟩
      · simp only [b, hi, ↓reduceDIte]
        have hi_eq : (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin m) = i_last :=
          Fin.ext (by dsimp [i_last]; omega)
        rw [hi_eq]; exact hx.1

private lemma card_scc_ne_two_of_isOriented [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (C : D.SCC) : C.finset.card ≠ 2 := by
  classical
  intro h2
  have hstrong : (D.induce C.carrier).IsStronglyConnected :=
    Digraph.isStronglyConnected_induce_scc C
  have hcard : Fintype.card C.carrier = 2 := by
    rw [← h2, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card C.carrier)
  have hpair : ∀ z : C.carrier, z = x ∨ z = y := by
    have hsub : ({x, y} : Finset C.carrier) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy, hcard])
    intro z; simpa using (hsub ▸ Finset.mem_univ z : z ∈ ({x, y} : Finset C.carrier))
  have hdir : ∀ u v : C.carrier, u ≠ v →
      Relation.ReflTransGen (D.induce C.carrier).Adj u v → (D.induce C.carrier).Adj u v := by
    intro u v huv hr
    cases hr with
    | refl => exact (huv rfl).elim
    | @tail w _ _ h_wv =>
      have hw_eq : w = u := by
        rcases hpair u with rfl | rfl <;> rcases hpair v with rfl | rfl <;>
          rcases hpair w with rfl | rfl
        all_goals first | rfl | exact (huv rfl).elim |
          exact (hor.isLoopless.not_adj_self _ (Digraph.induce_adj.mp h_wv)).elim
      exact hw_eq ▸ h_wv
  exact hor.not_adj_symm (Digraph.induce_adj.mp (hdir x y hxy (hstrong x y)))
    (Digraph.induce_adj.mp (hdir y x hxy.symm (hstrong y x)))

private lemma exists_ham_path_of_scc_prefix [Finite V] {D : Digraph V} {part : V → ι}
    (hD : IsMonoC3FreeTournament D part) {p : ℕ} (e : D.SCC ≃ Fin (p + 1))
    (hsink2 : ∀ ⦃x y : V⦄, x ≠ y → part x = part y →
      x ∈ (e.symm 0).carrier ∧ y ∈ (e.symm 0).carrier)
    (hdj : ∀ ⦃i j : Fin (p + 1)⦄, i < j →
      ∀ ⦃x : V⦄, x ∈ (e.symm j).carrier → ∀ ⦃y : V⦄, y ∈ (e.symm i).carrier → D.Adj x y)
    (j : Fin (p + 1)) :
    ∃ P : List V, D.IsDirectedPath P ∧ ∀ z : V, z ∈ P ↔ e (D.toSCC z) ≤ j := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S₀ : Set V := (e.symm 0).carrier
  let Sj : Set V := {v : V | e (D.toSCC v) ≤ j}
  have hS₀_sub : ∀ v ∈ S₀, v ∈ Sj := fun v hv ↦ by
    change e (D.toSCC v) ≤ j
    rw [Digraph.SCC.mem_carrier.mp hv, e.apply_symm_apply]; exact Fin.zero_le j
  have hcard0_eq : Fintype.card S₀ = (e.symm 0).finset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [S₀])
  by_cases hcard0 : (e.symm 0).finset.card ≤ 2
  · have hle1 : Fintype.card S₀ ≤ 1 := by
      have hne2 := card_scc_ne_two_of_isOriented hD.multipartite.isOriented (e.symm 0)
      omega
    have htourn : (D.induce Sj).IsTournament := by
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨hD.multipartite.isLoopless.induce Sj, fun a b hab ↦ ?_⟩
      have hab_ne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have hpart : part a.1 ≠ part b.1 := fun hp ↦ by
        obtain ⟨ha0, hb0⟩ := hsink2 hab_ne hp
        have heq : (⟨a.1, ha0⟩ : S₀) = ⟨b.1, hb0⟩ := Fintype.card_le_one_iff.mp hle1 _ _
        exact hab_ne (congrArg (Subtype.val : S₀ → V) heq)
      simp only [Digraph.induce_adj]
      exact hD.multipartite.adj_iff_not_adj hpart
    obtain ⟨v₀, hv₀⟩ := (e.symm 0).carrier_nonempty
    obtain ⟨l, hl_nd, hl_mem, -, hl_chain⟩ := htourn.exists_hamiltonian_chain
    have hl_ne : l ≠ [] := fun hnil ↦ by
      have : (⟨v₀, hS₀_sub v₀ hv₀⟩ : Sj) ∈ l := hl_mem _
      simp [hnil] at this
    refine ⟨l.map Subtype.val, Digraph.IsDirectedPath.map_subtypeVal ⟨hl_ne, hl_nd, hl_chain⟩,
      fun z ↦ ⟨fun hz ↦ by obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact w.2,
        fun hz ↦ List.mem_map.mpr ⟨⟨z, hz⟩, hl_mem ⟨z, hz⟩, rfl⟩⟩⟩
  · have h3 : 3 ≤ (e.symm 0).finset.card := by omega
    have hnt0 : ∃ a ∈ S₀, ∃ b ∈ S₀, part a ≠ part b := by
      obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_part_of_three_le_card hD h3
      exact ⟨a, by simpa [S₀] using ha, b, by simpa [S₀] using hb, hab⟩
    obtain ⟨C₀, hC₀, hlen₀⟩ := lem_d_cycle_plus_a (hD.induce S₀ hnt0) (by omega)
      (Digraph.isStronglyConnected_induce_scc (e.symm 0))
    let P₀ : List V := C₀.map Subtype.val
    have hP₀ : D.IsDirectedPath P₀ := hC₀.isDirectedPath.map_subtypeVal
    have hP₀_mem : ∀ z : V, z ∈ P₀ ↔ z ∈ S₀ := by
      have hC₀_all : ∀ w : S₀, w ∈ C₀ := fun w ↦ by
        have hfin : C₀.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hC₀.nodup).trans hlen₀)
        rw [← List.mem_toFinset, hfin]; exact Finset.mem_univ w
      intro z
      exact ⟨fun hz ↦ by obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact w.2,
        fun hz ↦ List.mem_map.mpr ⟨⟨z, hz⟩, hC₀_all ⟨z, hz⟩, rfl⟩⟩
    let Uj : Set V := {v : V | v ∈ Sj ∧ v ∉ S₀}
    have htournU : (D.induce Uj).IsTournament := by
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨hD.multipartite.isLoopless.induce Uj, fun a b hab ↦ ?_⟩
      have hpart : part a.1 ≠ part b.1 := fun hp ↦ a.2.2 (hsink2 (fun h ↦ hab (Subtype.ext h)) hp).1
      simp only [Digraph.induce_adj]
      exact hD.multipartite.adj_iff_not_adj hpart
    obtain ⟨l, hl_nd, hl_mem, -, hl_chain⟩ := htournU.exists_hamiltonian_chain
    let P₁ : List V := l.map Subtype.val
    have hP₁_mem : ∀ z : V, z ∈ P₁ ↔ z ∈ Uj := fun z ↦
      ⟨fun hz ↦ by obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact w.2,
       fun hz ↦ List.mem_map.mpr ⟨⟨z, hz⟩, hl_mem ⟨z, hz⟩, rfl⟩⟩
    have hnd_all : (P₁ ++ P₀).Nodup :=
      List.nodup_append.mpr ⟨hl_nd.map Subtype.val_injective, hP₀.nodup,
        List.disjoint_iff_ne.mp fun z hz₁ hz₀ ↦ ((hP₁_mem z).mp hz₁).2 ((hP₀_mem z).mp hz₀)⟩
    have hchain_all : (P₁ ++ P₀).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨by rw [List.isChain_map]; exact hl_chain.imp fun _ _ h ↦ Digraph.induce_adj.mp h,
        hP₀.isChain, fun a ha b hb ↦ ?_⟩
      have haU : a ∈ Uj := (hP₁_mem a).mp (List.mem_of_getLast? ha)
      have hb0 : b ∈ S₀ := (hP₀_mem b).mp (List.mem_of_head? hb)
      have hj0 : e (D.toSCC a) ≠ 0 := fun h0 ↦ haU.2 <| by
        rw [show S₀ = (e.symm 0).carrier from rfl, Digraph.SCC.mem_carrier]
        exact e.injective (h0.trans (e.apply_symm_apply 0).symm)
      exact hdj (Fin.pos_of_ne_zero hj0) (by simp) hb0
    refine ⟨P₁ ++ P₀, ⟨List.append_ne_nil_of_right_ne_nil P₁ hP₀.ne_nil, hnd_all, hchain_all⟩,
      fun z ↦ ?_⟩
    rw [List.mem_append, hP₁_mem, hP₀_mem]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (hS₀_sub z),
      fun hz ↦ by by_cases hz0 : z ∈ S₀ <;> [exact .inr hz0; exact .inl ⟨hz, hz0⟩]⟩

private lemma card_filter_scc_eq_sum [Fintype V] {D : Digraph V} {t : ℕ} (e : D.SCC ≃ Fin t)
    (P : Fin t → Prop) [DecidablePred P] :
    (Finset.univ.filter fun w : V ↦ P (e (D.toSCC w))).card =
      ∑ i ∈ Finset.univ.filter P, (e.symm i).finset.card := by
  classical
  have hbiU : (Finset.univ.filter P).biUnion (fun i ↦ (e.symm i).finset) =
      Finset.univ.filter (fun w : V ↦ P (e (D.toSCC w))) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.SCC.mem_finset]
    exact ⟨fun ⟨i, hPi, hi⟩ ↦ by rw [hi, e.apply_symm_apply]; exact hPi,
      fun hPw ↦ ⟨e (D.toSCC w), hPw, (e.symm_apply_apply _).symm⟩⟩
  have hpw : ((Finset.univ.filter P) : Set (Fin t)).PairwiseDisjoint (fun i ↦ (e.symm i).finset) :=
    fun a _ b _ hab ↦ Digraph.SCC.disjoint_finset_of_ne (fun h ↦ hab (e.symm.injective h))
  rw [← hbiU, Finset.card_biUnion hpw]

/-- **Claim**: if `S₀` is a subset of vertices whose complement `U = S₀ᶜ`
induces a tournament with all arcs directed from `U` to `S₀`, and `D[S₀]` contains a directed
tree star $T^*_{\ell'_2, \dots, \ell'_k}$ with `ℓ' i ≤ ℓ i` and
`∑ i, ℓ' i + |U| = ∑ i, ℓ i`, then `D` contains a directed tree star
$T^*_{\ell_2, \dots, \ell_k}$. -/
theorem claim_d_2 {k : ℕ} {D : Digraph V} {S₀ : Set V}
    [Fintype {v : V // v ∉ S₀}]
    (htourn : (D.induce {v : V | v ∉ S₀}).IsTournament)
    (hbetween : ∀ ⦃u : V⦄, u ∉ S₀ → ∀ ⦃v : V⦄, v ∈ S₀ → D.Adj u v)
    {ℓ ℓ' : Fin (k - 1) → ℕ} (hle : ∀ i, ℓ' i ≤ ℓ i)
    (hsum : (∑ i : Fin (k - 1), ℓ' i) + Fintype.card {v : V // v ∉ S₀} =
      ∑ i : Fin (k - 1), ℓ i)
    {u x y : S₀} {P' : Fin (k - 1) → List S₀}
    (hT : DirectedTreeStar (D.induce S₀) u x y P' ℓ') :
    ∃ P : Fin (k - 1) → List V, DirectedTreeStar D u.1 x.1 y.1 P ℓ := by
  rcases directedTreeStar_iff.mp hT with ⟨hxy, hux, huy, hpath', hlen', hlast', hnot', hdisj'⟩
  obtain ⟨l, hl_nd, -, hl_len, hl_chain⟩ := htourn.exists_hamiltonian_chain
  let lV : List V := l.map Subtype.val
  have hlV_nd : lV.Nodup := hl_nd.map Subtype.val_injective
  have hlV_chain : lV.IsChain D.Adj := by
    rw [List.isChain_map]; exact hl_chain.imp fun _ _ h ↦ Digraph.induce_adj.mp h
  have hlV_len : lV.length = Fintype.card {v : V // v ∉ S₀} := by
    rw [List.length_map, hl_len]; exact Fintype.card_congr (Equiv.refl _)
  have hlV_mem : ∀ z ∈ lV, z ∉ S₀ := fun z hz ↦ by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact w.2
  let r : Fin (k - 1) → ℕ := fun i ↦ ℓ i - ℓ' i
  have hr_sum : ∑ i : Fin (k - 1), r i ≤ lV.length := by
    have hadd : ∑ i : Fin (k - 1), (r i + ℓ' i) = ∑ i : Fin (k - 1), ℓ i :=
      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    rw [Finset.sum_add_distrib] at hadd; omega
  let P : Fin (k - 1) → List V := fun i ↦ sliceAt lV r i ++ (P' i).map Subtype.val
  refine ⟨P, directedTreeStar_iff.mpr ⟨fun h ↦ hxy (Subtype.ext h),
    Digraph.induce_adj.mp hux, Digraph.induce_adj.mp huy, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hPi' : D.IsDirectedPath ((P' i).map Subtype.val) := (hpath' i).map_subtypeVal
    have hdisj_i : List.Disjoint (sliceAt lV r i) ((P' i).map Subtype.val) := fun z hzQ hzP ↦ by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hzP
      exact hlV_mem w.1 (sliceAt_subset r i w.1 hzQ) w.2
    have hchain : (P i).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨sliceAt_isChain hlV_chain r i, hPi'.isChain, fun a ha b hb ↦ ?_⟩
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp (List.mem_of_head? hb)
      exact hbetween (hlV_mem a (sliceAt_subset r i a (List.mem_of_getLast? ha))) w.2
    exact ⟨List.append_ne_nil_of_right_ne_nil _ hPi'.ne_nil,
      List.nodup_append.mpr ⟨sliceAt_nodup hlV_nd r i, hPi'.nodup,
        List.disjoint_iff_ne.mp hdisj_i⟩, hchain⟩
  · intro i
    simp only [P, List.length_append, List.length_map, hlen' i, sliceAt_length hr_sum i, r]
    have := hle i; omega
  · intro i
    have hne : (P' i).map Subtype.val ≠ [] := fun h ↦
      (hpath' i).ne_nil (List.map_eq_nil_iff.mp h)
    simp only [P, List.getLast?_append_of_ne_nil _ hne, List.getLast?_map, hlast' i,
      Option.map_some]
  · intro i
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · rcases List.mem_append.mp hx with hxQ | hxP
      · exact hlV_mem x.1 (sliceAt_subset r i x.1 hxQ) x.2
      · obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hxP
        exact (hnot' i).1 (Subtype.ext hw_eq ▸ hw)
    · rcases List.mem_append.mp hy with hyQ | hyP
      · exact hlV_mem y.1 (sliceAt_subset r i y.1 hyQ) y.2
      · obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hyP
        exact (hnot' i).2 (Subtype.ext hw_eq ▸ hw)
  · intro i j hij z hzi hzj
    rcases List.mem_append.mp hzi with hziQ | hziP <;>
      rcases List.mem_append.mp hzj with hzjQ | hzjP
    · exact (sliceAt_disjoint hlV_nd hr_sum hij hziQ hzjQ).elim
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hzjP
      exact (hlV_mem w.1 (sliceAt_subset r i w.1 hziQ) w.2).elim
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hziP
      exact (hlV_mem w.1 (sliceAt_subset r j w.1 hzjQ) w.2).elim
    · obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hziP
      obtain ⟨w₂, hw₂, hw_eq⟩ := List.mem_map.mp hzjP
      exact congrArg Subtype.val (hdisj' i j hij w₁ hw₁ (Subtype.ext hw_eq ▸ hw₂))

/-- **Claim**: given `k - 1` disjoint directed paths `P_i` in
`A = N⁺_{D₀}(v)` ending at `a_i` with `1 ≤ |P_i| ≤ max (ℓ' i - 1) 1`, at least `k - 1`
out-neighbors of each `a_i` in `B = N⁻_{D₀}(v)`, and a vertex set `W ⊆ A \ ⋃ P_i` dominating
`⋃ P_i` with `|W| + ∑ |P_i| + |B| ≥ ∑ max (ℓ' i) 2`, plus the size bounds on `A` and `B`,
`D₀` contains a directed tree star $T^*_{q_2, \dots, q_k}$ rooted at `v` with
$q_i = \max(\ell'_i, 2)$. -/
theorem claim_merge {k : ℕ} (hk : 2 ≤ k)
    {D₀ : Digraph V} {part : V → ι} (hD₀ : IsMonoC3FreeTournament D₀ part)
    {v : V} {A B : Finset V}
    (hA : ∀ x : V, x ∈ A ↔ D₀.Adj v x)
    (hB : ∀ x : V, x ∈ B ↔ D₀.Adj x v)
    {ℓ' : Fin (k - 1) → ℕ}
    {P : Fin (k - 1) → List V}
    (hP_path : ∀ i, D₀.IsDirectedPath (P i))
    (hP_mem : ∀ i, ∀ z ∈ P i, z ∈ A)
    (hP_disj : ∀ i j, i ≠ j → List.Disjoint (P i) (P j))
    (hP_len : ∀ i, 1 ≤ (P i).length ∧ (P i).length ≤ max (ℓ' i - 1) 1)
    (hdeg : ∀ i, k - 1 ≤
      ({b : V | b ∈ B ∧ D₀.Adj ((P i).getLast (hP_path i).ne_nil) b}).ncard)
    {W : Finset V}
    (hW_sub : W ⊆ A)
    (hW_disj : ∀ w ∈ W, ∀ i, w ∉ P i)
    (hW_adj : ∀ w ∈ W, ∀ i, ∀ z ∈ P i, D₀.Adj w z)
    (hsum : ∑ i : Fin (k - 1), max (ℓ' i) 2 ≤
      W.card + (∑ i : Fin (k - 1), (P i).length) + B.card)
    (hAB : (∑ i : Fin (k - 1), ℓ' i) + 2 * k ^ 2 + 2 * k + 4 ≤ A.card + B.card)
    (hA_card : k + 1 ≤ A.card) :
    ∃ (x y : V) (L : Fin (k - 1) → List V),
      DirectedTreeStar D₀ v x y L (fun i ↦ max (ℓ' i) 2) := by
  classical
  let q : Fin (k - 1) → ℕ := fun i ↦ max (ℓ' i) 2
  have hq_ge2 : ∀ i, 2 ≤ q i := fun i ↦ le_max_right _ _
  have hq_sub1 : ∀ i, max (ℓ' i - 1) 1 = q i - 1 := fun i ↦ by simp only [q]; omega
  have hq_sum_le : ∑ i : Fin (k - 1), q i ≤ (∑ i : Fin (k - 1), ℓ' i) + 2 * (k - 1) := by
    calc ∑ i : Fin (k - 1), q i
        ≤ ∑ i : Fin (k - 1), (ℓ' i + 2) := Finset.sum_le_sum fun i _ ↦ by simp only [q]; omega
      _ = (∑ i : Fin (k - 1), ℓ' i) + 2 * (k - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦
    hD₀.multipartite.isOriented.not_adj_symm ((hA z).mp hzA) ((hB z).mp hzB)
  have hvA : v ∉ A := fun hv ↦ hD₀.multipartite.isLoopless.not_adj_self v ((hA v).mp hv)
  have hvB : v ∉ B := fun hv ↦ hD₀.multipartite.isLoopless.not_adj_self v ((hB v).mp hv)
  let a : Fin (k - 1) → V := fun i ↦ (P i).getLast (hP_path i).ne_nil
  have hN_card : ∀ i : Fin (k - 1), k - 1 ≤ (B.filter (D₀.Adj (a i))).card := fun i ↦ by
    have h1 := hdeg i
    have heq : (B.filter (D₀.Adj (a i)) : Set V) = {b : V | b ∈ B ∧ D₀.Adj (a i) b} := by
      ext b; simp
    rwa [← heq, Set.ncard_coe_finset] at h1
  obtain ⟨b, hb_inj, hb_mem⟩ := exists_greedy_matching (fun i ↦ B.filter (D₀.Adj (a i))) hN_card
  have hbB : ∀ i, b i ∈ B := fun i ↦ (Finset.mem_filter.mp (hb_mem i)).1
  have hab : ∀ i, D₀.Adj (a i) (b i) := fun i ↦ (Finset.mem_filter.mp (hb_mem i)).2
  let B_used : Finset V := Finset.univ.image b
  have hB_used_card : B_used.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  have hB_used_sub : B_used ⊆ B := fun z hz ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hbB i
  have hB_ge : k - 1 ≤ B.card := hB_used_card ▸ Finset.card_le_card hB_used_sub
  let B_rem : Finset V := B \ B_used
  have hB_rem_card : B_rem.card = B.card - (k - 1) := by
    rw [Finset.card_sdiff_of_subset hB_used_sub, hB_used_card]
  have hshrink : ∃ P' : Fin (k - 1) → List V,
      (∀ i, D₀.IsDirectedPath (P' i)) ∧ (∀ i, ∀ z ∈ P' i, z ∈ P i) ∧
      (∀ i, (P' i).getLast? = some (a i)) ∧ (∀ i, 1 ≤ (P' i).length ∧ (P' i).length ≤ q i - 1) ∧
      ((∑ i : Fin (k - 1), q i ≤ (∑ i : Fin (k - 1), (P' i).length) + B.card ∧
        ∑ i : Fin (k - 1), (P' i).length ≤ max (k - 1) (∑ i : Fin (k - 1), q i - B.card)) ∨
       ((∑ i : Fin (k - 1), (P' i).length) + B.card < ∑ i : Fin (k - 1), q i ∧
        ∑ i : Fin (k - 1), q i ≤ W.card + (∑ i : Fin (k - 1), (P' i).length) + B.card)) := by
    by_cases hgt : ∑ i : Fin (k - 1), q i < (∑ i : Fin (k - 1), (P i).length) + B.card
    · let target : ℕ := max (k - 1) (∑ i : Fin (k - 1), q i - B.card)
      have h1 : k - 1 ≤ ∑ i : Fin (k - 1), (P i).length := by
        calc k - 1 = ∑ _i : Fin (k - 1), 1 := by simp
          _ ≤ ∑ i : Fin (k - 1), (P i).length := Finset.sum_le_sum fun i _ ↦ (hP_len i).1
      obtain ⟨p', hp', hsp'⟩ := exists_between_sum_eq (fun _ ↦ 1) (fun i ↦ (P i).length)
        (fun i ↦ (hP_len i).1) target (by simp [target]) (by simp only [target]; omega)
      let P' : Fin (k - 1) → List V := fun i ↦ (P i).drop ((P i).length - p' i)
      have hlen_i : ∀ i, (P' i).length = p' i := fun i ↦ by
        simp only [P', List.length_drop]; have := (hp' i).2; omega
      have hsum_P' : ∑ i : Fin (k - 1), (P' i).length = target :=
        (Finset.sum_congr rfl fun i _ ↦ hlen_i i).trans hsp'
      refine ⟨P', fun i ↦ (hP_path i).drop (by have := (hp' i).1; have := (hp' i).2; omega),
        fun _ _ hz ↦ List.mem_of_mem_drop hz, fun i ↦ ?_,
        fun i ↦ hlen_i i ▸ ⟨(hp' i).1, (hp' i).2.trans ((hP_len i).2.trans_eq (hq_sub1 i))⟩,
        .inl ⟨by rw [hsum_P']; simp only [target]; omega, le_of_eq hsum_P'⟩⟩
      rw [List.getLast?_drop]
      have hne : ¬ (P i).length ≤ (P i).length - p' i := by
        have := (hp' i).1; have := (hp' i).2; omega
      simp only [hne, ↓reduceIte, List.getLast?_eq_some_getLast (hP_path i).ne_nil, a]
    · refine ⟨P, hP_path, fun _ _ hz ↦ hz,
        fun i ↦ List.getLast?_eq_some_getLast (hP_path i).ne_nil,
        fun i ↦ ⟨(hP_len i).1, (hP_len i).2.trans_eq (hq_sub1 i)⟩, ?_⟩
      by_cases heq : ∑ i : Fin (k - 1), q i = (∑ i : Fin (k - 1), (P i).length) + B.card
      · exact .inl ⟨le_of_eq heq, by omega⟩
      · exact .inr ⟨by omega, hsum⟩
  obtain ⟨P', hP'_path, hP'_sub, hP'_last, hP'_len, hbranch⟩ := hshrink
  let L0 : Fin (k - 1) → List V := fun i ↦ P' i ++ [b i, v]
  have hL0_path : ∀ i, D₀.IsDirectedPath (L0 i) := by
    intro i
    have hdisj_i : List.Disjoint (P' i) [b i, v] := fun z hzP hz2 ↦ by
      have hzA : z ∈ A := hP_mem i z (hP'_sub i z hzP)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
      exact hz2.elim (fun h ↦ (Finset.disjoint_left.mp hAB_disj) hzA (h ▸ hbB i))
        (fun h ↦ hvA (h ▸ hzA))
    have hch : (L0 i).IsChain D₀.Adj := by
      rw [List.isChain_append]
      refine ⟨(hP'_path i).isChain, List.isChain_pair.mpr ((hB (b i)).mp (hbB i)),
        fun x hx y hy ↦ ?_⟩
      have hx_eq : x = a i := Option.some.inj (hx.symm.trans (hP'_last i))
      have hy_eq : y = b i := Option.some.inj (by simpa using hy.symm)
      rw [hx_eq, hy_eq]; exact hab i
    have hbv_ne : b i ≠ v := fun h ↦ hvB (h ▸ hbB i)
    exact ⟨List.append_ne_nil_of_left_ne_nil (hP'_path i).ne_nil _,
      List.nodup_append.mpr ⟨(hP'_path i).nodup, by simp [hbv_ne],
        List.disjoint_iff_ne.mp hdisj_i⟩, hch⟩
  let defic : Fin (k - 1) → ℕ := fun i ↦ q i - 1 - (P' i).length
  have hdef_sum : ∑ i : Fin (k - 1), defic i + (k - 1) + ∑ i : Fin (k - 1), (P' i).length =
      ∑ i : Fin (k - 1), q i := by
    calc ∑ i : Fin (k - 1), defic i + (k - 1) + ∑ i : Fin (k - 1), (P' i).length
        = ∑ i : Fin (k - 1), (defic i + 1 + (P' i).length) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
      _ = ∑ i : Fin (k - 1), q i := Finset.sum_congr rfl fun i _ ↦ by
          have := (hP'_len i).2; have := hq_ge2 i; simp only [defic]; omega
  let useB : ℕ := min (∑ i : Fin (k - 1), defic i) B_rem.card
  obtain ⟨dB, hdB, hsdB⟩ := exists_between_sum_eq (fun _ ↦ 0) defic
    (fun _ ↦ Nat.zero_le _) useB (by simp) (min_le_left _ _)
  let dW : Fin (k - 1) → ℕ := fun i ↦ defic i - dB i
  have hdW_sum : ∑ i : Fin (k - 1), dW i = (∑ i : Fin (k - 1), defic i) - useB := by
    have h1 : ∑ i : Fin (k - 1), (dW i + dB i) = ∑ i : Fin (k - 1), defic i :=
      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hdB i).2
    rw [Finset.sum_add_distrib, hsdB] at h1; omega
  have hdW_le_W : ∑ i : Fin (k - 1), dW i ≤ W.card := by
    rcases hbranch with ⟨h1, _⟩ | ⟨_, h2⟩
    · have huse : useB = ∑ i : Fin (k - 1), defic i := min_eq_left (by omega)
      omega
    · have huse : useB = B_rem.card := min_eq_right (by omega)
      omega
  have hdB_le_B : ∑ i : Fin (k - 1), dB i ≤ B_rem.toList.length := by
    rw [Finset.length_toList, hsdB]; exact min_le_right _ _
  have hdW_le_Wlist : ∑ i : Fin (k - 1), dW i ≤ W.toList.length := by
    rw [Finset.length_toList]; exact hdW_le_W
  let SB : Fin (k - 1) → Finset V := fun i ↦ (sliceAt B_rem.toList dB i).toFinset
  let SW : Fin (k - 1) → Finset V := fun i ↦ (sliceAt W.toList dW i).toFinset
  have hSB_card : ∀ i, (SB i).card = dB i := fun i ↦ by
    rw [List.toFinset_card_of_nodup (sliceAt_nodup (Finset.nodup_toList B_rem) dB i),
      sliceAt_length hdB_le_B i]
  have hSW_card : ∀ i, (SW i).card = dW i := fun i ↦ by
    rw [List.toFinset_card_of_nodup (sliceAt_nodup (Finset.nodup_toList W) dW i),
      sliceAt_length hdW_le_Wlist i]
  have hSB_sub : ∀ i, SB i ⊆ B_rem := fun i z hz ↦
    Finset.mem_toList.mp (sliceAt_subset dB i z (List.mem_toFinset.mp hz))
  have hSW_sub : ∀ i, SW i ⊆ W := fun i z hz ↦
    Finset.mem_toList.mp (sliceAt_subset dW i z (List.mem_toFinset.mp hz))
  have hL_ext : ∀ i : Fin (k - 1), ∃ L : List V,
      D₀.IsDirectedPath L ∧ L.length = q i + 1 ∧ L.getLast? = some v ∧
      ∀ z, z ∈ L ↔ z ∈ L0 i ∨ z ∈ SB i ∨ z ∈ SW i := by
    intro i
    have hdisj1 : ∀ s ∈ SB i, s ∉ L0 i := fun s hs hmem ↦ by
      have hsB := Finset.mem_sdiff.mp (hSB_sub i hs)
      rcases List.mem_append.mp hmem with hP' | h2
      · exact (Finset.disjoint_left.mp hAB_disj) (hP_mem i s (hP'_sub i s hP')) hsB.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact h2.elim (fun h ↦ hsB.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
          (fun h ↦ hvB (h ▸ hsB.1))
    obtain ⟨L1, hL1, hlen1, hlast1, hmem1⟩ := extend_path_by_finset hD₀ (hL0_path i) (SB i)
      hdisj1 fun s hs ↦ ⟨v, List.mem_append_right _ (by simp),
        (hB s).mp (Finset.mem_sdiff.mp (hSB_sub i hs)).1⟩
    have hdisj2 : ∀ s ∈ SW i, s ∉ L1 := fun s hs hmem ↦ by
      have hsW := hSW_sub i hs; have hsA := hW_sub hsW
      rcases (hmem1 s).mp hmem with h0 | hB_in
      · rcases List.mem_append.mp h0 with hP' | h2
        · exact hW_disj s hsW i (hP'_sub i s hP')
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          exact h2.elim (fun h ↦ (Finset.disjoint_left.mp hAB_disj) hsA (h ▸ hbB i))
            (fun h ↦ hvA (h ▸ hsA))
      · exact (Finset.disjoint_left.mp hAB_disj) hsA (Finset.mem_sdiff.mp (hSB_sub i hB_in)).1
    have ha_mem : a i ∈ L1 :=
      (hmem1 _).mpr (.inl (List.mem_append_left _ (List.mem_of_getLast? (hP'_last i))))
    obtain ⟨L2, hL2, hlen2, hlast2, hmem2⟩ := extend_path_by_finset hD₀ hL1 (SW i) hdisj2
      fun s hs ↦ ⟨a i, ha_mem, hW_adj s (hSW_sub i hs) i (a i)
        (List.getLast_mem (hP_path i).ne_nil)⟩
    refine ⟨L2, hL2, ?_, hlast2.trans (hlast1.trans (by simp [L0])),
      fun z ↦ by rw [hmem2, hmem1]; tauto⟩
    rw [hlen2, hlen1, show (L0 i).length = (P' i).length + 2 by simp [L0], hSB_card i, hSW_card i]
    have h1 := (hdB i).2; have h2 := (hP'_len i).2; have h3 := hq_ge2 i
    simp only [dW, defic] at h1 ⊢; omega
  choose L hL_path hL_len hL_last hL_mem using hL_ext
  let usedA : Finset V :=
    (Finset.univ.biUnion fun i : Fin (k - 1) ↦ (P' i).toFinset) ∪
    (Finset.univ.biUnion fun i : Fin (k - 1) ↦ SW i)
  have husedA_card : usedA.card ≤ (∑ i : Fin (k - 1), (P' i).length) + ∑ i : Fin (k - 1), dW i := by
    calc usedA.card
        ≤ (Finset.univ.biUnion fun i : Fin (k - 1) ↦ (P' i).toFinset).card +
          (Finset.univ.biUnion fun i : Fin (k - 1) ↦ SW i).card := Finset.card_union_le _ _
      _ ≤ (∑ i : Fin (k - 1), (P' i).toFinset.card) + ∑ i : Fin (k - 1), (SW i).card :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = (∑ i : Fin (k - 1), (P' i).length) + ∑ i : Fin (k - 1), dW i := by
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ List.toFinset_card_of_nodup (hP'_path i).nodup
          · exact Finset.sum_congr rfl fun i _ ↦ hSW_card i
  have husedA_le : usedA.card + 2 ≤ A.card := by
    have hk2 : 8 ≤ 2 * k ^ 2 := by nlinarith
    rcases hbranch with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have huse : useB = ∑ i : Fin (k - 1), defic i := min_eq_left (by omega)
      omega
    · have huse : useB = B_rem.card := min_eq_right (by omega)
      omega
  have hrem_card : 2 ≤ (A \ usedA).card := by
    have h1 := Finset.le_card_sdiff usedA A; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ usedA).card)
  have hnot_in_L : ∀ z ∈ A \ usedA, ∀ i, z ∉ L i := fun z hz i hzL ↦ by
    rw [Finset.mem_sdiff] at hz
    rcases (hL_mem i z).mp hzL with h0 | hSB_in | hSW_in
    · rcases List.mem_append.mp h0 with hP' | h2
      · exact hz.2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hP'⟩))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact h2.elim (fun h ↦ (Finset.disjoint_left.mp hAB_disj) hz.1 (h ▸ hbB i))
          (fun h ↦ hvA (h ▸ hz.1))
    · exact (Finset.disjoint_left.mp hAB_disj) hz.1 (Finset.mem_sdiff.mp (hSB_sub i hSB_in)).1
    · exact hz.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hSW_in⟩))
  refine ⟨x, y, L, directedTreeStar_iff.mpr ⟨hxy, (hA x).mp (Finset.mem_sdiff.mp hx).1,
    (hA y).mp (Finset.mem_sdiff.mp hy).1, hL_path, hL_len, hL_last,
    fun i ↦ ⟨hnot_in_L x hx i, hnot_in_L y hy i⟩, ?_⟩⟩
  intro i j hij z hzi hzj
  by_contra hzv
  have hdisj_SB : Disjoint (SB i) (SB j) := Finset.disjoint_left.mpr fun w hwi hwj ↦
    sliceAt_disjoint (Finset.nodup_toList B_rem) hdB_le_B hij
      (List.mem_toFinset.mp hwi) (List.mem_toFinset.mp hwj)
  have hdisj_SW : Disjoint (SW i) (SW j) := Finset.disjoint_left.mpr fun w hwi hwj ↦
    sliceAt_disjoint (Finset.nodup_toList W) hdW_le_Wlist hij
      (List.mem_toFinset.mp hwi) (List.mem_toFinset.mp hwj)
  have hcls : ∀ r, z ∈ L r →
      (z ∈ P' r ∧ z ∈ A) ∨ (z = b r ∧ z ∈ B_used) ∨ (z ∈ SB r ∧ z ∈ B_rem) ∨
      (z ∈ SW r ∧ z ∈ W) := fun r hw ↦ by
    rcases (hL_mem r z).mp hw with h0 | hB_in | hW_in
    · rcases List.mem_append.mp h0 with hP' | h2
      · exact .inl ⟨hP', hP_mem r z (hP'_sub r z hP')⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact h2.elim (fun h ↦ .inr (.inl ⟨h, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h.symm⟩⟩))
          (fun h ↦ (hzv h).elim)
    · exact .inr (.inr (.inl ⟨hB_in, hSB_sub r hB_in⟩))
    · exact .inr (.inr (.inr ⟨hW_in, hSW_sub r hW_in⟩))
  rcases hcls i hzi with ⟨hPi, hAi⟩ | ⟨rfl, hBi⟩ | ⟨hSBi, hBRi⟩ | ⟨hSWi, hWi⟩ <;>
    rcases hcls j hzj with ⟨hPj, hAj⟩ | ⟨heq, hBj⟩ | ⟨hSBj, hBRj⟩ | ⟨hSWj, hWj⟩
  all_goals first
    | exact hP_disj i j hij (hP'_sub i z hPi) (hP'_sub j z hPj)
    | exact hij (hb_inj heq)
    | exact (Finset.disjoint_left.mp hdisj_SB) hSBi hSBj
    | exact (Finset.disjoint_left.mp hdisj_SW) hSWi hSWj
    | exact hW_disj z hWj i (hP'_sub i z hPi)
    | exact hW_disj z hWi j (hP'_sub j z hPj)
    | exact (Finset.mem_sdiff.mp hBRj).2 hBi
    | exact (Finset.mem_sdiff.mp hBRi).2 hBj
    | exact (Finset.disjoint_left.mp hAB_disj) hAi (hB_used_sub hBj)
    | exact (Finset.disjoint_left.mp hAB_disj) hAi (Finset.mem_sdiff.mp hBRj).1
    | exact (Finset.disjoint_left.mp hAB_disj) hAj (hB_used_sub hBi)
    | exact (Finset.disjoint_left.mp hAB_disj) hAj (Finset.mem_sdiff.mp hBRi).1
    | exact (Finset.disjoint_left.mp hAB_disj) (hW_sub hWj) (hB_used_sub hBi)
    | exact (Finset.disjoint_left.mp hAB_disj) (hW_sub hWj) (Finset.mem_sdiff.mp hBRi).1
    | exact (Finset.disjoint_left.mp hAB_disj) (hW_sub hWi) (hB_used_sub hBj)
    | exact (Finset.disjoint_left.mp hAB_disj) (hW_sub hWi) (Finset.mem_sdiff.mp hBRj).1

/-- **Claim**: given nonnegative sizes `q : Fin t → ℕ` summing to at
least `2 * k ^ 2 + 2 * k + 4` (`2 ≤ k`), there exists an index `j : Fin t` such that either
both prefix `≤ j` and strict suffix `> j` sum to at least `k - 1`, or
`q j ≥ (∑ i, q i) - 2 * k + 4`. -/
theorem claim_two_cases {t k : ℕ} (hk : 2 ≤ k) (q : Fin t → ℕ)
    (hsum : 2 * k ^ 2 + 2 * k + 4 ≤ ∑ i : Fin t, q i) :
    ∃ j : Fin t,
      ((k - 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), q i) ∧
       (k - 1 ≤ ∑ i ∈ Finset.univ.filter (j < ·), q i)) ∨
      (∑ i : Fin t, q i) + 4 ≤ q j + 2 * k := by
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht_eq : t = 0 := by omega
    subst ht_eq; simp at hsum
  let S : Finset (Fin t) :=
    Finset.univ.filter (fun j : Fin t ↦ k - 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), q i)
  have hS_ne : S.Nonempty := by
    refine ⟨⟨t - 1, by omega⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hall : Finset.univ.filter (fun i : Fin t ↦ i ≤ ⟨t - 1, by omega⟩) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
    rw [hall]
    have hk2 : 8 ≤ 2 * k ^ 2 := by nlinarith
    omega
  let j : Fin t := S.min' hS_ne
  have hj_ge : k - 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), q i :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hlt_le : ∑ i ∈ Finset.univ.filter (· < j), q i ≤ k - 2 := by
    by_cases hj0 : j.1 = 0
    · have hemp : Finset.univ.filter (fun i : Fin t ↦ i < j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def]; omega
      rw [hemp, Finset.sum_empty]; omega
    · let j' : Fin t := ⟨j.1 - 1, by omega⟩
      have hj'_not : j' ∉ S := fun hmem ↦
        not_le_of_gt (show j' < j by simp only [j', Fin.lt_def]; omega) (Finset.min'_le S j' hmem)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj'_not
      have heq : Finset.univ.filter (fun i : Fin t ↦ i < j) =
          Finset.univ.filter (fun i : Fin t ↦ i ≤ j') := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, j']
        omega
      rw [heq]; omega
  by_cases hsuf : k - 1 ≤ ∑ i ∈ Finset.univ.filter (j < ·), q i
  · exact ⟨j, .inl ⟨hj_ge, hsuf⟩⟩
  · refine ⟨j, .inr ?_⟩
    have hsplit : ∑ i : Fin t, q i =
        (∑ i ∈ Finset.univ.filter (· < j), q i) + q j +
        ∑ i ∈ Finset.univ.filter (j < ·), q i := by
      have h1 : (Finset.univ : Finset (Fin t)) =
          Finset.univ.filter (· ≤ j) ∪ Finset.univ.filter (j < ·) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact le_or_gt i j
      have hdisj1 : Disjoint (Finset.univ.filter (· ≤ j)) (Finset.univ.filter (j < ·)) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦
          not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have h2 : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      calc ∑ i : Fin t, q i
          = ∑ i ∈ Finset.univ.filter (· ≤ j), q i + ∑ i ∈ Finset.univ.filter (j < ·), q i := by
            conv_lhs => rw [h1]; exact Finset.sum_union hdisj1
        _ = (q j + ∑ i ∈ Finset.univ.filter (· < j), q i) +
            ∑ i ∈ Finset.univ.filter (j < ·), q i := by rw [h2, Finset.sum_insert (by simp)]
        _ = (∑ i ∈ Finset.univ.filter (· < j), q i) + q j +
            ∑ i ∈ Finset.univ.filter (j < ·), q i := by ring
    omega

private lemma sum_max_le_sum_add {k : ℕ} (ℓ' : Fin (k - 1) → ℕ) :
    ∑ i : Fin (k - 1), max (ℓ' i) 2 ≤ (∑ i : Fin (k - 1), ℓ' i) + 2 * (k - 1) := by
  calc ∑ i : Fin (k - 1), max (ℓ' i) 2
      ≤ ∑ i : Fin (k - 1), (ℓ' i + 2) := Finset.sum_le_sum fun i _ ↦ by omega
    _ = (∑ i : Fin (k - 1), ℓ' i) + 2 * (k - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma sum_max_sub1_add {k : ℕ} (ℓ' : Fin (k - 1) → ℕ) :
    (∑ i : Fin (k - 1), max (ℓ' i - 1) 1) + (k - 1) = ∑ i : Fin (k - 1), max (ℓ' i) 2 := by
  calc (∑ i : Fin (k - 1), max (ℓ' i - 1) 1) + (k - 1)
      = ∑ i : Fin (k - 1), (max (ℓ' i - 1) 1 + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
    _ = ∑ i : Fin (k - 1), max (ℓ' i) 2 := Finset.sum_congr rfl fun i _ ↦ by omega

private lemma thm_d_spider_case2 [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (ℓ' : Fin (k - 1) → ℕ) {D₀ : Digraph V} {part : V → ι}
    (hD₀ : IsMonoC3FreeTournament D₀ part) {v : V} (hv_min : ∀ w, D₀.outDegree v ≤ D₀.outDegree w)
    {A B Mv A' : Finset V}
    (hA_mem : ∀ x, x ∈ A ↔ D₀.Adj v x) (hB_mem : ∀ x, x ∈ B ↔ D₀.Adj x v)
    (hA_card_eq : A.card = D₀.outDegree v) (hMv_le1 : Mv.card ≤ 1)
    (hAB_cov : ∀ w, w ∈ A ∨ w ∈ B ∨ w = v ∨ w ∈ Mv)
    (hB_bound : k ^ 2 + k + 2 ≤ B.card)
    (hAB_bound : (∑ i : Fin (k - 1), ℓ' i) + 2 * k ^ 2 + 2 * k + 4 ≤ A.card + B.card)
    (hA_bound : 2 * k ^ 2 + 2 * k + 5 ≤ A.card)
    (hA'_sub : A' ⊆ A) (hA'_ge : A.card - 1 ≤ A'.card) (hA'_card : 2 * k ^ 2 + 2 * k + 4 ≤ A'.card)
    {hnt_A' : ∃ a ∈ (A' : Set V), ∃ b ∈ (A' : Set V), part a ≠ part b}
    {p' : ℕ} (e' : (D₀.induce (A' : Set V)).SCC ≃ Fin (p' + 1)) {j : Fin (p' + 1)}
    (hbig : A'.card + 4 ≤ (e'.symm j).finset.card + 2 * k) :
    ∃ (u x y : V) (P : Fin (k - 1) → List V), DirectedTreeStar D₀ u x y P ℓ' := by
  classical
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  let D_A' : Digraph (A' : Set V) := D₀.induce (A' : Set V)
  have hD_A' := hD₀.induce (A' : Set V) hnt_A'
  let Qj_set : Set (A' : Set V) := (e'.symm j).carrier
  have hQj_card : Fintype.card Qj_set = (e'.symm j).finset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Qj_set])
  have hQj_ge4 : 4 ≤ (e'.symm j).finset.card := by omega
  have hnt_Qj : ∃ a ∈ Qj_set, ∃ b ∈ Qj_set,
      (⟨part a.1, a.1, a.2, rfl⟩ : {c : ι // ∃ w ∈ (A' : Set V), part w = c}) ≠
        ⟨part b.1, b.1, b.2, rfl⟩ := by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_ne_part_of_three_le_card hD_A' (by omega : 3 ≤ (e'.symm j).finset.card)
    exact ⟨a, by simpa [Qj_set] using ha, b, by simpa [Qj_set] using hb, hab⟩
  obtain ⟨C₀, hC₀, hC₀_len⟩ := lem_d_cycle_plus_a (hD_A'.induce Qj_set hnt_Qj) (by omega)
    (Digraph.isStronglyConnected_induce_scc (e'.symm j))
  let C : List V := (C₀.map Subtype.val).map Subtype.val
  have hC : D₀.IsDirectedCycle C := hC₀.map_subtypeVal.map_subtypeVal
  have hC_len : C.length = (e'.symm j).finset.card := by
    rw [List.length_map, List.length_map, hC₀_len, hQj_card]
  have hC_mem_A : ∀ z ∈ C, z ∈ A := fun z hz ↦ by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact hA'_sub w.2
  let h : ℕ := C.length
  have hh_ge : A'.card + 4 ≤ h + 2 * k := by
    change A'.card + 4 ≤ C.length + 2 * k; rw [hC_len]; exact hbig
  have hh_pos : 0 < h := by omega
  let target : ℕ := min h (∑ i : Fin (k - 1), max (ℓ' i - 1) 1)
  have hkle : k ≤ k ^ 2 := by nlinarith
  have hlo : ∑ _i : Fin (k - 1), 1 ≤ target := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      target, le_min_iff]
    refine ⟨by omega, ?_⟩
    calc k - 1 = ∑ _i : Fin (k - 1), 1 := by simp
      _ ≤ ∑ i : Fin (k - 1), max (ℓ' i - 1) 1 := Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
  obtain ⟨h_len, hh_len, hsh⟩ := exists_between_sum_eq (fun _ ↦ 1) (fun i ↦ max (ℓ' i - 1) 1)
    (fun _ ↦ le_max_right _ _) target hlo (min_le_right _ _)
  have hsh_le : ∑ i : Fin (k - 1), h_len i ≤ h := hsh ▸ min_le_left _ _
  let endIdx : Fin (k - 1) → ℕ := fun i ↦ sliceOffset h_len i + h_len i - 1
  by_cases hgood : ∃ s : Fin h, ∀ i : Fin (k - 1),
      k - 1 ≤ (B.filter (D₀.Adj (C[(s.1 + endIdx i) % h]'(Nat.mod_lt _ hh_pos)))).card
  · obtain ⟨s, hs⟩ := hgood
    let Cr : List V := C.rotate s.1
    have hCr : D₀.IsDirectedPath Cr := (hC.rotate s.1).isDirectedPath
    have hsh_Cr : ∑ i : Fin (k - 1), h_len i ≤ Cr.length := (List.length_rotate C s.1).symm ▸ hsh_le
    let Ps : Fin (k - 1) → List V := fun i ↦ sliceAt Cr h_len i
    have hPs_path : ∀ i, D₀.IsDirectedPath (Ps i) := fun i ↦
      ⟨fun hnil ↦ by
          have := congrArg List.length hnil
          rw [sliceAt_length hsh_Cr i, List.length_nil] at this
          have := (hh_len i).1; omega,
       sliceAt_nodup hCr.nodup h_len i, sliceAt_isChain hCr.isChain h_len i⟩
    have hPs_last : ∀ i, (Ps i).getLast (hPs_path i).ne_nil =
        C[(s.1 + endIdx i) % h]'(Nat.mod_lt _ hh_pos) := fun i ↦ by
      rw [sliceAt_getLast hsh_Cr i (by have := (hh_len i).1; omega)]
      simp only [Cr, List.getElem_rotate, endIdx]; congr 1; rw [Nat.add_comm]
    have hsum_merge : ∑ i : Fin (k - 1), max (ℓ' i) 2 ≤
        (∅ : Finset V).card + (∑ i : Fin (k - 1), (Ps i).length) + B.card := by
      have hlen_sum : ∑ i : Fin (k - 1), (Ps i).length = target :=
        (Finset.sum_congr rfl fun i _ ↦ sliceAt_length hsh_Cr i).trans hsh
      rw [Finset.card_empty, zero_add, hlen_sum]
      have hadd1 := sum_max_sub1_add ℓ'
      have hq_le := sum_max_le_sum_add ℓ'
      by_cases hbig_h : ∑ i : Fin (k - 1), max (ℓ' i - 1) 1 ≤ h
      · rw [show target = ∑ i : Fin (k - 1), max (ℓ' i - 1) 1 from min_eq_right hbig_h]
        omega
      · rw [show target = h from min_eq_left (le_of_not_ge hbig_h)]
        omega
    obtain ⟨x, y, L, hT⟩ := claim_merge hk hD₀ hA_mem hB_mem hPs_path
      (fun i z hz ↦ hC_mem_A z ((List.rotate_perm C s.1).subset (sliceAt_subset h_len i z hz)))
      (fun i j hij ↦ sliceAt_disjoint hCr.nodup hsh_Cr hij)
      (fun i ↦ by rw [sliceAt_length hsh_Cr i]; exact hh_len i)
      (fun i ↦ by
        rw [hPs_last i]
        have heq : (B.filter (D₀.Adj (C[(s.1 + endIdx i) % h]'(Nat.mod_lt _ hh_pos))) : Set V) =
            {b : V | b ∈ B ∧ D₀.Adj (C[(s.1 + endIdx i) % h]'(Nat.mod_lt _ hh_pos)) b} := by
          ext b; simp
        rw [← heq, Set.ncard_coe_finset]; exact hs i)
      (Finset.empty_subset A) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) hsum_merge hAB_bound (by omega)
    exact ⟨v, x, y, _, directedTreeStar_truncate hT (fun i ↦ le_max_left _ _)⟩
  · push Not at hgood
    let X : Finset (Fin h) := Finset.univ.filter fun α : Fin h ↦
      (B.filter (D₀.Adj (C[α.1]'α.2))).card ≤ k - 2
    have hX_lower : h ≤ (k - 1) * X.card := by
      have hex : ∀ s : Fin h, ∃ i : Fin (k - 1),
          (⟨(s.1 + endIdx i) % h, Nat.mod_lt _ hh_pos⟩ : Fin h) ∈ X := fun s ↦ by
        obtain ⟨i, hi⟩ := hgood s
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
      choose fi hfi using hex
      let g : Fin h → Fin (k - 1) × {α : Fin h // α ∈ X} := fun s ↦
        (fi s, ⟨⟨(s.1 + endIdx (fi s)) % h, Nat.mod_lt _ hh_pos⟩, hfi s⟩)
      have hg_inj : Function.Injective g := fun s₁ s₂ hEq ↦ by
        have hi_eq : fi s₁ = fi s₂ := congrArg Prod.fst hEq
        have hmod : (s₁.1 + endIdx (fi s₁)) % h = (s₂.1 + endIdx (fi s₂)) % h :=
          congrArg (fun p ↦ p.2.1.1) hEq
        rw [hi_eq] at hmod
        have hmeq : s₁.1 % h = s₂.1 % h := Nat.ModEq.add_right_cancel' (endIdx (fi s₂)) hmod
        exact Fin.ext ((Nat.mod_eq_of_lt s₁.2).symm.trans (hmeq.trans (Nat.mod_eq_of_lt s₂.2)))
      simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj
    let XV : Finset V := X.image fun α : Fin h ↦ C[α.1]'α.2
    have hXV_card : XV.card = X.card := Finset.card_image_of_injOn fun α _ β _ hEq ↦
      Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC.nodup) hEq))
    have hXV_sub : XV ⊆ A := fun z hz ↦ by
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hz; exact hC_mem_A _ (List.getElem_mem α.2)
    have hXV_ne : Nonempty (XV : Set V) := by
      have hpos : 0 < XV.card := by
        rw [hXV_card]; by_contra h0; have : X.card = 0 := by omega
        rw [this, mul_zero] at hX_lower; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos; exact ⟨⟨z, hz⟩⟩
    let H : Digraph (XV : Set V) := D₀.induce (XV : Set V)
    obtain ⟨z, -, hz_deg⟩ :=
      exists_min_outDegree_bound (D := H) (hD₀.multipartite.isOriented.induce _)
    obtain ⟨α, hαX, hα_eq⟩ := Finset.mem_image.mp z.2
    have hzB_le : (B.filter (D₀.Adj z.1)).card ≤ k - 2 := by
      rw [← hα_eq]; exact (Finset.mem_filter.mp hαX).2
    let outH : Finset V := XV.filter (D₀.Adj z.1)
    have houtH_eq : outH.card = H.outDegree z := by
      rw [outDegree_eq_card_filter]
      refine Finset.card_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).1⟩)
        (fun u hu ↦ by simp [H, (Finset.mem_filter.mp hu).2])
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨w.2, Digraph.induce_adj.mp
          (Finset.mem_filter.mp hw).2⟩, rfl⟩)
    have houtZ_sub : Finset.univ.filter (D₀.Adj z.1) ⊆
        outH ∪ (A \ XV) ∪ B.filter (D₀.Adj z.1) ∪ Mv := by
      intro u hu
      have hzu := (Finset.mem_filter.mp hu).2
      have hvz := (hA_mem z.1).mp (hXV_sub z.2)
      rcases hAB_cov u with huA | huB | rfl | huMv
      · by_cases huXV : u ∈ XV
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨huXV, hzu⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨huA, huXV⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huB, hzu⟩))
      · exact (hD₀.multipartite.isOriented.not_adj_symm hvz hzu).elim
      · exact Finset.mem_union_right _ huMv
    have hdeg_z_le : A.card ≤ H.outDegree z + (A.card - XV.card) + (k - 2) + Mv.card := by
      have hv_le_z : A.card ≤ (Finset.univ.filter (D₀.Adj z.1)).card := by
        rw [← outDegree_eq_card_filter, hA_card_eq]; exact hv_min z.1
      calc A.card
          ≤ (outH ∪ (A \ XV) ∪ B.filter (D₀.Adj z.1) ∪ Mv).card :=
            hv_le_z.trans (Finset.card_le_card houtZ_sub)
        _ ≤ (outH ∪ (A \ XV) ∪ B.filter (D₀.Adj z.1)).card + Mv.card := Finset.card_union_le _ _
        _ ≤ (outH ∪ (A \ XV)).card + (B.filter (D₀.Adj z.1)).card + Mv.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ outH.card + (A \ XV).card + (B.filter (D₀.Adj z.1)).card + Mv.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ H.outDegree z + (A.card - XV.card) + (k - 2) + Mv.card := by
            rw [houtH_eq, Finset.card_sdiff_of_subset hXV_sub]; omega
    have hXV_le_A : XV.card ≤ A.card := Finset.card_le_card hXV_sub
    have hcard_XV : Fintype.card (XV : Set V) = XV.card := Fintype.card_coe XV
    rw [hcard_XV] at hz_deg
    have hX_upper : X.card ≤ 2 * k - 3 := by omega
    have h_upper : h ≤ (k - 1) * (2 * k - 3) :=
      hX_lower.trans (Nat.mul_le_mul_left (k - 1) hX_upper)
    have hmul_eq : (k - 1) * (2 * k - 3) + 2 * k ≤ 2 * k ^ 2 + 2 * k + 4 := by
      zify [show 1 ≤ k by omega, show 3 ≤ 2 * k by omega]; nlinarith
    omega

private lemma thm_d_spider_sink [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (ℓ' : Fin (k - 1) → ℕ)
    {D₀ : Digraph V} {part : V → ι} (hD₀ : IsMonoC3FreeTournament D₀ part)
    (hn : (∑ i : Fin (k - 1), ℓ' i) + 2 * k ^ 2 + 2 * k + 6 ≤ Fintype.card V)
    (hout : ∀ v : V, 2 ≤ D₀.outDegree v) :
    ∃ (u x y : V) (P : Fin (k - 1) → List V), DirectedTreeStar D₀ u x y P ℓ' := by
  classical
  have : Nonempty V := hD₀.multipartite.nonempty
  obtain ⟨v, hv_min, hv_deg⟩ := exists_min_outDegree_bound hD₀.multipartite.isOriented
  let A : Finset V := Finset.univ.filter (D₀.Adj v)
  let B : Finset V := Finset.univ.filter (fun w ↦ D₀.Adj w v)
  let Mv : Finset V := Finset.univ.filter (fun w ↦ w ≠ v ∧ part w = part v)
  have hA_mem : ∀ x : V, x ∈ A ↔ D₀.Adj v x := fun x ↦ by simp [A]
  have hB_mem : ∀ x : V, x ∈ B ↔ D₀.Adj x v := fun x ↦ by simp [B]
  have hA_card_eq : A.card = D₀.outDegree v := (outDegree_eq_card_filter v).symm
  have hMv_le1 : Mv.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    simp only [Mv, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases monoC3_size_le_two hD₀ x y v (hx.2.trans hy.2.symm) hy.2 with h | h | h
    exacts [h, (hx.1 h).elim, (hy.1 h).elim]
  have hAB_cov : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w = v ∨ w ∈ Mv := fun w ↦ by
    by_cases hp : part w = part v
    · by_cases hwv : w = v
      · exact .inr (.inr (.inl hwv))
      · exact .inr (.inr (.inr (by simp [Mv, hwv, hp])))
    · rcases hD₀.multipartite.adj_or_adj_of_ne_part (Ne.symm hp) with hvw | hwv
      · exact .inl ((hA_mem w).mpr hvw)
      · exact .inr (.inl ((hB_mem w).mpr hwv))
  have hV_le : Fintype.card V ≤ A.card + B.card + 2 := by
    have hsub : (Finset.univ : Finset V) ⊆ A ∪ B ∪ insert v Mv := fun w _ ↦ by
      rcases hAB_cov w with h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · rw [h]; exact Finset.mem_union_right _ (Finset.mem_insert_self v Mv)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)
    have h1 : Fintype.card V ≤ (A ∪ B ∪ insert v Mv).card :=
      (Finset.card_univ (α := V)).symm ▸ Finset.card_le_card hsub
    have h2 := (Finset.card_union_le (A ∪ B) (insert v Mv)).trans
      (Nat.add_le_add_right (Finset.card_union_le A B) _)
    have h3 := Finset.card_insert_le v Mv
    omega
  have hB_bound : k ^ 2 + k + 2 ≤ B.card := by
    have h1 : 2 * A.card + 1 ≤ Fintype.card V := hA_card_eq ▸ hv_deg; omega
  by_cases hB_ge : ∑ i : Fin (k - 1), ℓ' i ≤ B.card
  · obtain ⟨P, hP, hP_len, hP_last, hP_mem⟩ := extend_path_by_finset hD₀
      (D₀.isDirectedPath_singleton v) B
      (fun s hs hmem ↦ hD₀.multipartite.isLoopless.not_adj_self v
        (List.mem_singleton.mp hmem ▸ (hB_mem s).mp hs))
      (fun s hs ↦ ⟨v, List.mem_cons_self, (hB_mem s).mp hs⟩)
    let PB : List V := P.dropLast
    have hP_eq : PB ++ [v] = P := by
      have hlast : P.getLast hP.ne_nil = v := by
        rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, hP_last]; rfl
      rw [← hlast]; exact List.dropLast_append_getLast hP.ne_nil
    have hPB_mem : ∀ z ∈ PB, z ∈ B := fun z hz ↦ by
      have hzv : z ≠ v := fun h ↦
        (List.nodup_append.mp (hP_eq ▸ hP.nodup)).2.2 z hz v List.mem_cons_self h
      exact ((hP_mem z).mp (hP_eq ▸ List.mem_append_left [v] hz)).resolve_left
        (fun h ↦ hzv (List.mem_singleton.mp h))
    have hA_ge2 : 2 ≤ A.card := hA_card_eq ▸ hout v
    obtain ⟨x, hxA, y, hyA, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦
      hD₀.multipartite.isOriented.not_adj_symm ((hA_mem z).mp hzA) ((hB_mem z).mp hzB)
    exact ⟨v, x, y, _, directedTreeStar_of_slice_append
      (hP.nodup.sublist (List.dropLast_sublist P)) hP.isChain.dropLast
      (by simpa [hP_len] using hB_ge)
      hxy ((hA_mem x).mp hxA) ((hA_mem y).mp hyA) hD₀.multipartite.isLoopless
      (fun hv ↦ hD₀.multipartite.isLoopless.not_adj_self v ((hB_mem v).mp (hPB_mem v hv)))
      (fun hx ↦ (Finset.disjoint_left.mp hAB_disj) hxA (hPB_mem x hx))
      (fun hy ↦ (Finset.disjoint_left.mp hAB_disj) hyA (hPB_mem y hy))
      (fun z hz ↦ (hB_mem z).mp (hPB_mem z hz))⟩
  · have hAB_bound : (∑ i : Fin (k - 1), ℓ' i) + 2 * k ^ 2 + 2 * k + 4 ≤ A.card + B.card := by omega
    have hA_bound : 2 * k ^ 2 + 2 * k + 5 ≤ A.card := by omega
    have hA'_ex : ∃ A' : Finset V, A' ⊆ A ∧ A.card - 1 ≤ A'.card ∧
        ((∀ x ∈ A', ∀ y ∈ A', x ≠ y → part x ≠ part y) ∨
         (∃ x₁ ∈ A', ∃ y₁ ∈ A', ∃ x₂ ∈ A', ∃ y₂ ∈ A',
            x₁ ≠ y₁ ∧ part x₁ = part y₁ ∧ x₂ ≠ y₂ ∧ part x₂ = part y₂ ∧ part x₁ ≠ part x₂)) := by
      by_cases htwo : ∃ x₁ ∈ A, ∃ y₁ ∈ A, ∃ x₂ ∈ A, ∃ y₂ ∈ A,
          x₁ ≠ y₁ ∧ part x₁ = part y₁ ∧ x₂ ≠ y₂ ∧ part x₂ = part y₂ ∧ part x₁ ≠ part x₂
      · exact ⟨A, Finset.Subset.refl A, Nat.sub_le _ _, .inr htwo⟩
      · by_cases hone : ∃ x₀ ∈ A, ∃ y₀ ∈ A, x₀ ≠ y₀ ∧ part x₀ = part y₀
        · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hp₀⟩ := hone
          refine ⟨A.erase x₀, Finset.erase_subset x₀ A,
            by rw [Finset.card_erase_of_mem hx₀], .inl fun x hx y hy hxy hp ↦ ?_⟩
          by_cases hpx : part x = part x₀
          · rcases monoC3_size_le_two hD₀ x y x₀ hp (hp.symm.trans hpx) with rfl | rfl | rfl
            exacts [hxy rfl, (Finset.mem_erase.mp hx).1 rfl, (Finset.mem_erase.mp hy).1 rfl]
          · exact htwo ⟨x₀, hx₀, y₀, hy₀, x, Finset.mem_of_mem_erase hx, y,
              Finset.mem_of_mem_erase hy, hxy₀, hp₀, hxy, hp, Ne.symm hpx⟩
        · push Not at hone; exact ⟨A, Finset.Subset.refl A, Nat.sub_le _ _, .inl hone⟩
    obtain ⟨A', hA'_sub, hA'_ge, hA'_struct⟩ := hA'_ex
    have hA'_card : 2 * k ^ 2 + 2 * k + 4 ≤ A'.card := by omega
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    have hnt_A' := exists_ne_part_of_three_le_card hD₀ (by omega : 3 ≤ A'.card)
    let D_A' : Digraph (A' : Set V) := D₀.induce (A' : Set V)
    have hD_A' := hD₀.induce (A' : Set V) hnt_A'
    obtain ⟨p', e', hord', -, -⟩ := exists_scc_decomposition_monoC3Free hD_A'
    have h_struct_A' :
        (∀ ⦃x y : (A' : Set V)⦄, x ≠ y → part x.1 = part y.1 →
          x ∈ (e'.symm 0).carrier ∧ y ∈ (e'.symm 0).carrier) ∧
        (∀ ⦃i j : Fin (p' + 1)⦄, i < j →
          ∀ ⦃x : (A' : Set V)⦄, x ∈ (e'.symm j).carrier →
          ∀ ⦃y : (A' : Set V)⦄, y ∈ (e'.symm i).carrier → D_A'.Adj x y) := by
      rcases hA'_struct with htourn_part |
          ⟨x₁, hx₁, y₁, hy₁, x₂, hx₂, y₂, hy₂, h1, hp1, h2, hp2, h12⟩
      · refine ⟨fun x y hxy hp ↦
            (htourn_part x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h)) hp).elim,
          fun i j hij x hx y hy ↦ ?_⟩
        have hxy : x.1 ≠ y.1 := fun heq ↦ hij.ne <| e'.symm.injective <|
          (Digraph.SCC.mem_carrier.mp hy).symm.trans
            ((congrArg D_A'.toSCC (Subtype.ext heq)).symm.trans (Digraph.SCC.mem_carrier.mp hx))
        exact Digraph.induce_adj.mpr
          ((hD₀.multipartite.adj_iff_not_adj (htourn_part x.1 x.2 y.1 y.2 hxy)).mpr fun hyx ↦
            hord' hij hy hx (Digraph.induce_adj.mpr hyx))
      · obtain ⟨hsink2', -, hdj'⟩ := lem_d_cycle_plus_d hD_A' e' hord'
          ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩, ⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩,
            fun h ↦ h1 (congrArg Subtype.val h), Subtype.ext hp1,
            fun h ↦ h2 (congrArg Subtype.val h), Subtype.ext hp2,
            fun h ↦ h12 (congrArg Subtype.val h)⟩
        exact ⟨fun x y hxy hp ↦ hsink2' hxy (Subtype.ext hp), hdj'⟩
    let qsz : Fin (p' + 1) → ℕ := fun i ↦ (e'.symm i).finset.card
    have hqsz_sum : ∑ i : Fin (p' + 1), qsz i = A'.card := by
      have : Fintype D_A'.SCC := Fintype.ofEquiv (Fin (p' + 1)) e'.symm
      have hcardA' : Fintype.card (A' : Set V) = A'.card := Fintype.card_coe A'
      rw [← hcardA', ← Digraph.SCC.sum_card_finset (D := D_A')]
      exact Equiv.sum_comp e'.symm (fun C : D_A'.SCC ↦ C.finset.card)
    obtain ⟨j, ⟨hpre_ge, hsuf_ge⟩ | hbig⟩ := claim_two_cases hk qsz (hqsz_sum.symm ▸ hA'_card)
    · -- Case 1: prefix `≤ j` and suffix `> j` each have size `≥ k - 1`
      obtain ⟨P_sub, hP_sub, hP_sub_mem⟩ := exists_ham_path_of_scc_prefix hD_A' e'
        (fun x y hxy hp ↦ h_struct_A'.1 hxy (congrArg Subtype.val hp)) h_struct_A'.2 j
      let P : List V := P_sub.map Subtype.val
      have hP : D₀.IsDirectedPath P := hP_sub.map_subtypeVal
      let Sj : Finset V := Finset.univ.filter fun z : V ↦
        ∃ hz : z ∈ A', e' (D_A'.toSCC ⟨z, hz⟩) ≤ j
      let W : Finset V := Finset.univ.filter fun z : V ↦
        ∃ hz : z ∈ A', j < e' (D_A'.toSCC ⟨z, hz⟩)
      have hP_mem_Sj : ∀ z : V, z ∈ P ↔ z ∈ Sj := fun z ↦ by
        simp only [P, List.mem_map, Sj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨w, hw⟩, hwP, h⟩ ↦ h ▸ ⟨hw, (hP_sub_mem ⟨w, hw⟩).mp hwP⟩,
          fun ⟨hz, hle⟩ ↦ ⟨⟨z, hz⟩, (hP_sub_mem ⟨z, hz⟩).mpr hle, rfl⟩⟩
      have hSj_card : Sj.card = ∑ i ∈ Finset.univ.filter (· ≤ j), qsz i := by
        rw [← card_filter_scc_eq_sum e' (· ≤ j)]
        refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2,
            (Finset.mem_filter.mp hw).2⟩, rfl⟩)
      have hW_card : W.card = ∑ i ∈ Finset.univ.filter (j < ·), qsz i := by
        rw [← card_filter_scc_eq_sum e' (j < ·)]
        refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2,
            (Finset.mem_filter.mp hw).2⟩, rfl⟩)
      have hP_len_eq : P.length = Sj.card := by
        rw [← List.toFinset_card_of_nodup hP.nodup]
        congr 1; ext z; rw [List.mem_toFinset]; exact hP_mem_Sj z
      have hSjW_sum : Sj.card + W.card = A'.card := by
        rw [hSj_card, hW_card, ← hqsz_sum, ← Finset.sum_union]
        · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact le_or_gt i j
        · exact Finset.disjoint_left.mpr fun i h1 h2 ↦
            not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hW_adj_Sj : ∀ w ∈ W, ∀ z ∈ Sj, D₀.Adj w z := fun w hw z hz ↦ by
        obtain ⟨hwA', hwg⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨hzA', hzl⟩ := (Finset.mem_filter.mp hz).2
        exact Digraph.induce_adj.mp (h_struct_A'.2 (lt_of_le_of_lt hzl hwg)
          (Digraph.SCC.mem_carrier.mpr (e'.symm_apply_apply _).symm)
          (Digraph.SCC.mem_carrier.mpr (e'.symm_apply_apply _).symm))
      have hdeg_Sj : ∀ z ∈ Sj, k - 1 ≤ ({b : V | b ∈ B ∧ D₀.Adj z b}).ncard := fun z hz ↦ by
        have hvz := (hA_mem z).mp (hA'_sub (Finset.mem_filter.mp hz).2.1)
        have houtZ_sub : Finset.univ.filter (D₀.Adj z) ⊆
            B.filter (D₀.Adj z) ∪ Sj.erase z ∪ (A \ A') ∪ Mv := by
          intro u hu
          have hzu := (Finset.mem_filter.mp hu).2
          have huz_ne : u ≠ z := (hD₀.multipartite.isLoopless.ne_of_adj hzu).symm
          rcases hAB_cov u with huA | huB | rfl | huMv
          · by_cases huA' : u ∈ A'
            · by_cases hle : e' (D_A'.toSCC ⟨u, huA'⟩) ≤ j
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_erase.mpr ⟨huz_ne, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, huA', hle⟩⟩)))
              · exact (hD₀.multipartite.isOriented.not_adj_symm hzu (hW_adj_Sj u
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA', lt_of_not_ge hle⟩) z hz)).elim
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨huA, huA'⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨huB, hzu⟩)))
          · exact (hD₀.multipartite.isOriented.not_adj_symm hvz hzu).elim
          · exact Finset.mem_union_right _ huMv
        have hcard_le : D₀.outDegree z ≤
            (B.filter (D₀.Adj z)).card + (Sj.card - 1) + (A.card - A'.card) + Mv.card := by
          rw [outDegree_eq_card_filter]
          calc (Finset.univ.filter (D₀.Adj z)).card
              ≤ (B.filter (D₀.Adj z) ∪ Sj.erase z ∪ (A \ A') ∪ Mv).card :=
                Finset.card_le_card houtZ_sub
            _ ≤ (B.filter (D₀.Adj z) ∪ Sj.erase z ∪ (A \ A')).card + Mv.card :=
                Finset.card_union_le _ _
            _ ≤ (B.filter (D₀.Adj z) ∪ Sj.erase z).card + (A \ A').card + Mv.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ (B.filter (D₀.Adj z)).card + (Sj.erase z).card + (A \ A').card + Mv.card :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
            _ = (B.filter (D₀.Adj z)).card + (Sj.card - 1) + (A.card - A'.card) + Mv.card := by
                rw [Finset.card_erase_of_mem hz, Finset.card_sdiff_of_subset hA'_sub]
        have hv_le_z : A.card ≤ D₀.outDegree z := hA_card_eq ▸ hv_min z
        have hSj_pos : 1 ≤ Sj.card := Finset.card_pos.mpr ⟨z, hz⟩
        have hA'_le_A : A'.card ≤ A.card := Finset.card_le_card hA'_sub
        have hflt : k - 1 ≤ (B.filter (D₀.Adj z)).card := by omega
        have heq : (B.filter (D₀.Adj z) : Set V) = {b : V | b ∈ B ∧ D₀.Adj z b} := by ext b; simp
        rwa [← heq, Set.ncard_coe_finset]
      let target : ℕ := min P.length (∑ i : Fin (k - 1), max (ℓ' i - 1) 1)
      have hlo : ∑ _i : Fin (k - 1), 1 ≤ target := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          target, le_min_iff]
        refine ⟨by omega, ?_⟩
        calc k - 1 = ∑ _i : Fin (k - 1), 1 := by simp
          _ ≤ ∑ i : Fin (k - 1), max (ℓ' i - 1) 1 := Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
      obtain ⟨h_len, hh_len, hsh⟩ := exists_between_sum_eq (fun _ ↦ 1)
        (fun i ↦ max (ℓ' i - 1) 1) (fun _ ↦ le_max_right _ _) target hlo (min_le_right _ _)
      have hsh_le : ∑ i : Fin (k - 1), h_len i ≤ P.length := hsh ▸ min_le_left _ _
      let Ps : Fin (k - 1) → List V := fun i ↦ sliceAt P h_len i
      have hPs_path : ∀ i, D₀.IsDirectedPath (Ps i) := fun i ↦
        ⟨fun hnil ↦ by
            have := congrArg List.length hnil
            rw [sliceAt_length hsh_le i, List.length_nil] at this
            have := (hh_len i).1; omega,
         sliceAt_nodup hP.nodup h_len i, sliceAt_isChain hP.isChain h_len i⟩
      have hPs_Sj : ∀ i, ∀ z ∈ Ps i, z ∈ Sj := fun i z hz ↦
        (hP_mem_Sj z).mp (sliceAt_subset h_len i z hz)
      have hsum_merge : ∑ i : Fin (k - 1), max (ℓ' i) 2 ≤
          W.card + (∑ i : Fin (k - 1), (Ps i).length) + B.card := by
        have hlen_sum : ∑ i : Fin (k - 1), (Ps i).length = target :=
          (Finset.sum_congr rfl fun i _ ↦ sliceAt_length hsh_le i).trans hsh
        rw [hlen_sum]
        have hadd1 := sum_max_sub1_add ℓ'
        have hq_le := sum_max_le_sum_add ℓ'
        by_cases hP_big : ∑ i : Fin (k - 1), max (ℓ' i - 1) 1 ≤ P.length
        · rw [show target = ∑ i : Fin (k - 1), max (ℓ' i - 1) 1 from min_eq_right hP_big]
          omega
        · rw [show target = P.length from min_eq_left (le_of_not_ge hP_big)]
          omega
      obtain ⟨x, y, L, hT⟩ := claim_merge hk hD₀ hA_mem hB_mem hPs_path
        (fun i z hz ↦ hA'_sub (Finset.mem_filter.mp (hPs_Sj i z hz)).2.1)
        (fun i j hij ↦ sliceAt_disjoint hP.nodup hsh_le hij)
        (fun i ↦ by rw [sliceAt_length hsh_le i]; exact hh_len i)
        (fun i ↦ hdeg_Sj _ (hPs_Sj i _ (List.getLast_mem (hPs_path i).ne_nil)))
        (fun z hz ↦ hA'_sub (Finset.mem_filter.mp hz).2.1)
        (fun w hw i hwP ↦ not_lt_of_ge (Finset.mem_filter.mp (hPs_Sj i w hwP)).2.2
          (Finset.mem_filter.mp hw).2.2)
        (fun w hw i z hz ↦ hW_adj_Sj w hw z (hPs_Sj i z hz))
        hsum_merge hAB_bound (by omega)
      exact ⟨v, x, y, _, directedTreeStar_truncate hT (fun i ↦ le_max_left _ _)⟩
    · -- Case 2: some SCC `Q_j` has size `≥ |A'| - 2k + 4`
      exact thm_d_spider_case2 hk ℓ' hD₀ hv_min hA_mem hB_mem hA_card_eq hMv_le1 hAB_cov
        hB_bound hAB_bound hA_bound hA'_sub hA'_ge hA'_card (hnt_A' := hnt_A') e'
        (hqsz_sum ▸ hbig)

/-- **Theorem**: for `k ≥ 2` and leg lengths `ℓ : Fin (k - 1) → ℕ` with
`ℓ₂ ≥ ℓ₃ ≥ ⋯ ≥ ℓ_k ≥ 1`, every finite mono-$C_3$-free tournament `D` on at least
`∑ i, ℓ i + 2 * k ^ 2 + 2 * k + 6` vertices with minimum out-degree at least `2` contains a
directed tree star $T^*_{\ell_2, \dots, \ell_k}$. -/
theorem thm_d_spider [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (ℓ : Fin (k - 1) → ℕ) (_hℓ_pos : ∀ i, 1 ≤ ℓ i)
    (_hℓ_mono : ∀ i j : Fin (k - 1), i ≤ j → ℓ j ≤ ℓ i)
    {D : Digraph V} {part : V → ι} (hD : IsMonoC3FreeTournament D part)
    (hn : (∑ i : Fin (k - 1), ℓ i) + 2 * k ^ 2 + 2 * k + 6 ≤ Fintype.card V)
    (hout : ∀ v : V, 2 ≤ D.outDegree v) :
    ∃ (u x y : V) (P : Fin (k - 1) → List V), DirectedTreeStar D u x y P ℓ := by
  classical
  obtain ⟨p, e, hord, -, hsink⟩ := exists_scc_decomposition_monoC3Free hD
  let S₀ : Set V := (e.symm 0).carrier
  let U : Set V := {v : V | v ∉ S₀}
  have hU_struct : (D.induce U).IsTournament ∧
      ∀ ⦃u : V⦄, u ∉ S₀ → ∀ ⦃w : V⦄, w ∈ S₀ → D.Adj u w := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hU_empty : ∀ v : V, v ∈ S₀ := fun v ↦ by
        change D.toSCC v = e.symm 0
        exact e.injective (Fin.ext (by
          have h1 := (e (D.toSCC v)).2; have h2 := (e (e.symm 0)).2; omega))
      refine ⟨?_, fun u hu ↦ (hu (hU_empty u)).elim⟩
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
      exact ⟨hD.multipartite.isLoopless.induce U, fun u ↦ (u.2 (hU_empty u.1)).elim⟩
    · obtain ⟨-, htourn, hdj⟩ := lem_d_cycle_plus_b hD e hord hp
        (fun v ↦ by have := hout v; omega)
      refine ⟨htourn, fun u hu w hw ↦ ?_⟩
      have hj0 : e (D.toSCC u) ≠ 0 := fun h0 ↦ hu <| by
        rw [show S₀ = (e.symm 0).carrier from rfl, Digraph.SCC.mem_carrier]
        exact e.injective (h0.trans (e.apply_symm_apply 0).symm)
      exact hdj (Fin.pos_of_ne_zero hj0) (by simp) hw
  have hcard_split : Fintype.card S₀ + Fintype.card {v : V // v ∉ S₀} = Fintype.card V := by
    have h1 : Fintype.card {v : V // v ∉ S₀} = Fintype.card V - Fintype.card S₀ := by
      convert Fintype.card_subtype_compl (· ∈ S₀)
    have h2 : Fintype.card S₀ ≤ Fintype.card V := by
      convert Fintype.card_subtype_le (· ∈ S₀)
    omega
  by_cases hU_ge : ∑ i : Fin (k - 1), ℓ i ≤ Fintype.card {v : V // v ∉ S₀}
  · obtain ⟨l, hl_nd, -, hl_len, hl_chain⟩ := hU_struct.1.exists_hamiltonian_chain
    let lV : List V := l.map Subtype.val
    have hlV_len : lV.length = Fintype.card {v : V // v ∉ S₀} := by
      rw [List.length_map, hl_len]; exact Fintype.card_congr (Equiv.refl _)
    have hlV_mem : ∀ z ∈ lV, z ∉ S₀ := fun z hz ↦ by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz; exact w.2
    obtain ⟨v₀, hv₀⟩ := (e.symm 0).carrier_nonempty
    have houtV₀_card : 2 ≤ (Finset.univ.filter (D.Adj v₀)).card :=
      outDegree_eq_card_filter (D := D) v₀ ▸ hout v₀
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (D.Adj v₀)).card)
    have hv₀x := (Finset.mem_filter.mp hx).2
    have hv₀y := (Finset.mem_filter.mp hy).2
    exact ⟨v₀, x, y, _, directedTreeStar_of_slice_append (hl_nd.map Subtype.val_injective)
      (by rw [List.isChain_map]; exact hl_chain.imp fun _ _ h ↦ Digraph.induce_adj.mp h)
      (hlV_len.symm ▸ hU_ge) hxy hv₀x hv₀y hD.multipartite.isLoopless
      (fun h ↦ hlV_mem v₀ h hv₀)
      (fun h ↦ hlV_mem x h (hsink.mem_carrier_of_adj hv₀ hv₀x))
      (fun h ↦ hlV_mem y h (hsink.mem_carrier_of_adj hv₀ hv₀y))
      (fun z hz ↦ hU_struct.2 (hlV_mem z hz) hv₀)⟩
  · have hU_lt : Fintype.card {v : V // v ∉ S₀} < ∑ i : Fin (k - 1), ℓ i := lt_of_not_ge hU_ge
    obtain ⟨ℓ', hℓ'_bnd, hℓ'_sum⟩ := exists_between_sum_eq (fun _ ↦ 0) ℓ
      (fun _ ↦ Nat.zero_le _) ((∑ i : Fin (k - 1), ℓ i) - Fintype.card {v : V // v ∉ S₀})
      (by simp) (Nat.sub_le _ _)
    have hℓ'_add : (∑ i : Fin (k - 1), ℓ' i) + Fintype.card {v : V // v ∉ S₀} =
        ∑ i : Fin (k - 1), ℓ i := by omega
    obtain ⟨w₀, hw₀⟩ := (e.symm 0).carrier_nonempty
    have hw₀_pos : 0 < D.outDegree w₀ := by have := hout w₀; omega
    obtain ⟨w₁, hw₀₁⟩ := Digraph.outDegree_pos_iff.mp hw₀_pos
    have hnt0 : ∃ a ∈ S₀, ∃ b ∈ S₀, part a ≠ part b :=
      ⟨w₀, hw₀, w₁, hsink.mem_carrier_of_adj hw₀ hw₀₁, hD.multipartite.ne_part_of_adj hw₀₁⟩
    have hout₀ : ∀ w : S₀, 2 ≤ (D.induce S₀).outDegree w := fun w ↦ by
      have heq : (D.induce S₀).outDegree w = D.outDegree w.1 := by
        rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
        refine Finset.card_bij (fun z _ ↦ z.1)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Digraph.induce_adj.mp (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ⟨⟨z, hsink.mem_carrier_of_adj w.2 (Finset.mem_filter.mp hz).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Digraph.induce_adj.mpr (Finset.mem_filter.mp hz).2⟩, rfl⟩)
      rw [heq]; exact hout w.1
    obtain ⟨u, x, y, P', hT'⟩ := thm_d_spider_sink hk ℓ' (hD.induce S₀ hnt0) (by omega) hout₀
    obtain ⟨P, hT⟩ := claim_d_2 hU_struct.1 hU_struct.2 (fun i ↦ (hℓ'_bnd i).2) hℓ'_add hT'
    exact ⟨u.1, x.1, y.1, P, hT⟩

end DirectedSpider

end Papers.arxiv_2403_09082
