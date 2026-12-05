module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.HamiltonianPath
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

/-!
# Hamiltonian Cycles in Horadam Cubes: Even `a` (Theorems 13 and 14)

This module formalizes Theorems 13 and 14 from Section 8 of Luka Podrug, *"Horadam cubes"*
(`arXiv:2410.03193v1`), under standard Lean axioms:

* **Theorem 13 (`isHamiltonian_horadamCube_even_even`)**: when `a` and `b` are even with `2 ≤ a`
  (including `b = 0`), $\Pi^{a,b}_n$ is Hamiltonian for every `3 ≤ n`, proved at `b = 0` via
  $\Pi^{a,0}_n \simeq_g P_a^{\square n}$ (`isHamiltonian_horadamCube_even_zero`) and for `2 ≤ b`
  by splicing grid-comb cycles `boxProdEvenCycle` on $P_a \square \Pi^{a,b}_{n-1}$ and
  $P_b \square \Pi^{a,b}_{n-2}$;
* **Theorem 14 (`isHamiltonian_horadamCube_even_odd`)**: when `a` is even (`2 ≤ a`) and `b` is
  odd, $\Pi^{a,b}_n$ is Hamiltonian for every odd `3 ≤ n` (handling both `b = 1` and `b ≥ 3`),
  proved by induction over odd `n` maintaining `horadamCanonEdge a b n`;
* **Near-Hamiltonian cycles (`exists_nearHamiltonianCycle_horadamCube_even_odd`)**: when `a` is
  even (`2 ≤ a`), `b` is odd, and `4 ≤ n` is even, $\Pi^{a,b}_n$ admits a cycle of length
  $s^{a,b}_n - 1$ visiting all vertices except one, as observed in the proof of Theorem 14.

## Main declarations

* `Papers.arxiv_2410_03193.isHamiltonian_horadamCube_even_even`
* `Papers.arxiv_2410_03193.exists_isHamiltonianCycle_horadamCube_even_odd`
* `Papers.arxiv_2410_03193.isHamiltonian_horadamCube_even_odd`
* `Papers.arxiv_2410_03193.exists_nearHamiltonianCycle_horadamCube_even_odd`

## Source correspondence

Corresponds to Section 8, Theorem 13, Figure
`\label{fig:Hamil_cycle_in_Pi_4^{2,2}}`, and Theorem 14
(`main.tex`, `arXiv:2410.03193v1`, lines 1120–1207).

## Formalization notes

Section 2 (`main.tex` line 112) introduces $a, b \ge 0$ without explicitly stating $a \ge 1$ in
Theorem 13 (`\label{tm: Hor_Ham_cycle_a_even_b_even}`, line 1120) or Theorem 14
(`\label{tm:Hor_Ham_cycle_a_even_b_odd}`, line 1202). When $a = 0$, $\Pi^{0,2}_3$ and
$\Pi^{0,1}_3$ have $s^{0,b}_3 = 0$ vertices and are empty, hence not Hamiltonian. We state
Theorems 13 and 14 with the genuine bound `2 ≤ a` (with `Even a`), keeping `b = 0` covered in
Theorem 13 (`Odd b` in Theorem 14 already ensures `1 ≤ b`).
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Embedding, edge, and walk-folding helpers -/

private lemma headSingleProd_eq {a b n : ℕ} (x : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamHeadSingleProdEmb a b n (x, w) = horadamHeadSingleEmb x w := by
  rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply]

private lemma headPairProd_eq {a b n : ℕ} (y : Fin b) (w : HoradamVertex a b n) :
    horadamHeadPairProdEmb a b n (y, w) = horadamHeadPairEmb y w := by
  rw [horadamHeadPairProdEmb_apply, horadamHeadPairEmb_apply]

private lemma horadamHeadSingleEmb_eq_iff {a b n : ℕ} {x₁ x₂ : Fin a}
    {w₁ w₂ : HoradamVertex a b (n + 1)} :
    horadamHeadSingleEmb x₁ w₁ = horadamHeadSingleEmb x₂ w₂ ↔ x₁ = x₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have hde := congrArg (horadamVertexDecompEquiv a b n) h
    rw [horadamHeadSingleEmb_apply, horadamHeadSingleEmb_apply,
      horadamVertexDecompEquiv_apply_consSingle,
      horadamVertexDecompEquiv_apply_consSingle] at hde
    exact Prod.ext_iff.mp (Sum.inl.inj hde)
  · rintro ⟨rfl, rfl⟩; rfl

private lemma horadamHeadPairEmb_eq_iff {a b n : ℕ} {y₁ y₂ : Fin b}
    {w₁ w₂ : HoradamVertex a b n} :
    horadamHeadPairEmb y₁ w₁ = horadamHeadPairEmb y₂ w₂ ↔ y₁ = y₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have hde := congrArg (horadamVertexDecompEquiv a b n) h
    rw [horadamHeadPairEmb_apply, horadamHeadPairEmb_apply,
      horadamVertexDecompEquiv_apply_consPair,
      horadamVertexDecompEquiv_apply_consPair] at hde
    have hpr := Prod.ext_iff.mp (Sum.inr.inj hde)
    have hfst := congrArg Fin.val hpr.1
    dsimp only at hfst
    exact ⟨Fin.ext (by omega), hpr.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma headSingle_ne_headPair {a b n : ℕ} (x : Fin a) (w₁ : HoradamVertex a b (n + 1))
    (y : Fin b) (w₂ : HoradamVertex a b n) :
    horadamHeadSingleEmb x w₁ ≠ horadamHeadPairEmb y w₂ := by
  intro h
  have hde := congrArg (horadamVertexDecompEquiv a b n) h
  rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
    horadamVertexDecompEquiv_apply_consSingle, horadamVertexDecompEquiv_apply_consPair] at hde
  exact Sum.inl_ne_inr hde

private lemma adj_headZeroLast_headPairZero {a b m : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (w : HoradamVertex a b (m + 1)) :
    (horadamCube a b (m + 3)).Adj
      (horadamHeadSingleEmb ⟨0, ha1⟩
        (horadamHeadSingleEmb ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w))
      (horadamHeadPairEmb ⟨0, hb1⟩ w) := by
  rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
    horadamCube_consSingle_adj_consPair_iff ha1 hb1, horadamHeadSingleEmb_apply]
  exact ⟨rfl, rfl, rfl⟩

private def pathGraphShiftEmb (k m n : ℕ) (h : k + m ≤ n) : pathGraph m ↪g pathGraph n where
  toFun i := ⟨k + i.val, by omega⟩
  inj' _ _ hij := Fin.ext (by have := congrArg Fin.val hij; dsimp only at this; omega)
  map_rel_iff' {i j} := by
    simp only [pathGraph_adj]
    change (k + i.val) + 1 = k + j.val ∨ (k + j.val) + 1 = k + i.val ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
    omega

private def boxProdEmbLeft {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ↪g G₂) (H : SimpleGraph W) : (G₁ □ H) ↪g (G₂ □ H) where
  toFun p := (e p.1, p.2)
  inj' _ _ h := Prod.ext (e.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  map_rel_iff' {p q} := by
    rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    change (G₂ □ H).Adj (e x, y) (e x', y') ↔ (G₁ □ H).Adj (x, y) (x', y')
    simp only [boxProd_adj, e.map_rel_iff, e.injective.eq_iff]

private def pairFoldLastSingleFun (a b k : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (p : Fin 2 × HoradamVertex a b (k + 1)) : HoradamVertex a b (k + 3) :=
  if p.1.val = 0 then
    horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
      (horadamHeadSingleEmb (a := a) (b := b) (n := k)
        ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ p.2)
  else
    horadamHeadPairEmb (a := a) (b := b) (n := k + 1) ⟨0, hb1⟩ p.2

private def pairFoldLastSingleEmb (a b k : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) :
    (pathGraph 2 □ horadamCube a b (k + 1)) ↪g horadamCube a b (k + 3) where
  toFun := pairFoldLastSingleFun a b k ha1 hb1
  inj' p₁ p₂ hp := by
    rcases p₁ with ⟨i₁, w₁⟩
    rcases p₂ with ⟨i₂, w₂⟩
    have hp' :
        (if i₁.val = 0 then
          horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
            (horadamHeadSingleEmb (a := a) (b := b) (n := k)
              ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁)
        else horadamHeadPairEmb (a := a) (b := b) (n := k + 1) ⟨0, hb1⟩ w₁) =
        (if i₂.val = 0 then
          horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
            (horadamHeadSingleEmb (a := a) (b := b) (n := k)
              ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₂)
        else horadamHeadPairEmb (a := a) (b := b) (n := k + 1) ⟨0, hb1⟩ w₂) := hp
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
    · rw [ite_eq_left h1, ite_eq_left h2, horadamHeadSingleEmb_eq_iff,
        horadamHeadSingleEmb_eq_iff] at hp'
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      exact Prod.ext hi12 hp'.2.2
    · rw [ite_eq_left h1, ite_eq_right h2] at hp'
      exact False.elim (headSingle_ne_headPair _ _ _ _ hp')
    · rw [ite_eq_right h1, ite_eq_left h2] at hp'
      exact False.elim (headSingle_ne_headPair _ _ _ _ hp'.symm)
    · rw [ite_eq_right h1, ite_eq_right h2, horadamHeadPairEmb_eq_iff] at hp'
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      exact Prod.ext hi12 hp'.2
  map_rel_iff' {p₁ p₂} := by
    rcases p₁ with ⟨i₁, w₁⟩
    rcases p₂ with ⟨i₂, w₂⟩
    change (horadamCube a b (k + 3)).Adj (pairFoldLastSingleFun a b k ha1 hb1 (i₁, w₁))
        (pairFoldLastSingleFun a b k ha1 hb1 (i₂, w₂)) ↔
      (pathGraph 2 □ horadamCube a b (k + 1)).Adj (i₁, w₁) (i₂, w₂)
    dsimp only [pairFoldLastSingleFun]
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
    · rw [ite_eq_left h1, ite_eq_left h2]
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      subst hi12
      have hnot : ¬(pathGraph 2).Adj i₁ i₁ := (pathGraph 2).loopless.irrefl i₁
      simp only [boxProd_adj, hnot, false_and, and_true, false_or]
      rw [(horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩).map_rel_iff,
        (horadamHeadSingleEmb (a := a) (b := b) (n := k)
          ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩).map_rel_iff]
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hne : i₁ ≠ i₂ := Fin.ne_of_val_ne (by omega)
      have hadj : (pathGraph 2).Adj i₁ i₂ := pathGraph_adj.mpr (Or.inl (by omega))
      simp only [boxProd_adj, hne, hadj, true_and, and_false, or_false]
      rw [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamCube_consSingle_adj_consPair_iff ha1 hb1]
      simp only [true_and]
      constructor
      · intro heq
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₂] at heq
        exact (horadamHeadSingleEmb (a := a) (b := b) (n := k)
          ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩).injective heq
      · rintro rfl
        exact horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁
    · rw [ite_eq_right h1, ite_eq_left h2]
      have hne : i₁ ≠ i₂ := Fin.ne_of_val_ne (by omega)
      have hadj : (pathGraph 2).Adj i₁ i₂ := pathGraph_adj.mpr (Or.inr (by omega))
      simp only [boxProd_adj, hne, hadj, true_and, and_false, or_false]
      rw [adj_comm, horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply,
        horadamCube_consSingle_adj_consPair_iff ha1 hb1]
      simp only [true_and]
      constructor
      · intro heq
        rw [← horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁] at heq
        exact ((horadamHeadSingleEmb (a := a) (b := b) (n := k)
          ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩).injective heq).symm
      · rintro rfl
        exact horadamHeadSingleEmb_apply ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩ w₁
    · rw [ite_eq_right h1, ite_eq_right h2]
      have hi12 : i₁ = i₂ := Fin.ext (by omega)
      subst hi12
      have hnot : ¬(pathGraph 2).Adj i₁ i₁ := (pathGraph 2).loopless.irrefl i₁
      simp only [boxProd_adj, hnot, false_and, and_true, false_or]
      rw [(horadamHeadPairEmb (a := a) (b := b) (n := k + 1) ⟨0, hb1⟩).map_rel_iff]

private lemma walk_map_comp_eq {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (f : G₁ →g G₂) (g : G₂ →g G₃) (h : G₁ →g G₃)
    (heq : ∀ x, g (f x) = h x) {u v : V₁} (p : G₁.Walk u v) :
    ((p.map f).map g).copy (heq u) (heq v) = p.map h := by
  apply Walk.ext_support
  rw [Walk.support_copy, Walk.support_map, Walk.support_map, Walk.support_map, List.map_map]
  congr 1; funext x; exact heq x

private lemma isCycle_replaceSubpath {V : Type*} {H : SimpleGraph V} {a x y : V}
    {w₁ : H.Walk a x} {q : H.Walk x y} {w₂ : H.Walk y a} {q' : H.Walk x y}
    (hc : (w₁.append (q.append w₂)).IsCycle) (hq_nil : ¬q.Nil) (hq' : q'.IsPath)
    (hdisj : ∀ z ∈ q'.support, z ∈ (w₂.append w₁).support → z = x ∨ z = y)
    (hlen : 1 < q'.length ∨ 1 < (w₂.append w₁).length) :
    (q'.append (w₂.append w₁)).IsCycle := by
  have hnd := hc.support_nodup
  rw [Walk.tail_support_append, Walk.tail_support_append] at hnd
  have hyq : y ∈ q.support.tail := Walk.end_mem_tail_support hq_nil
  have hr : (w₂.append w₁).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, ← Walk.cons_tail_support w₂]
    simp only [List.nodup_append', List.nodup_cons] at hnd ⊢
    refine ⟨⟨fun hyw₂ ↦ hnd.2.1.2.2 hyq hyw₂, hnd.2.1.2.1⟩, hnd.1, fun z hz₂ hz₁ ↦ ?_⟩
    rcases List.mem_cons.mp hz₂ with rfl | hz₂'
    · exact hnd.2.2 hz₁ (List.mem_append_left _ hyq)
    · exact hnd.2.2 hz₁ (List.mem_append_right _ hz₂')
  refine hq'.isCycle_append hr (fun z hzq' hzr ↦ ?_) hlen
  rcases hdisj z (List.mem_of_mem_tail hzq') (List.mem_of_mem_tail hzr) with rfl | rfl
  · have hndq := hq'.support_nodup
    rw [← q'.cons_tail_support, List.nodup_cons] at hndq
    exact hndq.1 hzq'
  · have hndr := hr.support_nodup
    rw [← (w₂.append w₁).cons_tail_support, List.nodup_cons] at hndr
    exact hndr.1 hzr

private def foldDropLast {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hnil : ¬p.Nil) :
    (pathGraph 2 □ G).Walk (⟨0, by decide⟩, u) (⟨0, by decide⟩, v) :=
  (boxProdPathFold 1 p.dropLast).concat
    (boxProd_adj_right.mpr (p.adj_penultimate hnil))

private lemma length_dropLast_odd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hodd : Fintype.card V % 2 = 1)
    (hnil : ¬p.Nil) :
    p.dropLast.length % 2 = 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hplen : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnil
  rw [hp.length_eq] at hplen
  rw [Walk.length_dropLast, hp.length_eq]
  omega

private lemma mem_support_foldDropLast {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    (hodd : Fintype.card V % 2 = 1) (hnil : ¬p.Nil) (z : Fin 2 × V) :
    z ∈ (foldDropLast p hnil).support ↔ z ≠ (⟨1, by decide⟩, v) := by
  have hlen := length_dropLast_odd hp hodd hnil
  have hv_not : v ∉ p.dropLast.support := by
    have hnd := hp.isPath.support_nodup
    rw [← p.support_dropLast_concat hnil, List.nodup_append] at hnd
    intro hm
    exact hnd.2.2 v hm v (List.mem_singleton_self v) rfl
  have hmem_drop : ∀ w : V, w ∈ p.dropLast.support ↔ w ≠ v := by
    intro w
    refine ⟨fun hw heq ↦ hv_not (heq ▸ hw), fun hne ↦ ?_⟩
    have hw := hp.mem_support w
    rw [← p.support_dropLast_concat hnil, List.mem_append, List.mem_singleton] at hw
    exact hw.resolve_right hne
  rw [foldDropLast, Walk.support_concat, List.mem_append, List.mem_singleton,
    mem_support_boxProdPathFold 1 p.dropLast hlen z, hmem_drop]
  constructor
  · rintro (h | rfl)
    · intro heq; rw [heq] at h; exact h rfl
    · intro heq; have := congrArg Fin.val (Prod.ext_iff.mp heq).1; dsimp only at this; omega
  · intro hne
    by_cases hzv : z.2 = v
    · right
      rcases z with ⟨j, w⟩
      have hj_lt := j.isLt
      dsimp only at hzv
      subst hzv
      have hj : j.val = 0 := by
        by_contra h0
        exact hne (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
      exact Prod.ext (Fin.ext hj) rfl
    · exact Or.inl hzv

private lemma isPath_foldDropLast {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    (hodd : Fintype.card V % 2 = 1) (hnil : ¬p.Nil) :
    (foldDropLast p hnil).IsPath := by
  have hlen := length_dropLast_odd hp hodd hnil
  have hv_not : v ∉ p.dropLast.support := by
    have hnd := hp.isPath.support_nodup
    rw [← p.support_dropLast_concat hnil, List.nodup_append] at hnd
    intro hm
    exact hnd.2.2 v hm v (List.mem_singleton_self v) rfl
  rw [foldDropLast, Walk.isPath_concat, mem_support_boxProdPathFold 1 p.dropLast hlen]
  exact ⟨isPath_boxProdPathFold 1 hp.isPath.dropLast hlen, hv_not⟩

private lemma three_le_length_foldDropLast {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    (hodd : Fintype.card V % 2 = 1) (hnil : ¬p.Nil) :
    3 ≤ (foldDropLast p hnil).length := by
  have hlen := length_dropLast_odd hp hodd hnil
  have hge := length_boxProdPathFold_ge (by decide : 1 ≤ 1) p.dropLast hlen
  rw [foldDropLast, Walk.length_concat]
  omega

private lemma mem_edges_boxProdEvenCycle_row_zero_last {a b m : ℕ} (ha2 : 2 ≤ a) (hb1 : 1 ≤ b)
    (ha_mod : a % 2 = 0)
    (hne₁ : hamEnd a b (m + 2) (by omega) hb1 ≠ hamStart a b (m + 2) (by omega) hb1) :
    s((horadamHeadSingleProdEmb a b (m + 1))
        (⟨0, by omega⟩, horadamHeadSingleEmb ⟨a - 1, by omega⟩
          (horadamAllLast a b (m + 1) (by omega))),
      (horadamHeadSingleProdEmb a b (m + 1))
        (⟨0, by omega⟩, horadamHeadSingleEmb ⟨a - 1, by omega⟩
          (horadamAllLastFlip a b (m + 1) ha2 (Nat.succ_pos m)))) ∈
      ((boxProdEvenCycle (horadamHamWalk a b (m + 2) (by omega) hb1) hne₁ a ha2 ha_mod).map
        (horadamHeadSingleProdEmb a b (m + 1)).toHom).edges := by
  have ha1 : 1 ≤ a := by omega
  have he_p₂ : s(horadamAllLast a b (m + 1) ha1,
      horadamAllLastFlip a b (m + 1) ha2 (Nat.succ_pos m)) ∈
      (horadamHamWalk a b (m + 1) ha1 hb1).edges := by
    rw [← horadamCanonEdge_def a b (m + 1) ha2 (Nat.succ_pos m)]
    exact horadamCanonEdge_mem_edges_horadamHamWalk ha2 hb1 (Nat.succ_pos m)
  have he_p₁ := mem_edges_horadamHamWalk_headSingle ha1 hb1 (⟨a - 1, by omega⟩ : Fin a) he_p₂
  rw [Sym2.map_mk] at he_p₁
  have he_c₁₀ := mem_edges_boxProdEvenCycle_row_zero
    (horadamHamWalk_isHamiltonian a b (m + 2) ha1 hb1).isPath hne₁ a ha2 ha_mod he_p₁
  exact mem_edges_map_pair (horadamHeadSingleProdEmb a b (m + 1)).toHom he_c₁₀

private lemma canonEdge_mem_edges_boxProdEvenCycle_last {a b m : ℕ} (ha2 : 2 ≤ a) (hb1 : 1 ≤ b)
    (ha_mod : a % 2 = 0)
    (hne₁ : hamEnd a b (m + 2) (by omega) hb1 ≠ hamStart a b (m + 2) (by omega) hb1) :
    horadamCanonEdge a b (m + 3) ha2 (by omega) ∈
      ((boxProdEvenCycle (horadamHamWalk a b (m + 2) (by omega) hb1) hne₁ a ha2 ha_mod).map
        (horadamHeadSingleProdEmb a b (m + 1)).toHom).edges := by
  have ha1 : 1 ≤ a := by omega
  have he_p₁ : horadamCanonEdge a b (m + 2) ha2 (by omega) ∈
      (horadamHamWalk a b (m + 2) ha1 hb1).edges :=
    horadamCanonEdge_mem_edges_horadamHamWalk ha2 hb1 (by omega : 1 ≤ m + 2)
  have he_last := mem_edges_boxProdEvenCycle_row_last
    (horadamHamWalk_isHamiltonian a b (m + 2) ha1 hb1).isPath hne₁ a ha2 ha_mod he_p₁
  have hmap := mem_edges_map_of_mem (horadamHeadSingleProdEmb a b (m + 1)).toHom he_last
  rw [Sym2.map_map] at hmap
  rw [horadamCanonEdge_def] at hmap ⊢
  rw [Sym2.map_mk] at hmap
  convert hmap using 1
  rw [Sym2.eq_iff]
  left
  refine ⟨?_, ?_⟩
  · change _ = horadamHeadSingleProdEmb a b (m + 1)
        (⟨a - 1, by omega⟩, horadamAllLast a b (m + 2) ha1)
    rw [headSingleProd_eq, horadamHeadSingleEmb_last_horadamAllLast]
  · change _ = horadamHeadSingleProdEmb a b (m + 1)
        (⟨a - 1, by omega⟩, horadamAllLastFlip a b (m + 2) ha2 (Nat.succ_pos (m + 1)))
    rw [headSingleProd_eq, horadamHeadSingleEmb_last_horadamAllLastFlip]

private lemma canonEdge_ne_headZero {a b m : ℕ} (ha2 : 2 ≤ a)
    (w : HoradamVertex a b (m + 2)) (y : HoradamVertex a b (m + 3)) :
    horadamCanonEdge a b (m + 3) ha2 (by omega) ≠
      s(horadamHeadSingleEmb ⟨0, by omega⟩ w, y) := by
  intro heq
  rw [horadamCanonEdge_def, Sym2.eq_iff] at heq
  rcases heq with ⟨hl, _⟩ | ⟨_, hr⟩
  · have h0 := congrArg (fun v : HoradamVertex a b (m + 3) ↦ v.1 0) hl
    rw [horadamAllLast_apply, horadamHeadSingleEmb_apply, horadamVertexConsSingle_apply,
      Fin.cons_zero] at h0
    dsimp only at h0
    omega
  · have h0 := congrArg (fun v : HoradamVertex a b (m + 3) ↦ v.1 0) hr
    rw [horadamAllLastFlip_apply, horadamHeadSingleEmb_apply, horadamVertexConsSingle_apply,
      Fin.cons_zero] at h0
    simp only [Fin.val_zero, Nat.zero_add] at h0
    split_ifs at h0 <;> omega

private lemma canonEdge_ne_headPair {a b m : ℕ} (ha2 : 2 ≤ a) (y : Fin b)
    (w : HoradamVertex a b (m + 1)) (z : HoradamVertex a b (m + 3)) :
    horadamCanonEdge a b (m + 3) ha2 (by omega) ≠ s(horadamHeadPairEmb y w, z) := by
  intro heq
  rw [horadamCanonEdge_def, Sym2.eq_iff] at heq
  rcases heq with ⟨hl, _⟩ | ⟨_, hr⟩
  · have h0 := congrArg (fun v : HoradamVertex a b (m + 3) ↦ v.1 0) hl
    rw [horadamAllLast_apply, horadamHeadPairEmb_apply, horadamVertexConsPair_apply,
      Fin.cons_zero] at h0
    omega
  · have h0 := congrArg (fun v : HoradamVertex a b (m + 3) ↦ v.1 0) hr
    rw [horadamAllLastFlip_apply, horadamHeadPairEmb_apply, horadamVertexConsPair_apply,
      Fin.cons_zero] at h0
    simp only [Fin.val_zero, Nat.zero_add] at h0
    split_ifs at h0 <;> omega

private lemma splice_evenOdd_left {a b : ℕ} (ha : Even a) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (k : ℕ)
    {v₂ : HoradamVertex a b (k + 3)} (c₂ : (horadamCube a b (k + 3)).Walk v₂ v₂)
    (hc₂ : c₂.IsCycle)
    (hc₂_pair : ∀ z ∈ c₂.support, ∃ (y : Fin b) (w : HoradamVertex a b (k + 1)),
      z = horadamHeadPairEmb y w)
    (he₂ : s(horadamHeadPairEmb ⟨0, hb1⟩ (horadamAllLast a b (k + 1) (by omega)),
      horadamHeadPairEmb ⟨0, hb1⟩ (horadamAllLastFlip a b (k + 1) ha2 (Nat.succ_pos k))) ∈
      c₂.edges) :
    ∃ (v : HoradamVertex a b (k + 3)) (c : (horadamCube a b (k + 3)).Walk v v),
      c.IsCycle ∧
      (∀ z : HoradamVertex a b (k + 3),
        z ∈ c.support ↔ (∃ (x : Fin a) (w : HoradamVertex a b (k + 2)),
          z = horadamHeadSingleEmb x w) ∨ z ∈ c₂.support) ∧
      horadamCanonEdge a b (k + 3) ha2 (by omega) ∈ c.edges ∧
      (∀ e ∈ c₂.edges,
        e ≠ s(horadamHeadPairEmb ⟨0, hb1⟩ (horadamAllLast a b (k + 1) (by omega)),
          horadamHeadPairEmb ⟨0, hb1⟩ (horadamAllLastFlip a b (k + 1) ha2 (Nat.succ_pos k))) →
        e ∈ c.edges) := by
  have ha1 : 1 ≤ a := by omega
  have ha_mod : a % 2 = 0 := Nat.even_iff.mp ha
  let p₁ := horadamHamWalk a b (k + 2) ha1 hb1
  have hp₁ : p₁.IsHamiltonian := horadamHamWalk_isHamiltonian a b (k + 2) ha1 hb1
  have hne₁ : hamEnd a b (k + 2) ha1 hb1 ≠ hamStart a b (k + 2) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inl (by omega))).symm
  let c₁₀ := boxProdEvenCycle p₁ hne₁ a ha2 ha_mod
  have hc₁₀ := isHamiltonianCycle_boxProdEvenCycle hp₁ hne₁ a ha2 ha_mod
  let f₁ := horadamHeadSingleProdEmb a b (k + 1)
  let c₁ := c₁₀.map f₁.toHom
  have hc₁ : c₁.IsCycle := hc₁₀.isCycle.map f₁.injective
  have he₁ := mem_edges_boxProdEvenCycle_row_zero_last ha2 hb1 ha_mod hne₁ (m := k)
  let u₀ := horadamAllLast a b (k + 1) ha1
  let v₀ := horadamAllLastFlip a b (k + 1) ha2 (Nat.succ_pos k)
  have hx₁₂ : (horadamCube a b (k + 3)).Adj
      (f₁ (⟨0, ha1⟩, horadamHeadSingleEmb ⟨a - 1, by omega⟩ u₀))
      (horadamHeadPairEmb ⟨0, hb1⟩ u₀) := by
    rw [headSingleProd_eq]
    exact adj_headZeroLast_headPairZero ha1 hb1 u₀
  have hy₁₂ : (horadamCube a b (k + 3)).Adj
      (f₁ (⟨0, ha1⟩, horadamHeadSingleEmb ⟨a - 1, by omega⟩ v₀))
      (horadamHeadPairEmb ⟨0, hb1⟩ v₀) := by
    rw [headSingleProd_eq]
    exact adj_headZeroLast_headPairZero ha1 hb1 v₀
  have hdisj : c₁.support.Disjoint c₂.support := by
    intro z hz₁ hz₂
    rw [Walk.support_map, List.mem_map] at hz₁
    obtain ⟨⟨x, wx⟩, _, rfl⟩ := hz₁
    obtain ⟨y, wy, hy⟩ := hc₂_pair _ hz₂
    change f₁ (x, wx) = horadamHeadPairEmb y wy at hy
    rw [headSingleProd_eq] at hy
    exact headSingle_ne_headPair x wx y wy hy
  let c := spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ hx₁₂ hy₁₂
  refine ⟨_, c, isCycle_spliceDisjointCycles c₁ hc₁ c₂ hc₂ hdisj he₁ he₂ hx₁₂ hy₁₂, ?_, ?_, ?_⟩
  · intro z
    rw [mem_support_spliceDisjointCycles_iff c₁ hc₁ c₂ hc₂ he₁ he₂ hx₁₂ hy₁₂]
    constructor
    · rintro (hz₁ | hz₂)
      · rw [Walk.support_map, List.mem_map] at hz₁
        obtain ⟨⟨x, w⟩, _, rfl⟩ := hz₁
        exact Or.inl ⟨x, w, headSingleProd_eq x w⟩
      · exact Or.inr hz₂
    · rintro (⟨x, w, rfl⟩ | hz₂)
      · left
        rw [Walk.support_map, List.mem_map]
        exact ⟨(x, w), hc₁₀.mem_support (x, w), headSingleProd_eq x w⟩
      · exact Or.inr hz₂
  · refine mem_edges_spliceDisjointCycles_left c₁ hc₁ c₂ hc₂ he₁ he₂ hx₁₂ hy₁₂
      (canonEdge_mem_edges_boxProdEvenCycle_last ha2 hb1 ha_mod hne₁) ?_
    rw [headSingleProd_eq]
    exact canonEdge_ne_headZero ha2 _ _
  · intro e he hne
    exact mem_edges_spliceDisjointCycles_right c₁ hc₁ c₂ hc₂ he₁ he₂ hx₁₂ hy₁₂ he hne

/-! ### 2. Theorem 13 (`a` even, `b` even) -/

/-- **Theorem 13**: When `a` and `b` are even with `2 ≤ a`, the Horadam cube
$\Pi^{a,b}_n$ is Hamiltonian for every `3 ≤ n` (including `b = 0`). -/
theorem isHamiltonian_horadamCube_even_even {a b n : ℕ} (ha : Even a) (hb : Even b)
    (ha2 : 2 ≤ a) (hn : 3 ≤ n) :
    (horadamCube a b n).IsHamiltonian := by
  by_cases hb0 : b = 0
  · subst hb0
    exact isHamiltonian_horadamCube_even_zero ha ha2 (by omega)
  have hb2 : 2 ≤ b := by
    obtain ⟨t, ht⟩ := hb
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hb_mod : b % 2 = 0 := Nat.even_iff.mp hb
  let p₂ := horadamHamWalk a b (m + 1) ha1 hb1
  have hp₂ : p₂.IsHamiltonian := horadamHamWalk_isHamiltonian a b (m + 1) ha1 hb1
  have hne₂ : hamEnd a b (m + 1) ha1 hb1 ≠ hamStart a b (m + 1) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inr ha2)).symm
  let c₂₀ := boxProdEvenCycle p₂ hne₂ b hb2 hb_mod
  have hc₂₀ := isHamiltonianCycle_boxProdEvenCycle hp₂ hne₂ b hb2 hb_mod
  let f₂ := horadamHeadPairProdEmb a b (m + 1)
  let c₂ := c₂₀.map f₂.toHom
  have hc₂ : c₂.IsCycle := hc₂₀.isCycle.map f₂.injective
  have hc₂_pair : ∀ z ∈ c₂.support, ∃ y w, z = horadamHeadPairEmb y w := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨y, w⟩, _, rfl⟩ := hz
    exact ⟨y, w, headPairProd_eq y w⟩
  let u₀ := horadamAllLast a b (m + 1) ha1
  let v₀ := horadamAllLastFlip a b (m + 1) ha2 (Nat.succ_pos m)
  have he_p₂ : s(u₀, v₀) ∈ p₂.edges := by
    rw [← horadamCanonEdge_def a b (m + 1) ha2 (Nat.succ_pos m)]
    exact horadamCanonEdge_mem_edges_horadamHamWalk ha2 hb1 (Nat.succ_pos m)
  have he₂ : s(horadamHeadPairEmb ⟨0, hb1⟩ u₀, horadamHeadPairEmb ⟨0, hb1⟩ v₀) ∈ c₂.edges := by
    have h := mem_edges_map_pair f₂.toHom
      (mem_edges_boxProdEvenCycle_row_zero hp₂.isPath hne₂ b hb2 hb_mod he_p₂)
    change s(f₂ (⟨0, hb1⟩, u₀), f₂ (⟨0, hb1⟩, v₀)) ∈ c₂.edges at h
    rwa [headPairProd_eq, headPairProd_eq] at h
  obtain ⟨v, c, hc, hsupp, _, _⟩ := splice_evenOdd_left ha ha2 hb1 m c₂ hc₂ hc₂_pair he₂
  refine (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hc, fun z ↦ ?_⟩).isHamiltonian
  rw [hsupp]
  rcases horadamVertex_exists_cons a b (m + 1) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
  · exact Or.inl ⟨x, w, (horadamHeadSingleEmb_apply x w).symm⟩
  · right
    rw [Walk.support_map, List.mem_map]
    exact ⟨(y, w), hc₂₀.mem_support (y, w), horadamHeadPairProdEmb_apply a b (m + 1) y w⟩

/-! ### 3. Theorem 14 (`a` even, `b` odd) and near-Hamiltonian cycles -/

private lemma exists_shellCycle_even_odd_b_ge_three {a b : ℕ} (ha : Even a) (hb : Odd b)
    (ha2 : 2 ≤ a) (hb3 : 3 ≤ b) (k : ℕ) :
    ∃ (v : HoradamVertex a b (k + 3)) (c : (horadamCube a b (k + 3)).Walk v v),
      c.IsCycle ∧
      (∀ z : HoradamVertex a b (k + 3),
        z ∈ c.support ↔ ¬ ∃ w : HoradamVertex a b (k + 1),
          z = horadamHeadPairEmb ⟨b - 1, by omega⟩ w) ∧
      horadamCanonEdge a b (k + 3) ha2 (by omega) ∈ c.edges ∧
      (∀ e ∈ (horadamHamWalk a b (k + 1) (by omega) (by omega)).edges,
        Sym2.map (horadamHeadPairEmb (⟨b - 2, by omega⟩ : Fin b)).toHom e ∈ c.edges) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hbm1_even : (b - 1) % 2 = 0 := by have := Nat.odd_iff.mp hb; omega
  let p₂ := horadamHamWalk a b (k + 1) ha1 hb1
  have hp₂ : p₂.IsHamiltonian := horadamHamWalk_isHamiltonian a b (k + 1) ha1 hb1
  have hne₂ : hamEnd a b (k + 1) ha1 hb1 ≠ hamStart a b (k + 1) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inr ha2)).symm
  let c₂₀ := boxProdEvenCycle p₂ hne₂ (b - 1) (by omega) hbm1_even
  have hc₂₀ := isHamiltonianCycle_boxProdEvenCycle hp₂ hne₂ (b - 1) (by omega) hbm1_even
  let g₂ : (pathGraph (b - 1) □ horadamCube a b (k + 1)) ↪g horadamCube a b (k + 3) :=
    (horadamHeadPairProdEmb a b (k + 1)).comp
      (boxProdEmbLeft (pathGraphShiftEmb 0 (b - 1) b (by omega)) (horadamCube a b (k + 1)))
  let c₂ := c₂₀.map g₂.toHom
  have hc₂ : c₂.IsCycle := hc₂₀.isCycle.map g₂.injective
  have hg₂_app : ∀ (i : Fin (b - 1)) w,
      g₂ (i, w) = horadamHeadPairEmb ⟨i.val, by omega⟩ w := fun i w ↦ by
    change horadamHeadPairProdEmb a b (k + 1) (⟨0 + i.val, by omega⟩, w) = _
    rw [headPairProd_eq]
    exact congrArg (fun j ↦ horadamHeadPairEmb j w) (Fin.ext (by dsimp only; omega))
  have hc₂_pair : ∀ z ∈ c₂.support, ∃ y w, z = horadamHeadPairEmb y w := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨i, w⟩, _, rfl⟩ := hz
    exact ⟨⟨i.val, by omega⟩, w, hg₂_app i w⟩
  let u₀ := horadamAllLast a b (k + 1) ha1
  let v₀ := horadamAllLastFlip a b (k + 1) ha2 (Nat.succ_pos k)
  have he_p₂ : s(u₀, v₀) ∈ p₂.edges := by
    rw [← horadamCanonEdge_def a b (k + 1) ha2 (Nat.succ_pos k)]
    exact horadamCanonEdge_mem_edges_horadamHamWalk ha2 hb1 (Nat.succ_pos k)
  have he₂ : s(horadamHeadPairEmb ⟨0, hb1⟩ u₀, horadamHeadPairEmb ⟨0, hb1⟩ v₀) ∈ c₂.edges := by
    have h := mem_edges_map_pair g₂.toHom
      (mem_edges_boxProdEvenCycle_row_zero hp₂.isPath hne₂ (b - 1) (by omega) hbm1_even he_p₂)
    change s(g₂ (⟨0, by omega⟩, u₀), g₂ (⟨0, by omega⟩, v₀)) ∈ c₂.edges at h
    rwa [hg₂_app, hg₂_app] at h
  obtain ⟨v, c, hc, hsupp, hcanon, hright⟩ := splice_evenOdd_left ha ha2 hb1 k c₂ hc₂ hc₂_pair he₂
  refine ⟨v, c, hc, ?_, hcanon, ?_⟩
  · intro z
    rw [hsupp z]
    rcases horadamVertex_exists_cons a b (k + 1) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
    · constructor
      · rintro _ ⟨w', heq⟩
        exact headSingle_ne_headPair x w ⟨b - 1, by omega⟩ w'
          (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using heq)
      · intro _
        exact Or.inl ⟨x, w, (horadamHeadSingleEmb_apply x w).symm⟩
    · constructor
      · rintro (⟨x, wx, hp⟩ | h2) ⟨w', heq⟩
        · exact headSingle_ne_headPair x wx y w
            (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using hp.symm)
        · obtain ⟨q, wq, hq⟩ := hc₂_pair _ h2
          have hqe : horadamHeadPairEmb y w = horadamHeadPairEmb q wq := by
            simpa only [horadamHeadPairEmb_apply] using hq
          have hy_eq : horadamHeadPairEmb y w = horadamHeadPairEmb ⟨b - 1, by omega⟩ w' := by
            simpa only [horadamHeadPairEmb_apply] using heq
          rw [horadamHeadPairEmb_eq_iff] at hy_eq hqe
          rw [hqe.1] at hy_eq
          have := q.isLt
          have hfst := congrArg Fin.val hy_eq.1
          dsimp only at hfst
          have hmem : ∃ (i : Fin (b - 1)) (wi : HoradamVertex a b (k + 1)),
              horadamHeadPairEmb q wq = horadamHeadPairEmb ⟨i.val, by omega⟩ wi := by
            rw [Walk.support_map, List.mem_map] at h2
            obtain ⟨⟨i, wi⟩, _, hi⟩ := h2
            change g₂ (i, wi) = _ at hi
            exact ⟨i, wi, hq.symm.trans (hi.symm.trans (hg₂_app i wi))⟩
          obtain ⟨i, wi, hi⟩ := hmem
          rw [horadamHeadPairEmb_eq_iff] at hi
          have hfi := congrArg Fin.val hi.1
          have := i.isLt
          dsimp only at hfi
          omega
      · intro hnot
        right
        have hy_lt : y.val < b - 1 := by
          by_contra hge
          apply hnot
          refine ⟨w, ?_⟩
          have hy_eq : y = ⟨b - 1, by omega⟩ := Fin.ext (by have := y.isLt; dsimp only; omega)
          rw [← horadamHeadPairEmb_apply y w, hy_eq]
        rw [Walk.support_map, List.mem_map]
        refine ⟨(⟨y.val, hy_lt⟩, w), hc₂₀.mem_support (⟨y.val, hy_lt⟩, w), ?_⟩
        change g₂ (⟨y.val, hy_lt⟩, w) = _
        rw [hg₂_app, horadamHeadPairEmb_apply]
  · intro e he
    have he_last :=
      mem_edges_boxProdEvenCycle_row_last hp₂.isPath hne₂ (b - 1) (by omega) hbm1_even he
    have hmap := mem_edges_map_of_mem g₂.toHom he_last
    rw [Sym2.map_map] at hmap
    have hcomp :
        g₂.toHom ∘ ((pathGraph (b - 1)).boxProdRight (horadamCube a b (k + 1))
          ⟨b - 1 - 1, by omega⟩) =
          (horadamHeadPairEmb (⟨b - 2, by omega⟩ : Fin b)).toHom := by
      funext w
      change g₂ (⟨b - 1 - 1, by omega⟩, w) = _
      rw [hg₂_app]
      rfl
    rw [hcomp] at hmap
    refine hright _ hmap ?_
    intro heq
    induction e using Sym2.ind with
    | h u w =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hl, _⟩ | ⟨hl, _⟩ <;>
      · change horadamHeadPairEmb ⟨b - 2, by omega⟩ _ = horadamHeadPairEmb ⟨0, hb1⟩ _ at hl
        rw [horadamHeadPairEmb_eq_iff] at hl
        have hfst := congrArg Fin.val hl.1
        dsimp only at hfst
        omega

private lemma spliceLastSlice_even_odd {a b : ℕ} (ha : Even a) (hb : Odd b) (ha2 : 2 ≤ a)
    (hb1 : 1 ≤ b) {k : ℕ} (hk : 1 ≤ k)
    (v_sub : HoradamVertex a b (k + 1))
    (c_sub : (horadamCube a b (k + 1)).Walk v_sub v_sub)
    (hc_sub : c_sub.IsCycle)
    (he_sub : horadamCanonEdge a b (k + 1) ha2 (by omega) ∈ c_sub.edges) :
    ∃ (v : HoradamVertex a b (k + 3)) (c : (horadamCube a b (k + 3)).Walk v v),
      c.IsCycle ∧
      (∀ z : HoradamVertex a b (k + 3),
        z ∈ c.support ↔
          ∀ w : HoradamVertex a b (k + 1),
            z = horadamHeadPairEmb ⟨b - 1, by omega⟩ w → w ∈ c_sub.support) ∧
      horadamCanonEdge a b (k + 3) ha2 (by omega) ∈ c.edges := by
  have ha1 : 1 ≤ a := by omega
  let embLast := horadamHeadPairEmb (a := a) (b := b) (n := k + 1) ⟨b - 1, by omega⟩
  let c₂ := c_sub.map embLast.toHom
  have hc₂ : c₂.IsCycle := hc_sub.map embLast.injective
  let u₀ := horadamAllLast a b (k + 1) ha1
  let v₀ := horadamAllLastFlip a b (k + 1) ha2 (by omega)
  have he₂ : s(embLast u₀, embLast v₀) ∈ c₂.edges := by
    rw [horadamCanonEdge_def] at he_sub
    exact mem_edges_map_pair embLast.toHom he_sub
  by_cases hb3 : 3 ≤ b
  · obtain ⟨v₁, c₁, hc₁, hsupp₁, hcanon₁, hrow₁⟩ :=
      exists_shellCycle_even_odd_b_ge_three ha hb ha2 hb3 k
    have he_p₂ : s(u₀, v₀) ∈ (horadamHamWalk a b (k + 1) ha1 hb1).edges := by
      rw [← horadamCanonEdge_def a b (k + 1) ha2 (by omega)]
      exact horadamCanonEdge_mem_edges_horadamHamWalk ha2 hb1 (by omega : 1 ≤ k + 1)
    have he₁ : s(horadamHeadPairEmb ⟨b - 2, by omega⟩ u₀,
        horadamHeadPairEmb ⟨b - 2, by omega⟩ v₀) ∈ c₁.edges := by
      have h := hrow₁ s(u₀, v₀) he_p₂
      rw [Sym2.map_mk] at h
      exact h
    have hadj : ∀ w : HoradamVertex a b (k + 1),
        (horadamCube a b (k + 3)).Adj (horadamHeadPairEmb ⟨b - 2, by omega⟩ w) (embLast w) :=
      fun w ↦ by
        dsimp only [embLast]
        rw [← headPairProd_eq ⟨b - 2, by omega⟩ w, ← headPairProd_eq ⟨b - 1, by omega⟩ w,
          (horadamHeadPairProdEmb a b (k + 1)).map_rel_iff, boxProd_adj]
        exact Or.inl ⟨pathGraph_adj.mpr (Or.inl (by simp; omega)), rfl⟩
    have hdisj : c₁.support.Disjoint c₂.support := by
      intro z hz₁ hz₂
      rw [Walk.support_map, List.mem_map] at hz₂
      obtain ⟨w, _, rfl⟩ := hz₂
      exact (hsupp₁ (embLast w)).mp hz₁ ⟨w, rfl⟩
    let c := spliceDisjointCycles c₁ hc₁ c₂ hc₂ he₁ he₂ (hadj u₀) (hadj v₀)
    refine ⟨_, c, isCycle_spliceDisjointCycles c₁ hc₁ c₂ hc₂ hdisj he₁ he₂ (hadj u₀) (hadj v₀),
      ?_, ?_⟩
    · intro z
      rw [mem_support_spliceDisjointCycles_iff c₁ hc₁ c₂ hc₂ he₁ he₂ (hadj u₀) (hadj v₀)]
      constructor
      · rintro (hz₁ | hz₂) w hw
        · exact False.elim ((hsupp₁ z).mp hz₁ ⟨w, hw⟩)
        · rw [Walk.support_map, List.mem_map] at hz₂
          obtain ⟨w', hw', hww'⟩ := hz₂
          rwa [← embLast.injective (hww'.trans hw)]
      · intro hw
        by_cases hlast : ∃ w : HoradamVertex a b (k + 1), z = embLast w
        · obtain ⟨w, rfl⟩ := hlast
          right; rw [Walk.support_map, List.mem_map]; exact ⟨w, hw w rfl, rfl⟩
        · left; exact (hsupp₁ z).mpr hlast
    · refine mem_edges_spliceDisjointCycles_left c₁ hc₁ c₂ hc₂ he₁ he₂ (hadj u₀) (hadj v₀)
        hcanon₁ ?_
      exact canonEdge_ne_headPair ha2 ⟨b - 2, by omega⟩ u₀ _
  · have hb_eq1 : b = 1 := by have := Nat.odd_iff.mp hb; omega
    have hlast_eq : (⟨b - 1, by omega⟩ : Fin b) = ⟨0, hb1⟩ := Fin.ext (by omega)
    have hc₂_pair : ∀ z ∈ c₂.support, ∃ y w, z = horadamHeadPairEmb y w := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact ⟨⟨b - 1, by omega⟩, w, rfl⟩
    have he₂' : s(horadamHeadPairEmb ⟨0, hb1⟩ u₀, horadamHeadPairEmb ⟨0, hb1⟩ v₀) ∈ c₂.edges := by
      simpa only [embLast, hlast_eq] using he₂
    obtain ⟨v, c, hc, hsupp, hcanon, _⟩ := splice_evenOdd_left ha ha2 hb1 k c₂ hc₂ hc₂_pair he₂'
    refine ⟨v, c, hc, ?_, hcanon⟩
    intro z
    rw [hsupp z]
    rcases horadamVertex_exists_cons a b (k + 1) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
    · constructor
      · rintro _ w' heq
        exact False.elim (headSingle_ne_headPair x w ⟨b - 1, by omega⟩ w'
          (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using heq))
      · intro _
        exact Or.inl ⟨x, w, (horadamHeadSingleEmb_apply x w).symm⟩
    · have hy0 : y = ⟨b - 1, by omega⟩ := Fin.ext (by have := y.isLt; omega)
      subst hy0
      constructor
      · rintro (⟨x, wx, hp⟩ | h2) w' hw'
        · exact False.elim (headSingle_ne_headPair x wx ⟨b - 1, by omega⟩ w
            (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using hp.symm))
        · rw [Walk.support_map, List.mem_map] at h2
          obtain ⟨w'', hw'', hww⟩ := h2
          have hwe : embLast w'' = embLast w' := hww.trans hw'
          rwa [← embLast.injective hwe]
      · intro hw
        right
        rw [Walk.support_map, List.mem_map]
        exact ⟨w, hw w (horadamHeadPairEmb_apply _ w).symm, horadamHeadPairEmb_apply _ w⟩

private lemma base_evenOdd_fold {a b : ℕ} (ha : Even a) (hb : Odd b) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b)
    (k : ℕ) (P : HoradamVertex a b (k + 1) → Prop)
    (q₂ : (pathGraph 2 □ horadamCube a b (k + 1)).Walk
      (⟨0, by decide⟩, hamEnd a b (k + 1) (by omega) hb1)
      (⟨0, by decide⟩, hamStart a b (k + 1) (by omega) hb1))
    (hq₂_path : q₂.IsPath) (hq₂_len : 1 < q₂.length)
    (hq₂_supp : ∀ (i : Fin 2) (w : HoradamVertex a b (k + 1)),
      (i, w) ∈ q₂.support ↔ i.val = 0 ∨ P w) :
    ∃ (v : HoradamVertex a b (k + 3)) (c : (horadamCube a b (k + 3)).Walk v v),
      c.IsCycle ∧
      (∀ z : HoradamVertex a b (k + 3),
        z ∈ c.support ↔
          ∀ w : HoradamVertex a b (k + 1), z = horadamHeadPairEmb ⟨b - 1, by omega⟩ w → P w) ∧
      horadamCanonEdge a b (k + 3) ha2 (by omega) ∈ c.edges := by
  have ha1 : 1 ≤ a := by omega
  have ha_mod : a % 2 = 0 := Nat.even_iff.mp ha
  let p₁ := horadamHamWalk a b (k + 2) ha1 hb1
  let p₂ := horadamHamWalk a b (k + 1) ha1 hb1
  have hp₁ : p₁.IsHamiltonian := horadamHamWalk_isHamiltonian a b (k + 2) ha1 hb1
  have hp₂ : p₂.IsHamiltonian := horadamHamWalk_isHamiltonian a b (k + 1) ha1 hb1
  have hp₂_len : 1 ≤ p₂.length := by
    rw [hp₂.length_eq, card_horadamVertex]
    rcases k with _ | k'
    · rw [horadamCount_one]; omega
    · have := two_le_horadamCount ha1 hb1 (by omega : 2 ≤ k' + 1 + 1); omega
  have hne₁ : hamEnd a b (k + 2) ha1 hb1 ≠ hamStart a b (k + 2) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inl (by omega))).symm
  have hne₂ : hamEnd a b (k + 1) ha1 hb1 ≠ hamStart a b (k + 1) ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by omega) (Or.inr ha2)).symm
  let f₁ : (pathGraph a □ horadamCube a b (k + 2)) ↪g horadamCube a b (k + 3) :=
    horadamHeadSingleProdEmb a b (k + 1)
  by_cases hb3 : 3 ≤ b
  · have hbm1_even : (b - 1) % 2 = 0 := by have := Nat.odd_iff.mp hb; omega
    let c₂₀ := boxProdEvenCycle p₂ hne₂ (b - 1) (by omega) hbm1_even
    have hc₂₀ := isHamiltonianCycle_boxProdEvenCycle hp₂ hne₂ (b - 1) (by omega) hbm1_even
    let g₂ : (pathGraph (b - 1) □ horadamCube a b (k + 1)) ↪g horadamCube a b (k + 3) :=
      (horadamHeadPairProdEmb a b (k + 1)).comp
        (boxProdEmbLeft (pathGraphShiftEmb 0 (b - 1) b (by omega)) (horadamCube a b (k + 1)))
    have hg₂_app : ∀ (i : Fin (b - 1)) w,
        g₂ (i, w) = horadamHeadPairEmb ⟨i.val, by omega⟩ w := fun i w ↦ by
      change horadamHeadPairProdEmb a b (k + 1) (⟨0 + i.val, by omega⟩, w) = _
      rw [headPairProd_eq]
      exact congrArg (fun j ↦ horadamHeadPairEmb j w) (Fin.ext (by dsimp only; omega))
    let c₂ := c₂₀.map g₂.toHom
    have hc₂ : c₂.IsCycle := hc₂₀.isCycle.map g₂.injective
    obtain ⟨u₁, u₂, hu⟩ :=
      exists_subpath_boxProdEvenCycle_row_last hp₂.isPath hne₂ (b - 1) (by omega) hbm1_even
    let w₁ := u₁.map g₂.toHom
    let q := (p₂.boxProdRight (pathGraph (b - 1)) ⟨b - 1 - 1, by omega⟩).map g₂.toHom
    let w₂ := u₂.map g₂.toHom
    have hc₂_eq : c₂ = w₁.append (q.append w₂) := by
      dsimp only [c₂, c₂₀, w₁, q, w₂]
      rw [hu, Walk.map_append, Walk.map_append]
    have hc₂_sub : (w₁.append (q.append w₂)).IsCycle := hc₂_eq ▸ hc₂
    have hq_nil : ¬q.Nil := by
      dsimp only [q]
      rw [Walk.not_nil_iff_lt_length, Walk.length_map]
      have hbox_len :
          (p₂.boxProdRight (pathGraph (b - 1)) ⟨b - 1 - 1, by omega⟩).length = p₂.length := by
        dsimp only [Walk.boxProdRight]
        exact Walk.length_map _ p₂
      rw [hbox_len]
      exact hp₂_len
    let gFold : (pathGraph 2 □ horadamCube a b (k + 1)) ↪g horadamCube a b (k + 3) :=
      (horadamHeadPairProdEmb a b (k + 1)).comp
        (boxProdEmbLeft (pathGraphShiftEmb (b - 2) 2 b (by omega)) (horadamCube a b (k + 1)))
    have hgFold_app : ∀ (j : Fin 2) w,
        gFold (j, w) = horadamHeadPairEmb ⟨b - 2 + j.val, by omega⟩ w := fun j w ↦ by
      change horadamHeadPairProdEmb a b (k + 1) (⟨b - 2 + j.val, by omega⟩, w) = _
      rw [headPairProd_eq]
    have hfold_s : gFold (⟨0, by decide⟩, hamEnd a b (k + 1) ha1 hb1) =
        g₂ (⟨b - 1 - 1, by omega⟩, hamEnd a b (k + 1) ha1 hb1) := by
      rw [hgFold_app, hg₂_app]; rfl
    have hfold_t : gFold (⟨0, by decide⟩, hamStart a b (k + 1) ha1 hb1) =
        g₂ (⟨b - 1 - 1, by omega⟩, hamStart a b (k + 1) ha1 hb1) := by
      rw [hgFold_app, hg₂_app]; rfl
    let q' := (q₂.map gFold.toHom).copy hfold_s hfold_t
    have hq' : q'.IsPath := by rw [Walk.isPath_copy]; exact hq₂_path.map gFold.injective
    have hq'_len : 1 < q'.length := by rw [Walk.length_copy, Walk.length_map]; exact hq₂_len
    have hdisj_rep :
        ∀ z ∈ q'.support, z ∈ (w₂.append w₁).support →
          z = g₂ (⟨b - 1 - 1, by omega⟩, hamEnd a b (k + 1) ha1 hb1) ∨
          z = g₂ (⟨b - 1 - 1, by omega⟩, hamStart a b (k + 1) ha1 hb1) := by
      intro z hzq' hzw
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hzq'
      obtain ⟨⟨j, w⟩, _, rfl⟩ := hzq'
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by decide⟩ := Fin.ext hj0
        subst hj_eq
        have hmem_q : gFold (⟨0, by decide⟩, w) ∈ q.support := by
          dsimp only [q]
          rw [Walk.support_map, List.mem_map]
          refine ⟨(⟨b - 1 - 1, by omega⟩, w), ?_, ?_⟩
          · rw [mem_support_walk_boxProdRight]; exact ⟨rfl, hp₂.mem_support w⟩
          · change g₂ (⟨b - 1 - 1, by omega⟩, w) = gFold (⟨0, by decide⟩, w)
            rw [hg₂_app, hgFold_app]; rfl
        exact mem_endpoints_of_isCycle_append_append hc₂_sub hmem_q hzw
      · exfalso
        have hz_c2 : gFold (j, w) ∈ c₂.support := by
          rw [hc₂_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
          rw [Walk.mem_support_append_iff] at hzw
          exact hzw.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
        rw [Walk.support_map, List.mem_map] at hz_c2
        obtain ⟨⟨i, w'⟩, _, hi⟩ := hz_c2
        change g₂ (i, w') = gFold (j, w) at hi
        rw [hg₂_app, hgFold_app, horadamHeadPairEmb_eq_iff] at hi
        have := i.isLt
        have := j.isLt
        have hfst := congrArg Fin.val hi.1
        dsimp only at hfst
        omega
    let c₂' := q'.append (w₂.append w₁)
    have hc₂' : c₂'.IsCycle :=
      isCycle_replaceSubpath hc₂_sub hq_nil hq' hdisj_rep (Or.inl hq'_len)
    have hc₂'_pair : ∀ z ∈ c₂'.support, ∃ y w, z = horadamHeadPairEmb y w := by
      intro z hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hq'm | hwm
      · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq'm
        obtain ⟨⟨j, w⟩, _, rfl⟩ := hq'm
        exact ⟨⟨b - 2 + j.val, by omega⟩, w, hgFold_app j w⟩
      · have hmem : z ∈ c₂.support := by
          rw [hc₂_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
          rw [Walk.mem_support_append_iff] at hwm
          exact hwm.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
        rw [Walk.support_map, List.mem_map] at hmem
        obtain ⟨⟨i, w⟩, _, rfl⟩ := hmem
        exact ⟨⟨i.val, by omega⟩, w, hg₂_app i w⟩
    let u₀ := horadamAllLast a b (k + 1) ha1
    let v₀ := horadamAllLastFlip a b (k + 1) ha2 (Nat.succ_pos k)
    have he_p₂ : s(u₀, v₀) ∈ p₂.edges := by
      rw [← horadamCanonEdge_def a b (k + 1) ha2 (Nat.succ_pos k)]
      exact horadamCanonEdge_mem_edges_horadamHamWalk ha2 hb1 (Nat.succ_pos k)
    have he₂_c₂ : s(horadamHeadPairEmb ⟨0, hb1⟩ u₀, horadamHeadPairEmb ⟨0, hb1⟩ v₀) ∈
        c₂.edges := by
      have h := mem_edges_map_pair g₂.toHom
        (mem_edges_boxProdEvenCycle_row_zero hp₂.isPath hne₂ (b - 1) (by omega) hbm1_even he_p₂)
      change s(g₂ (⟨0, by omega⟩, u₀), g₂ (⟨0, by omega⟩, v₀)) ∈ c₂.edges at h
      rwa [hg₂_app, hg₂_app] at h
    have he₂ : s(horadamHeadPairEmb ⟨0, hb1⟩ u₀, horadamHeadPairEmb ⟨0, hb1⟩ v₀) ∈
        c₂'.edges := by
      rw [hc₂_eq, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he₂_c₂
      rcases he₂_c₂ with hw1 | hq | hw2
      · exact Walk.edges_append _ _ ▸ List.mem_append_right _
          (Walk.edges_append _ _ ▸ List.mem_append_right _ hw1)
      · exfalso
        have hx₂_q := Walk.fst_mem_support_of_mem_edges q hq
        dsimp only [q] at hx₂_q
        rw [Walk.support_map, List.mem_map] at hx₂_q
        obtain ⟨⟨i, w⟩, hiw, hxw⟩ := hx₂_q
        rw [mem_support_walk_boxProdRight] at hiw
        change g₂ (i, w) = _ at hxw
        rw [hg₂_app, horadamHeadPairEmb_eq_iff] at hxw
        have hfst := congrArg Fin.val hxw.1
        have hi_eq : i.val = b - 1 - 1 := congrArg Fin.val hiw.1
        dsimp only at hfst
        omega
      · exact Walk.edges_append _ _ ▸ List.mem_append_right _
          (Walk.edges_append _ _ ▸ List.mem_append_left _ hw2)
    obtain ⟨v, c, hc, hsupp, hcanon, _⟩ := splice_evenOdd_left ha ha2 hb1 k c₂' hc₂' hc₂'_pair he₂
    refine ⟨v, c, hc, ?_, hcanon⟩
    intro z
    rw [hsupp z]
    rcases horadamVertex_exists_cons a b (k + 1) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
    · constructor
      · rintro _ w' heq
        exact False.elim (headSingle_ne_headPair x w ⟨b - 1, by omega⟩ w'
          (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using heq))
      · intro _
        exact Or.inl ⟨x, w, (horadamHeadSingleEmb_apply x w).symm⟩
    · constructor
      · rintro (⟨x, wx, hp⟩ | h2) w' hw'
        · exact False.elim (headSingle_ne_headPair x wx y w
            (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using hp.symm))
        · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at h2
          rcases h2 with hq'm | hw2m | hw1m
          · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq'm
            obtain ⟨⟨j, w''⟩, hjw'', hEq⟩ := hq'm
            change gFold (j, w'') = _ at hEq
            rw [hgFold_app] at hEq
            have hEq' : horadamHeadPairEmb ⟨b - 2 + j.val, by omega⟩ w'' =
                horadamHeadPairEmb ⟨b - 1, by omega⟩ w' := by
              simpa only [horadamHeadPairEmb_apply] using hEq.trans hw'
            rw [horadamHeadPairEmb_eq_iff] at hEq'
            have hfst := congrArg Fin.val hEq'.1
            dsimp only at hfst
            have hj1 : j.val ≠ 0 := by omega
            rw [hq₂_supp] at hjw''
            rw [← hEq'.2]
            exact hjw''.resolve_left hj1
          · exfalso
            have hz_c2 : horadamHeadPairEmb y w ∈ c₂.support := by
              rw [hc₂_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
              exact Or.inr (Or.inr (by simpa only [horadamHeadPairEmb_apply] using hw2m))
            rw [Walk.support_map, List.mem_map] at hz_c2
            obtain ⟨⟨i, w''⟩, _, hi⟩ := hz_c2
            change g₂ (i, w'') = _ at hi
            rw [hg₂_app] at hi
            have hw'' : horadamHeadPairEmb y w = horadamHeadPairEmb ⟨b - 1, by omega⟩ w' := by
              simpa only [horadamHeadPairEmb_apply] using hw'
            have hi' := hi.trans hw''
            rw [horadamHeadPairEmb_eq_iff] at hi'
            have hfst := congrArg Fin.val hi'.1
            have := i.isLt
            dsimp only at hfst
            omega
          · exfalso
            have hz_c2 : horadamHeadPairEmb y w ∈ c₂.support := by
              rw [hc₂_eq, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
              exact Or.inl (by simpa only [horadamHeadPairEmb_apply] using hw1m)
            rw [Walk.support_map, List.mem_map] at hz_c2
            obtain ⟨⟨i, w''⟩, _, hi⟩ := hz_c2
            change g₂ (i, w'') = _ at hi
            rw [hg₂_app] at hi
            have hw'' : horadamHeadPairEmb y w = horadamHeadPairEmb ⟨b - 1, by omega⟩ w' := by
              simpa only [horadamHeadPairEmb_apply] using hw'
            have hi' := hi.trans hw''
            rw [horadamHeadPairEmb_eq_iff] at hi'
            have hfst := congrArg Fin.val hi'.1
            have := i.isLt
            dsimp only at hfst
            omega
      · intro hw
        right
        by_cases hy_lt : y.val < b - 1
        · have hz_c2 : horadamHeadPairEmb y w ∈ c₂.support := by
            rw [Walk.support_map, List.mem_map]
            refine ⟨(⟨y.val, hy_lt⟩, w), hc₂₀.mem_support (⟨y.val, hy_lt⟩, w), ?_⟩
            change g₂ (⟨y.val, hy_lt⟩, w) = _
            rw [hg₂_app]
          rw [hc₂_eq] at hz_c2
          have hz_c2' : horadamHeadPairEmb y w ∈ c₂'.support := by
            rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hz_c2 ⊢
            rcases hz_c2 with h1 | hq | h2
            · exact Or.inr (Or.inr h1)
            · left
              dsimp only [q] at hq
              rw [Walk.support_map, List.mem_map] at hq
              obtain ⟨⟨i, w'⟩, hiw, hi⟩ := hq
              rw [mem_support_walk_boxProdRight] at hiw
              rw [Walk.support_copy, Walk.support_map, List.mem_map]
              refine ⟨(⟨0, by decide⟩, w'), (hq₂_supp ⟨0, by decide⟩ w').mpr (Or.inl rfl), ?_⟩
              have hi_eq : i = ⟨b - 1 - 1, by omega⟩ := hiw.1
              change g₂ (i, w') = horadamHeadPairEmb y w at hi
              change gFold (⟨0, by decide⟩, w') = _
              rw [← hi, hi_eq, hgFold_app, hg₂_app]; rfl
            · exact Or.inr (Or.inl h2)
          simpa only [horadamHeadPairEmb_apply] using hz_c2'
        · have hy_eq : y = ⟨b - 1, Nat.sub_lt hb1 zero_lt_one⟩ :=
            Fin.ext (by have := y.isLt; dsimp only; omega)
          rw [Walk.mem_support_append_iff]
          left
          rw [Walk.support_copy, Walk.support_map, List.mem_map]
          have hw_pred : P w := by
            refine hw w ?_
            rw [← horadamHeadPairEmb_apply, hy_eq]
          refine ⟨(⟨1, by decide⟩, w), (hq₂_supp ⟨1, by decide⟩ w).mpr (Or.inr hw_pred), ?_⟩
          change gFold (⟨1, by decide⟩, w) = _
          rw [hgFold_app, ← horadamHeadPairEmb_apply, hy_eq]
          exact congrArg (fun j ↦ horadamHeadPairEmb j w) (Fin.ext (by dsimp only; omega))
  · have hb_eq1 : b = 1 := by have := Nat.odd_iff.mp hb; omega
    let c₁₀ := boxProdEvenCycle p₁ hne₁ a ha2 ha_mod
    have hc₁₀ := isHamiltonianCycle_boxProdEvenCycle hp₁ hne₁ a ha2 ha_mod
    let c₁ := c₁₀.map f₁.toHom
    have hc₁ : c₁.IsCycle := hc₁₀.isCycle.map f₁.injective
    obtain ⟨u₁, hu₁⟩ := exists_prefix_boxProdEvenCycle_row_zero hp₁.isPath hne₁ a ha2 ha_mod
    obtain ⟨rest, hrest⟩ :=
      exists_suffix_horadamHamWalk_reverse_headLast_even (m := k) ha1 hb1 ha_mod
    let klast : Fin a := ⟨a - 1, Nat.sub_lt ha1 zero_lt_one⟩
    let emb0 : horadamCube a b (k + 2) ↪g horadamCube a b (k + 3) :=
      horadamHeadSingleEmb (a := a) (b := b) (n := k + 1) ⟨0, ha1⟩
    let embLast : horadamCube a b (k + 1) ↪g horadamCube a b (k + 2) :=
      horadamHeadSingleEmb (a := a) (b := b) (n := k) klast
    have hcomp_row0_pt : ∀ x, f₁ (⟨0, ha1⟩, x) = emb0 x := fun x ↦ by
      rw [headSingleProd_eq]
    have hcomp_row0 :
        ∀ x, f₁ (((pathGraph a).boxProdRight (horadamCube a b (k + 2)) ⟨0, ha1⟩) x) = emb0 x :=
      fun x ↦ hcomp_row0_pt x
    have hq_end : emb0 (embLast (hamEnd a b (k + 1) ha1 hb1)) =
        f₁ (⟨0, ha1⟩, hamEnd a b (k + 2) ha1 hb1) := by
      rw [hcomp_row0_pt]
      congr 1
      rw [horadamHeadSingleEmb_apply]
      conv_rhs => rw [hamEnd_succ]
      simp [klast, ha_mod]
    let wLeft :=
      (u₁.map f₁.toHom).append
        ((rest.map emb0.toHom).copy (hcomp_row0_pt (hamStart a b (k + 2) ha1 hb1)).symm rfl)
    let q := ((p₂.reverse.map embLast.toHom).map emb0.toHom).copy rfl hq_end
    have hc₁_eq : c₁ = wLeft.append q := by
      apply Walk.ext_support
      dsimp only [c₁, c₁₀, wLeft, q]
      rw [hu₁, Walk.map_append, Walk.support_append, Walk.support_append, Walk.support_append]
      simp only [Walk.support_copy]
      have hp1_supp :
          ((p₁.reverse.boxProdRight (pathGraph a) ⟨0, ha1⟩).map f₁.toHom).support =
            (p₁.reverse.map emb0.toHom).support := by
        have hbox := Walk.support_map
          ((pathGraph a).boxProdRight (horadamCube a b (k + 2)) ⟨0, ha1⟩).toHom p₁.reverse
        change (p₁.reverse.boxProdRight (pathGraph a) ⟨0, ha1⟩).support =
          p₁.reverse.support.map (Prod.mk ⟨0, ha1⟩) at hbox
        rw [Walk.support_map, Walk.support_map, hbox, List.map_map]
        congr 1; funext x; exact hcomp_row0_pt x
      rw [hp1_supp, hrest, Walk.map_append, Walk.support_append]
      simp only [Walk.support_copy, Walk.support_map, List.append_assoc]
      rw [List.tail_append_of_ne_nil (by simp [Walk.support_ne_nil])]
    have hc₁_sub : (wLeft.append (q.append Walk.nil)).IsCycle := by
      rw [Walk.append_nil]; exact hc₁_eq ▸ hc₁
    have hq_nil : ¬q.Nil := by
      dsimp only [q]
      rw [Walk.not_nil_iff_lt_length, Walk.length_copy, Walk.length_map, Walk.length_map,
        Walk.length_reverse]
      exact hp₂_len
    let gFold := pairFoldLastSingleEmb a b k ha1 hb1
    have hgFold0 : ∀ w, gFold (⟨0, by decide⟩, w) = emb0 (embLast w) := fun w ↦ by
      change pairFoldLastSingleFun a b k ha1 hb1 (⟨0, by decide⟩, w) = _
      dsimp only [pairFoldLastSingleFun]
      rw [ite_eq_left (by decide)]
    have hgFold1 : ∀ w, gFold (⟨1, by decide⟩, w) = horadamHeadPairEmb ⟨0, hb1⟩ w := fun w ↦ by
      change pairFoldLastSingleFun a b k ha1 hb1 (⟨1, by decide⟩, w) = _
      dsimp only [pairFoldLastSingleFun]
      exact ite_eq_right (by decide)
    have hfold_s : gFold (⟨0, by decide⟩, hamStart a b (k + 1) ha1 hb1) =
        emb0 (embLast (hamStart a b (k + 1) ha1 hb1)) := hgFold0 _
    have hfold_t : gFold (⟨0, by decide⟩, hamEnd a b (k + 1) ha1 hb1) =
        f₁ (⟨0, ha1⟩, hamEnd a b (k + 2) ha1 hb1) := (hgFold0 _).trans hq_end
    let q' := (q₂.reverse.map gFold.toHom).copy hfold_s hfold_t
    have hq' : q'.IsPath := by rw [Walk.isPath_copy]; exact hq₂_path.reverse.map gFold.injective
    have hq'_len : 1 < q'.length := by
      rw [Walk.length_copy, Walk.length_map, Walk.length_reverse]; exact hq₂_len
    have hdisj_rep :
        ∀ z ∈ q'.support, z ∈ (Walk.nil.append wLeft).support →
          z = emb0 (embLast (hamStart a b (k + 1) ha1 hb1)) ∨
          z = f₁ (⟨0, ha1⟩, hamEnd a b (k + 2) ha1 hb1) := by
      intro z hzq' hzw
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hzq'
      obtain ⟨⟨j, w⟩, _, rfl⟩ := hzq'
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by decide⟩ := Fin.ext hj0
        subst hj_eq
        have hmem_q : gFold (⟨0, by decide⟩, w) ∈ q.support := by
          dsimp only [q]
          rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map]
          refine ⟨embLast w, List.mem_map_of_mem ((Walk.support_reverse p₂ ▸ List.mem_reverse).mpr
            (hp₂.mem_support w)), ?_⟩
          exact (hgFold0 w).symm
        exact mem_endpoints_of_isCycle_append_append hc₁_sub hmem_q hzw
      · exfalso
        have hj_eq : j = ⟨1, by decide⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        subst hj_eq
        have hz_c1 : gFold (⟨1, by decide⟩, w) ∈ c₁.support := by
          rw [hc₁_eq, Walk.mem_support_append_iff]; left
          change gFold (⟨1, by decide⟩, w) ∈ (Walk.nil.append wLeft).support at hzw
          simpa only [Walk.nil_append] using hzw
        rw [Walk.support_map, List.mem_map] at hz_c1
        obtain ⟨⟨i, w'⟩, _, hi⟩ := hz_c1
        change f₁ (i, w') = gFold (⟨1, by decide⟩, w) at hi
        rw [hgFold1, headSingleProd_eq] at hi
        exact headSingle_ne_headPair i w' ⟨0, hb1⟩ w hi
    let c := q'.append wLeft
    have hc : c.IsCycle := by
      have hrep := isCycle_replaceSubpath hc₁_sub hq_nil hq' hdisj_rep (Or.inl hq'_len)
      rwa [Walk.nil_append] at hrep
    refine ⟨_, c, hc, ?_, ?_⟩
    · intro z
      rcases horadamVertex_exists_cons a b (k + 1) z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
      · constructor
        · rintro _ w' heq
          exact False.elim (headSingle_ne_headPair x w ⟨b - 1, by omega⟩ w'
            (by simpa only [horadamHeadSingleEmb_apply, horadamHeadPairEmb_apply] using heq))
        · intro _
          have hz_c1 : horadamHeadSingleEmb x w ∈ c₁.support := by
            rw [Walk.support_map, List.mem_map]
            exact ⟨(x, w), hc₁₀.mem_support (x, w), headSingleProd_eq x w⟩
          rw [hc₁_eq, Walk.mem_support_append_iff] at hz_c1
          rw [Walk.mem_support_append_iff]
          rcases hz_c1 with hwl | hq
          · exact Or.inr (by simpa only [horadamHeadSingleEmb_apply] using hwl)
          · left
            dsimp only [q] at hq
            rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hq
            obtain ⟨u, hu_mem, hEq⟩ := hq
            rw [List.mem_map] at hu_mem
            obtain ⟨w', _, rfl⟩ := hu_mem
            change emb0 (embLast w') = horadamHeadSingleEmb x w at hEq
            rw [Walk.support_copy, Walk.support_map, List.mem_map]
            refine ⟨(⟨0, by decide⟩, w'), (Walk.support_reverse q₂ ▸ List.mem_reverse).mpr
              ((hq₂_supp ⟨0, by decide⟩ w').mpr (Or.inl rfl)), ?_⟩
            change gFold (⟨0, by decide⟩, w') = _
            rw [hgFold0, hEq, horadamHeadSingleEmb_apply]
      · have hy0 : y = ⟨b - 1, by omega⟩ := Fin.ext (by have := y.isLt; omega)
        subst hy0
        have hlast_eq : (⟨b - 1, by omega⟩ : Fin b) = ⟨0, hb1⟩ := Fin.ext (by omega)
        constructor
        · intro hmem w' hw'
          rw [Walk.mem_support_append_iff] at hmem
          rcases hmem with hq'm | hwm
          · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq'm
            obtain ⟨⟨j, w''⟩, hjw'', hEq⟩ := hq'm
            rw [Walk.support_reverse, List.mem_reverse] at hjw''
            by_cases hj0 : j.val = 0
            · exfalso
              have hj_eq : j = ⟨0, by decide⟩ := Fin.ext hj0
              subst hj_eq
              change gFold (⟨0, by decide⟩, w'') = _ at hEq
              rw [hgFold0] at hEq
              rw [← horadamHeadPairEmb_apply] at hEq
              exact headSingle_ne_headPair ⟨0, ha1⟩ (embLast w'') ⟨b - 1, by omega⟩ w hEq
            · have hj_eq : j = ⟨1, by decide⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
              subst hj_eq
              change gFold (⟨1, by decide⟩, w'') = _ at hEq
              rw [hgFold1, ← hlast_eq] at hEq
              have hw_eq : horadamHeadPairEmb ⟨b - 1, by omega⟩ w'' =
                  horadamHeadPairEmb ⟨b - 1, by omega⟩ w' := by
                simpa only [horadamHeadPairEmb_apply] using hEq.trans hw'
              rw [horadamHeadPairEmb_eq_iff] at hw_eq
              rw [hq₂_supp] at hjw''
              rw [← hw_eq.2]
              exact hjw''.resolve_left hj0
          · exfalso
            have hz_c1 : horadamHeadPairEmb ⟨b - 1, by omega⟩ w ∈ c₁.support := by
              rw [hc₁_eq, Walk.mem_support_append_iff]
              exact Or.inl (by simpa only [horadamHeadPairEmb_apply] using hwm)
            rw [Walk.support_map, List.mem_map] at hz_c1
            obtain ⟨⟨x, wx⟩, _, hp⟩ := hz_c1
            change f₁ (x, wx) = _ at hp
            rw [headSingleProd_eq] at hp
            exact headSingle_ne_headPair x wx ⟨b - 1, by omega⟩ w hp
        · intro hw
          rw [Walk.mem_support_append_iff]
          left
          rw [Walk.support_copy, Walk.support_map, List.mem_map]
          refine ⟨(⟨1, by decide⟩, w), (Walk.support_reverse q₂ ▸ List.mem_reverse).mpr
            ((hq₂_supp ⟨1, by decide⟩ w).mpr
              (Or.inr (hw w (horadamHeadPairEmb_apply _ w).symm))), ?_⟩
          change gFold (⟨1, by decide⟩, w) = _
          rw [hgFold1, ← hlast_eq, horadamHeadPairEmb_apply]
    · have he_c1 : horadamCanonEdge a b (k + 3) ha2 (by omega) ∈ c₁.edges :=
        canonEdge_mem_edges_boxProdEvenCycle_last ha2 hb1 ha_mod hne₁ (m := k)
      rw [hc₁_eq, Walk.edges_append, List.mem_append] at he_c1
      rcases he_c1 with hwl | hq
      · exact Walk.edges_append _ _ ▸ List.mem_append_right _ hwl
      · exfalso
        rw [horadamCanonEdge_def] at hq
        have hall_q := Walk.fst_mem_support_of_mem_edges q hq
        dsimp only [q] at hall_q
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hall_q
        obtain ⟨u, hu_mem, hw⟩ := hall_q
        rw [List.mem_map] at hu_mem
        obtain ⟨w, _, rfl⟩ := hu_mem
        change emb0 (embLast w) = horadamAllLast a b (k + 3) ha1 at hw
        exact canonEdge_ne_headZero ha2 (embLast w)
          (horadamAllLastFlip a b (k + 3) ha2 (by omega))
          (by
            rw [horadamCanonEdge_def]
            exact congrArg (fun u ↦ s(u, horadamAllLastFlip a b (k + 3) ha2 (by omega))) hw.symm)

private lemma base_evenOdd_three {a b : ℕ} (ha : Even a) (hb : Odd b) (ha2 : 2 ≤ a)
    (hb1 : 1 ≤ b) :
    ∃ (v : HoradamVertex a b 3) (c : (horadamCube a b 3).Walk v v),
      c.IsHamiltonianCycle ∧ horadamCanonEdge a b 3 ha2 (by omega) ∈ c.edges := by
  have ha1 : 1 ≤ a := by omega
  let p₂ := horadamHamWalk a b 1 ha1 hb1
  have hp₂ : p₂.IsHamiltonian := horadamHamWalk_isHamiltonian a b 1 ha1 hb1
  have hcard_even : Fintype.card (HoradamVertex a b 1) % 2 = 0 := by
    rw [card_horadamVertex, horadamCount_one]; exact Nat.even_iff.mp ha
  have hlen_p2 : p₂.length % 2 = 1 := by
    rw [hp₂.length_eq, card_horadamVertex, horadamCount_one]; have := Nat.even_iff.mp ha; omega
  obtain ⟨v, c, hc, hsupp, hed⟩ :=
    base_evenOdd_fold ha hb ha2 hb1 0 (fun _ ↦ True) (boxProdPathFold 1 p₂)
      (isHamiltonian_boxProdPathFold 1 hp₂ hcard_even).isPath
      (by have := length_boxProdPathFold_ge (by decide : 1 ≤ 1) p₂ hlen_p2; omega)
      (fun i w ↦ by
        rw [mem_support_boxProdPathFold 1 p₂ hlen_p2 (i, w)]
        simp [hp₂.mem_support w])
  refine ⟨v, c, ?_, hed⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  exact ⟨hc, fun z ↦ (hsupp z).mpr fun _ _ ↦ trivial⟩

private lemma base_evenOdd_four {a b : ℕ} (ha : Even a) (hb : Odd b) (ha2 : 2 ≤ a)
    (hb1 : 1 ≤ b) :
    ∃ (v : HoradamVertex a b 4) (c : (horadamCube a b 4).Walk v v),
      c.IsCycle ∧
      (∃ z : HoradamVertex a b 4, ∀ w : HoradamVertex a b 4, w ∈ c.support ↔ w ≠ z) ∧
      horadamCanonEdge a b 4 ha2 (by decide) ∈ c.edges := by
  have ha1 : 1 ≤ a := by omega
  let p₂ := horadamHamWalk a b 2 ha1 hb1
  have hp₂ : p₂.IsHamiltonian := horadamHamWalk_isHamiltonian a b 2 ha1 hb1
  have hne₂ : hamEnd a b 2 ha1 hb1 ≠ hamStart a b 2 ha1 hb1 :=
    (hamStart_ne_hamEnd ha1 hb1 (by decide) (Or.inl (by decide))).symm
  have hp₂_nil : ¬p₂.Nil := fun h ↦ hne₂ h.eq
  have hcard_odd : Fintype.card (HoradamVertex a b 2) % 2 = 1 := by
    rw [card_horadamVertex, horadamCount_add_two, horadamCount_one, horadamCount_zero, mul_one]
    have ha_mod : a % 2 = 0 := Nat.even_iff.mp ha
    have hb_mod : b % 2 = 1 := Nat.odd_iff.mp hb
    have haa : (a * a) % 2 = 0 := by rw [Nat.mul_mod, ha_mod]
    omega
  obtain ⟨v, c, hc, hsupp, hed⟩ :=
    base_evenOdd_fold ha hb ha2 hb1 1 (fun w ↦ w ≠ hamStart a b 2 ha1 hb1)
      (foldDropLast p₂ hp₂_nil)
      (isPath_foldDropLast hp₂ hcard_odd hp₂_nil)
      (by have := three_le_length_foldDropLast hp₂ hcard_odd hp₂_nil; omega)
      (fun i w ↦ by
        rw [mem_support_foldDropLast hp₂ hcard_odd hp₂_nil (i, w)]
        have hi_lt := i.isLt
        constructor
        · intro hne
          by_cases hi0 : i.val = 0
          · exact Or.inl hi0
          · exact Or.inr fun hw ↦ hne (Prod.ext (Fin.ext (by dsimp only; omega)) hw)
        · rintro (hi0 | hne) heq
          · have := congrArg Fin.val (Prod.ext_iff.mp heq).1; dsimp only at this; omega
          · exact hne (Prod.ext_iff.mp heq).2)
  refine ⟨v, c, hc,
    ⟨horadamHeadPairEmb ⟨b - 1, by omega⟩ (hamStart a b 2 ha1 hb1), fun w ↦ ?_⟩, hed⟩
  rw [hsupp w]
  constructor
  · intro h heq; exact h _ heq rfl
  · intro hne w' hw' heq; apply hne; rw [hw', heq]

/-- Stronger inductive form of Theorem 14: when `a` is even (`2 ≤ a`) and `b` is odd, every odd
dimension `n = 2 * m + 3` admits a Hamiltonian cycle containing `horadamCanonEdge`. -/
theorem exists_isHamiltonianCycle_horadamCube_even_odd {a b : ℕ} (ha : Even a) (hb : Odd b)
    (ha2 : 2 ≤ a) :
    ∀ m : ℕ, ∃ (v : HoradamVertex a b (2 * m + 3)) (c : (horadamCube a b (2 * m + 3)).Walk v v),
      c.IsHamiltonianCycle ∧ horadamCanonEdge a b (2 * m + 3) ha2 (by omega) ∈ c.edges
  | 0 =>
    have hb1 : 1 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
    base_evenOdd_three ha hb ha2 hb1
  | m + 1 => by
    have hb1 : 1 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
    obtain ⟨v_sub, c_sub, hc_sub, he_sub⟩ :=
      exists_isHamiltonianCycle_horadamCube_even_odd ha hb ha2 m
    obtain ⟨v, c, hc, hsupp, he⟩ :=
      spliceLastSlice_even_odd ha hb ha2 hb1 (k := 2 * m + 2) (by omega) v_sub c_sub hc_sub.isCycle
        he_sub
    refine ⟨v, c, ?_, he⟩
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    exact ⟨hc, fun z ↦ (hsupp z).mpr fun w _ ↦ hc_sub.mem_support w⟩

/-- **Theorem 14**: When `a` is even (`2 ≤ a`), `b` is odd, and `3 ≤ n` is odd, the
Horadam cube $\Pi^{a,b}_n$ is Hamiltonian. -/
theorem isHamiltonian_horadamCube_even_odd {a b n : ℕ} (ha : Even a) (hb : Odd b)
    (ha2 : 2 ≤ a) (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    (horadamCube a b n).IsHamiltonian := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := by
    obtain ⟨t, ht⟩ := hn_odd
    exact ⟨t - 1, by omega⟩
  obtain ⟨_, _, hc, _⟩ := exists_isHamiltonianCycle_horadamCube_even_odd ha hb ha2 m
  exact hc.isHamiltonian

private lemma exists_nearHamiltonianCycle_even_odd_aux {a b : ℕ} (ha : Even a) (hb : Odd b)
    (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) :
    ∀ m : ℕ, ∃ (v : HoradamVertex a b (2 * m + 4)) (c : (horadamCube a b (2 * m + 4)).Walk v v),
      c.IsCycle ∧
      (∃ z : HoradamVertex a b (2 * m + 4),
        ∀ w : HoradamVertex a b (2 * m + 4), w ∈ c.support ↔ w ≠ z) ∧
      horadamCanonEdge a b (2 * m + 4) ha2 (by omega) ∈ c.edges
  | 0 => base_evenOdd_four ha hb ha2 hb1
  | m + 1 => by
    obtain ⟨v_sub, c_sub, hc_sub, ⟨z_sub, hz_sub⟩, he_sub⟩ :=
      exists_nearHamiltonianCycle_even_odd_aux ha hb ha2 hb1 m
    obtain ⟨v, c, hc, hsupp, he⟩ :=
      spliceLastSlice_even_odd ha hb ha2 hb1 (k := 2 * m + 3) (by omega) v_sub c_sub hc_sub he_sub
    refine ⟨v, c, hc, ⟨horadamHeadPairEmb ⟨b - 1, by omega⟩ z_sub, fun w ↦ ?_⟩, he⟩
    rw [hsupp w]
    constructor
    · intro h heq
      apply (hz_sub z_sub).mp (h z_sub heq) rfl
    · intro hne w' hw'
      apply (hz_sub w').mpr
      intro heq
      apply hne
      rw [hw', heq]

/-- **Near-Hamiltonian cycles in even dimension** (`main.tex` lines 1204–1206): when `a` is even
(`2 ≤ a`), `b` is odd, and `4 ≤ n` is even, $\Pi^{a,b}_n$ contains a cycle of length
$s^{a,b}_n - 1$ visiting every vertex except one. -/
theorem exists_nearHamiltonianCycle_horadamCube_even_odd {a b n : ℕ} (ha : Even a) (hb : Odd b)
    (ha2 : 2 ≤ a) (hn_even : Even n) (hn4 : 4 ≤ n) :
    ∃ (v : HoradamVertex a b n) (c : (horadamCube a b n).Walk v v),
      c.IsCycle ∧ c.length = horadamCount a b n - 1 ∧
        ∃ z : HoradamVertex a b n, ∀ w : HoradamVertex a b n, w ∈ c.support ↔ w ≠ z := by
  have hb1 : 1 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 4 := by
    obtain ⟨t, ht⟩ := hn_even
    exact ⟨t - 2, by omega⟩
  obtain ⟨v, c, hc, ⟨z, hz⟩, _⟩ := exists_nearHamiltonianCycle_even_odd_aux ha hb ha2 hb1 m
  refine ⟨v, c, hc, ?_, z, hz⟩
  have htail_eq : c.support.tail.toFinset = Finset.univ.erase z := by
    ext w
    rw [List.mem_toFinset, Finset.mem_erase, and_iff_left (Finset.mem_univ w), ← hz w]
    constructor
    · exact List.mem_of_mem_tail
    · intro hw
      have hcons := c.cons_tail_support
      rw [← hcons, List.mem_cons] at hw
      rcases hw with rfl | hwt
      · exact c.end_mem_tail_support hc.not_nil
      · exact hwt
  have hlen_tail : c.support.tail.length = c.length := by
    have hcons := c.cons_tail_support
    have hlen := congrArg List.length hcons
    rw [Walk.length_support, List.length_cons] at hlen
    omega
  rw [← hlen_tail, ← List.toFinset_card_of_nodup hc.support_nodup, htail_eq,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, card_horadamVertex]

end Papers.arxiv_2410_03193
