module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Turán
   problems for a matching and long cycles", arXiv:2412.18853 (v1),
   https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.ExtremalGraphTheory.AlphaCoreDisintegration

import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Helpers for the Kopylov–Woodall Equality Characterization

Shared combinatorial, degree-counting, $\alpha$-disintegration core, cut-vertex, and extremal
split-graph pullback lemmas extracted for the modular proof of the equality case of Theorem 1.1
(Kopylov–Woodall) from `arXiv:2412.18853v1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

section Helpers

/-- The number of edges of a finite simple graph equals the number of its `2`-cliques. -/
theorem card_edgeFinset_eq_card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card = (G.cliqueFinset 2).card := by
  refine Finset.card_bij (fun e _ ↦ e.toFinset) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
    (fun T hT ↦ ?_)
  · rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    rw [mem_cliqueFinset_iff, isNClique_iff, Sym2.toFinset_mk_eq]
    refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair huv.ne⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hxy rfl).elim
  · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [mem_edgeFinset] at he₁
    simp only [Sym2.toFinset_mk_eq] at h
    have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := h ▸ Finset.mem_insert_self u₁ {v₁}
    have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
    · exact absurd rfl he₁.ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl he₁.ne
  · rw [mem_cliqueFinset_iff, isNClique_iff, Finset.card_eq_two] at hT
    obtain ⟨hcl, u, v, huv, rfl⟩ := hT
    exact ⟨s(u, v), mem_edgeFinset.mpr (hcl (by simp) (by simp) huv), Sym2.toFinset_mk_eq⟩

/-- A finite simple graph whose edges all touch `A` or lie inside `C`, with `|A| = a`,
`|C| = k - 2 * a`, and edge count `extremalCliqueCount |V| k a 2`, is isomorphic to
`extremalSplitGraph |V| k a`. -/
theorem exists_iso_extremalSplitGraph_of_edge_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k a : ℕ} (hka : 2 * a ≤ k) (hn : k ≤ Fintype.card V)
    {A C : Finset V} (hdisj : Disjoint A C) (hA : A.card = a) (hC : C.card = k - 2 * a)
    (hadj : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A ∨ (u ∈ C ∧ v ∈ C))
    (heq : G.edgeFinset.card = extremalCliqueCount (Fintype.card V) k a 2) :
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k a) := by
  classical
  set n := Fintype.card V; set B : Finset V := Finset.univ \ (A ∪ C)
  have hAC_card : (A ∪ C).card = k - a := by rw [Finset.card_union_of_disjoint hdisj, hA, hC]; omega
  have hB_card : B.card = n - (k - a) := by
    dsimp only [B]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      hAC_card]
  have eA : A ≃ Fin a := Fintype.equivFinOfCardEq (by simp [hA])
  have eC : C ≃ Fin (k - 2 * a) := Fintype.equivFinOfCardEq (by simp [hC])
  have eB : B ≃ Fin (n - (k - a)) := Fintype.equivFinOfCardEq (by simp [hB_card])
  have memB : ∀ v, v ∉ A → v ∉ C → v ∈ B := fun v h1 h2 ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩
  let f : V → Fin n := fun v ↦
    if hvA : v ∈ A then ⟨(eA ⟨v, hvA⟩).1, by have := (eA ⟨v, hvA⟩).isLt; omega⟩
    else if hvC : v ∈ C then ⟨a + (eC ⟨v, hvC⟩).1, by have := (eC ⟨v, hvC⟩).isLt; omega⟩
    else ⟨(k - a) + (eB ⟨v, memB v hvA hvC⟩).1, by have := (eB ⟨v, memB v hvA hvC⟩).isLt; omega⟩
  have hfA : ∀ v (hv : v ∈ A), (f v).1 = (eA ⟨v, hv⟩).1 :=
    fun _ hv ↦ by simp only [f, hv, ↓reduceDIte]
  have hfC : ∀ v (hvA : v ∉ A) (hvC : v ∈ C), (f v).1 = a + (eC ⟨v, hvC⟩).1 :=
    fun _ h1 h2 ↦ by simp only [f, h1, h2, ↓reduceDIte]
  have hfB : ∀ v (hvA : v ∉ A) (hvC : v ∉ C), (f v).1 = (k - a) + (eB ⟨v, memB _ hvA hvC⟩).1 :=
    fun _ h1 h2 ↦ by simp only [f, h1, h2, ↓reduceDIte]
  have hrange : ∀ v, (v ∈ A → (f v).1 < a) ∧ (v ∉ A → v ∈ C → a ≤ (f v).1 ∧ (f v).1 < k - a) ∧
      (v ∉ A → v ∉ C → k - a ≤ (f v).1) := fun v ↦
    ⟨fun h ↦ by rw [hfA v h]; exact (eA ⟨v, h⟩).isLt,
     fun h1 h2 ↦ by rw [hfC v h1 h2]; have := (eC ⟨v, h2⟩).isLt; omega,
     fun h1 h2 ↦ by rw [hfB v h1 h2]; omega⟩
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    have hval := congrArg Fin.val huv; have ru := hrange u; have rv := hrange v
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [hfA u huA, hfA v hvA] at hval; exact congrArg Subtype.val (eA.injective (Fin.ext hval))
    · by_cases hvC : v ∈ C <;> [have := rv.2.1 hvA hvC; have := rv.2.2 hvA hvC] <;>
        have := ru.1 huA <;> omega
    · by_cases huC : u ∈ C <;> [have := ru.2.1 huA huC; have := ru.2.2 huA huC] <;>
        have := rv.1 hvA <;> omega
    · by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · rw [hfC u huA huC, hfC v hvA hvC] at hval
        exact congrArg Subtype.val (eC.injective (Fin.ext (Nat.add_left_cancel hval)))
      · have := ru.2.1 huA huC; have := rv.2.2 hvA hvC; omega
      · have := ru.2.2 huA huC; have := rv.2.1 hvA hvC; omega
      · rw [hfB u huA huC, hfB v hvA hvC] at hval
        exact congrArg Subtype.val (eB.injective (Fin.ext (Nat.add_left_cancel hval)))
  let e : V ≃ Fin n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n]⟩)
  let H : SimpleGraph V := (extremalSplitGraph n k a).comap e
  have hGH : G ≤ H := fun u v huv ↦ by
    change (extremalSplitGraph n k a).Adj (e u) (e v); rw [extremalSplitGraph_adj]
    refine ⟨e.injective.ne huv.ne, ?_⟩
    rcases hadj u v huv with hu | hv | ⟨hu, hv⟩
    · exact Or.inl ((hrange u).1 hu)
    · exact Or.inr (Or.inl ((hrange v).1 hv))
    · exact Or.inr (Or.inr ⟨((hrange u).2.1 (Finset.disjoint_right.mp hdisj hu) hu).2,
        ((hrange v).2.1 (Finset.disjoint_right.mp hdisj hv) hv).2⟩)
  have hH_card : H.edgeFinset.card = extremalCliqueCount n k a 2 := by
    rw [← card_edgeFinset_extremalSplitGraph hka (by omega : k - a ≤ n)]
    refine Finset.card_bij (fun s _ ↦ s.map e)
      (fun s hs ↦ by
        induction s using Sym2.ind with | _ u v => rw [mem_edgeFinset] at hs ⊢; exact hs)
      (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun s hs ↦ by
        induction s using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset] at hs
        refine ⟨s(e.symm u, e.symm v), mem_edgeFinset.mpr ?_, by simp⟩
        change (extremalSplitGraph n k a).Adj (e (e.symm u)) (e (e.symm v)); simpa using hs)
  have hEqFin : G.edgeFinset = H.edgeFinset := Finset.eq_of_subset_of_card_le
    (fun s hs ↦ by
      induction s using Sym2.ind with | _ u v => rw [mem_edgeFinset] at hs ⊢; exact hGH hs)
    (by omega)
  have hEq : G = H := by
    ext u v; by_cases huv : u = v
    · subst huv; simp
    · have hmem : s(u, v) ∈ G.edgeFinset ↔ s(u, v) ∈ H.edgeFinset := by rw [hEqFin]
      simpa [mem_edgeFinset] using hmem
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ by rw [hEq]; rfl }⟩

/-- Twice `m.choose 2` equals `m * (m - 1)`. -/
theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- Strict discrete convexity of `extremalCliqueCount n k a 2` in `a`. -/
theorem extremalCliqueCount_two_strict_convex {n k a : ℕ} (ha : a + 2 ≤ k) (hn : k ≤ n) :
    2 * extremalCliqueCount n k (a + 1) 2 + 3 =
      extremalCliqueCount n k a 2 + extremalCliqueCount n k (a + 2) 2 := by
  have hchoose : ∀ m : ℕ, 2 * (m + 1).choose 2 + 1 = m.choose 2 + (m + 2).choose 2 := fun m ↦ by
    have h0 := two_mul_choose_two m
    have h1 := two_mul_choose_two (m + 1)
    have h2 := two_mul_choose_two (m + 2)
    have hp1 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      rcases m with _ | m
      · simp
      · have hsub : m + 1 + 1 - 1 = m + 1 := by omega
        rw [hsub, Nat.add_sub_cancel]; ring
    have hp2 : (m + 2) * (m + 2 - 1) = m * (m - 1) + 4 * m + 2 := by
      rcases m with _ | m
      · simp
      · have hsub : m + 1 + 2 - 1 = m + 2 := by omega
        rw [hsub, Nat.add_sub_cancel]; ring
    omega
  rw [extremalCliqueCount_eq_of_le (by omega) hn, extremalCliqueCount_eq_of_le (by omega) hn,
    extremalCliqueCount_eq_of_le ha hn]
  have hs : (2 - 1 : ℕ) = 1 := rfl
  simp only [hs, Nat.choose_one_right]
  have hk1 : k - (a + 1) = (k - (a + 2)) + 1 := by omega
  have hk0 : k - a = (k - (a + 2)) + 2 := by omega
  have hnk1 : n - k + (a + 1) = (n - k + a) + 1 := by omega
  have hnk2 : n - k + (a + 2) = (n - k + a) + 2 := by omega
  rw [hk1, hk0, hnk1, hnk2]
  have hc := hchoose (k - (a + 2))
  nlinarith

/-- Any `a ∈ [2, ⌊(k - 1)/2⌋]` where `extremalCliqueCount n k a 2` reaches at least
`max (f₂(n, k, 2)) (f₂(n, k, ⌊(k - 1)/2⌋))` must be `2` or `(k - 1) / 2`. -/
theorem eq_two_or_half_of_extremalCliqueCount_ge {n k a : ℕ} (hk : 5 ≤ k) (hn : k ≤ n)
    (ha2 : 2 ≤ a) (hat : a ≤ (k - 1) / 2)
    (hge : max (extremalCliqueCount n k 2 2) (extremalCliqueCount n k ((k - 1) / 2) 2) ≤
      extremalCliqueCount n k a 2) :
    a = 2 ∨ a = (k - 1) / 2 := by
  set t := (k - 1) / 2
  let I := Finset.Icc 2 t
  have hIne : I.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨m, hmI, hmmax⟩ := Finset.exists_max_image I (fun x ↦ extremalCliqueCount n k x 2) hIne
  rw [Finset.mem_Icc] at hmI
  have hm_end : m = 2 ∨ m = t := by
    by_contra hnot; push Not at hnot
    have hconv := extremalCliqueCount_two_strict_convex (n := n) (k := k) (a := m - 1)
      (by omega) hn
    have hm1 : m - 1 + 1 = m := by omega
    have hm2 : m - 1 + 2 = m + 1 := by omega
    rw [hm1, hm2] at hconv
    have h1 := hmmax (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 := hmmax (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    omega
  have ha_max : extremalCliqueCount n k m 2 ≤ extremalCliqueCount n k a 2 := by
    rcases hm_end with rfl | rfl
    · exact le_trans (le_max_left _ _) hge
    · exact le_trans (le_max_right _ _) hge
  by_contra hnot; push Not at hnot
  have hconv := extremalCliqueCount_two_strict_convex (n := n) (k := k) (a := a - 1)
    (by omega) hn
  have ha1 : a - 1 + 1 = a := by omega
  have ha2' : a - 1 + 2 = a + 1 := by omega
  rw [ha1, ha2'] at hconv
  have h1 := (hmmax (a - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans ha_max
  have h2 := (hmmax (a + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans ha_max
  omega

/-- Two internally disjoint paths `P` and `Q` between distinct vertices `x` and `y` with
`P.length + Q.length ≥ 3` form a cycle `P.append Q.reverse`. -/
theorem isCycle_append_reverse_of_disjoint {V : Type*} {G : SimpleGraph V} {x y : V}
    {P Q : G.Walk x y} (hP : P.IsPath) (hQ : Q.IsPath) (hxy : x ≠ y)
    (hdisj : ∀ z, z ∈ P.support → z ∈ Q.support → z = x ∨ z = y)
    (hlen : 3 ≤ P.length + Q.length) : (P.append Q.reverse).IsCycle := by
  have len_eq_one : ∀ {R : G.Walk x y}, R.IsPath → s(x, y) ∈ R.edges → R.length = 1 := by
    intro R hR heR
    cases R with
    | nil => simp at heR
    | @cons _ w _ h R' =>
      simp only [Walk.edges_cons, List.mem_cons] at heR
      rcases heR with he1 | he'
      · rcases Sym2.eq_iff.mp he1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · cases R' with
          | nil => simp
          | cons _ R'' =>
            have hnd := hR.of_cons.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact absurd (Walk.end_mem_support R'') hnd.1
        · exact absurd rfl h.ne
      · have hnd := hR.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact absurd (Walk.fst_mem_support_of_mem_edges R' he') hnd.1
  have hQrev : Q.reverse.IsPath := hQ.reverse
  have htrail : (P.append Q.reverse).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hP.isTrail.edges_nodup, hQrev.isTrail.edges_nodup, fun e heP e' heQ heq ↦ ?_⟩
    subst heq; rw [Walk.edges_reverse, List.mem_reverse] at heQ
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (Walk.adj_of_mem_edges P heP).ne
    have hse : s(a, b) = s(x, y) := by
      rcases hdisj a (Walk.fst_mem_support_of_mem_edges P heP)
          (Walk.fst_mem_support_of_mem_edges Q heQ) with rfl | rfl <;>
      rcases hdisj b (Walk.snd_mem_support_of_mem_edges P heP)
          (Walk.snd_mem_support_of_mem_edges Q heQ) with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab
    rw [hse] at heP heQ
    have := len_eq_one hP heP; have := len_eq_one hQ heQ; omega
  have hne : P.append Q.reverse ≠ Walk.nil := fun hnil ↦ by
    have h0 : (P.append Q.reverse).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_append, Walk.length_reverse] at h0; omega
  have hsupp : (P.append Q.reverse).support.tail.Nodup := by
    have hP_eq : P.support = x :: P.support.tail := by cases P <;> simp
    have htail : (P.append Q.reverse).support.tail =
        P.support.tail ++ Q.reverse.support.tail := by
      conv_lhs => rw [Walk.support_append, hP_eq, List.cons_append, List.tail_cons]
    rw [htail, List.nodup_append]
    refine ⟨hP.support_nodup.tail, hQrev.support_nodup.tail, fun z hzP w hwQ hzw ↦ ?_⟩
    subst hzw
    rcases hdisj z (List.mem_of_mem_tail hzP)
        (by simpa [Walk.support_reverse] using List.mem_of_mem_tail hwQ) with rfl | rfl
    · exact hP.start_notMem_tail_support hzP
    · exact hQrev.start_notMem_tail_support hwQ
  exact ⟨⟨htrail, hne⟩, hsupp⟩

/-- Any two distinct vertices in a finite clique `H` are joined by a path visiting exactly `H`
of length `H.card - 1`. -/
theorem exists_clique_path {V : Type*} {G : SimpleGraph V} {H : Finset V}
    (hcl : G.IsClique (H : Set V)) {x y : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length + 1 = H.card ∧ ∀ z, z ∈ p.support ↔ z ∈ H := by
  classical
  suffices h : ∀ n : ℕ, 2 ≤ n → ∀ (S : Finset V) (a b : V),
      S.card = n → G.IsClique (S : Set V) → a ∈ S → b ∈ S → a ≠ b →
      ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = S.card ∧ ∀ z, z ∈ p.support ↔ z ∈ S from
    h H.card (Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩) H x y rfl hcl hx hy hxy
  intro n
  induction n with
  | zero => intro h2; omega
  | succ n ih =>
    intro h2 S a b hcard hclS ha hb hab
    rcases eq_or_ne n 1 with rfl | hn1
    · refine ⟨Walk.cons (hclS ha hb hab) .nil, ?_, by simp [hcard], fun z ↦ ?_⟩
      · simp [Walk.isPath_def, hab]
      · have hS : S = {a, b} :=
          (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hab, hcard])).symm
        rw [hS]; simp
    · have hne_rest : ((S.erase a).erase b).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hcard]; omega)
      obtain ⟨c, hc⟩ := hne_rest
      have hcb : c ≠ b := Finset.ne_of_mem_erase hc
      have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hcS' : c ∈ S.erase a := Finset.mem_of_mem_erase hc
      have hbS' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      obtain ⟨q, hq, hqlen, hqsupp⟩ := ih (by omega) (S.erase a) c b
        (by rw [Finset.card_erase_of_mem ha, hcard]; omega)
        (hclS.subset (Finset.erase_subset a S)) hcS' hbS' hcb
      have hac : G.Adj a c := hclS ha (Finset.mem_of_mem_erase hcS') hca.symm
      have haq : a ∉ q.support := fun h ↦ Finset.notMem_erase a S ((hqsupp a).mp h)
      refine ⟨Walk.cons hac q, Walk.IsPath.cons hq haq, ?_, fun z ↦ ?_⟩
      · rw [Walk.length_cons]; rw [Finset.card_erase_of_mem ha] at hqlen; omega
      · rw [Walk.support_cons, List.mem_cons, hqsupp, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (· ▸ ha) And.right,
          fun hz ↦ if hza : z = a then Or.inl hza else Or.inr ⟨hza, hz⟩⟩

/-- In a `C_{≥ k}`-free graph (`3 ≤ k`), a path `P` between distinct vertices of a clique `H`
that is internally disjoint from `H` satisfies `H.card - 1 + P.length < k`. -/
theorem isLongCycle_of_clique_path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hcyc : G.IsLongCycleFree k) {H : Finset V} (hclq : G.IsClique (H : Set V))
    {x y : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y)
    {P : G.Walk x y} (hP : P.IsPath)
    (hdisj : ∀ z ∈ P.support, z ∈ H → z = x ∨ z = y)
    (hlen : k ≤ H.card - 1 + P.length) (hk3 : 3 ≤ k) : False := by
  obtain ⟨Q, hQ, hQlen, hQsupp⟩ := exists_clique_path hclq hx hy hxy
  have hc := isCycle_append_reverse_of_disjoint hQ hP hxy
    (fun z hzQ hzP ↦ hdisj z hzP ((hQsupp z).mp hzQ)) (by omega)
  have hlen' : k ≤ (Q.append P.reverse).length := by
    rw [Walk.length_append, Walk.length_reverse]; omega
  exact not_lt_of_ge hlen' (hcyc _ hc)

/-- If every vertex in `A` is adjacent to every vertex in `B` (`Disjoint A B`) and
`SA ⊆ A`, `SB ⊆ B` satisfy `SA.card = SB.card + 1`, then distinct `x, y ∈ SA` are joined by an
alternating path of length `2 * SB.card` supported on `SA ∪ SB`. -/
theorem exists_alternating_path_finset {V : Type*} {G : SimpleGraph V} {A B SA SB : Finset V}
    (hdisj : Disjoint A B) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hSA : SA ⊆ A) (hSB : SB ⊆ B) (hcard : SA.card = SB.card + 1)
    {x y : V} (hx : x ∈ SA) (hy : y ∈ SA) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * SB.card ∧
      ∀ z, z ∈ p.support ↔ z ∈ SA ∨ z ∈ SB := by
  classical
  suffices h : ∀ m : ℕ, 1 ≤ m → ∀ (SA SB : Finset V) (a b : V),
      SA ⊆ A → SB ⊆ B → SA.card = m + 1 → SB.card = m → a ∈ SA → b ∈ SA → a ≠ b →
      ∃ p : G.Walk a b, p.IsPath ∧ p.length = 2 * SB.card ∧
        ∀ z, z ∈ p.support ↔ z ∈ SA ∨ z ∈ SB by
    have h2 : 2 ≤ SA.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
    exact h SB.card (by omega) SA SB x y hSA hSB hcard rfl hx hy hxy
  intro m
  induction m with
  | zero => intro h1; omega
  | succ m ih =>
    intro _ SA SB a b hSA hSB hSAc hSBc ha hb hab
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < SB.card)
    have haA : a ∈ A := hSA ha; have hbA : b ∈ A := hSA hb; have hvB : v ∈ B := hSB hv
    have hav : a ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hvB)
    have hbv : b ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hbA (h ▸ hvB)
    rcases eq_or_ne m 0 with rfl | hm0
    · have hSA_eq : SA = {a, b} := (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hab, hSAc])).symm
      have hSB_eq : SB = {v} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hv) (by rw [Finset.card_singleton, hSBc])).symm
      refine ⟨Walk.cons (hadj a haA v hvB) (Walk.cons (hadj b hbA v hvB).symm .nil), ?_,
        by simp [hSBc], fun z ↦ ?_⟩
      · simp [Walk.isPath_def, hav, hab, hbv.symm]
      · rw [hSA_eq, hSB_eq]
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false, Finset.mem_insert, Finset.mem_singleton]
        tauto
    · have hc_ne : ((SA.erase a).erase b).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hSAc]; omega)
      obtain ⟨c, hc⟩ := hc_ne
      have hcb : c ≠ b := Finset.ne_of_mem_erase hc
      have hcSA' : c ∈ SA.erase a := Finset.mem_of_mem_erase hc
      have hbSA' : b ∈ SA.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      obtain ⟨q, hq, hqlen, hqsupp⟩ := ih (by omega) (SA.erase a) (SB.erase v) c b
        ((Finset.erase_subset a SA).trans hSA) ((Finset.erase_subset v SB).trans hSB)
        (by rw [Finset.card_erase_of_mem ha, hSAc]; omega)
        (by rw [Finset.card_erase_of_mem hv, hSBc]; omega) hcSA' hbSA' hcb
      have hvq : v ∉ q.support := fun h ↦ by
        rcases (hqsupp v).mp h with hv1 | hv2
        · exact Finset.disjoint_left.mp hdisj (hSA (Finset.mem_of_mem_erase hv1)) hvB
        · exact Finset.notMem_erase v SB hv2
      have hvc : G.Adj v c := (hadj c (hSA (Finset.mem_of_mem_erase hcSA')) v hvB).symm
      have haq : a ∉ (Walk.cons hvc q).support := by
        rw [Walk.support_cons, List.mem_cons]
        rintro (rfl | haq')
        · exact hav rfl
        · rcases (hqsupp a).mp haq' with ha1 | ha2
          · exact Finset.notMem_erase a SA ha1
          · exact Finset.disjoint_left.mp hdisj haA (hSB (Finset.mem_of_mem_erase ha2))
      refine ⟨Walk.cons (hadj a haA v hvB) (Walk.cons hvc q),
        Walk.IsPath.cons (Walk.IsPath.cons hq hvq) haq, ?_, fun z ↦ ?_⟩
      · rw [Walk.length_cons, Walk.length_cons, hqlen, Finset.card_erase_of_mem hv, hSBc]; omega
      · rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons, hqsupp,
          Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl | ⟨_, h⟩ | ⟨_, h⟩)
          · exact Or.inl ha
          · exact Or.inr hv
          · exact Or.inl h
          · exact Or.inr h
        · rintro (hz | hz)
          · by_cases hza : z = a
            · exact Or.inl hza
            · exact Or.inr (Or.inr (Or.inl ⟨hza, hz⟩))
          · by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · exact Or.inr (Or.inr (Or.inr ⟨hzv, hz⟩))

end Helpers

section StructuralLemmas

/-- In a `2`-connected `C_{≥ k}`-free graph on `k` vertices (`5 ≤ k`) where every non-adjacent
pair is joined by a path of length at least `k - 1`, non-adjacent vertices satisfy
`G.degree u + G.degree v ≤ k - 1`. -/
theorem degree_add_degree_le_of_not_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hcard : Fintype.card V = k)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length)
    {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v) :
    G.degree u + G.degree v ≤ k - 1 := by
  classical
  obtain ⟨p, hp, hplen⟩ := hmax huv hadj
  have hsup_len : p.support.length = p.length + 1 := Walk.length_support p
  have huniv : p.support.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hp.support_nodup, hsup_len] at hle ⊢
    omega
  obtain ⟨_, c, hc, hclen⟩ :=
    exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two h2 p hp (by omega)
  rw [huniv, Finset.inter_univ, Finset.inter_univ, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at hclen
  have hlt : c.length < k := hcyc c hc
  omega

/-- The edge count of `G.induce S` equals the number of edges of `G` whose endpoints both lie
in `S`. -/
theorem card_edgeFinset_induce_eq_card_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    [DecidablePred fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ S] :
    (G.induce S).edgeFinset.card = (G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ S).card := by
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun z hz ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _
  · intro _ _ _ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ x y =>
    exact ⟨s(⟨x, he.2 x (Sym2.mem_mk_left x y)⟩, ⟨y, he.2 y (Sym2.mem_mk_right x y)⟩),
      mem_edgeFinset.mpr he.1, rfl⟩

/-- Deleting `v ∈ S` reduces the edge count of `G.induce S` by `(G.neighborFinset v ∩ S).card`. -/
theorem card_edgeFinset_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce (S.erase v : Set V)).edgeFinset.card + (G.neighborFinset v ∩ S).card := by
  classical
  rw [card_edgeFinset_induce_eq_card_filter, card_edgeFinset_induce_eq_card_filter]
  have hsplit : G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (S : Set V)) =
      G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (S.erase v : Set V)) ∪
      G.edgeFinset.filter (fun e ↦ (∀ z ∈ e, z ∈ (S : Set V)) ∧ v ∈ e) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun ⟨he, hS⟩ ↦ ?_, ?_⟩
    · by_cases hve : v ∈ e
      · exact Or.inr ⟨he, hS, hve⟩
      · exact Or.inl ⟨he, fun z hz ↦ ⟨fun hzv ↦ hve (hzv ▸ hz), hS z hz⟩⟩
    · rintro (⟨he, hE⟩ | ⟨he, hS, _⟩)
      · exact ⟨he, fun z hz ↦ (hE z hz).2⟩
      · exact ⟨he, hS⟩
  have hdisj : Disjoint
      (G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (S.erase v : Set V)))
      (G.edgeFinset.filter (fun e ↦ (∀ z ∈ e, z ∈ (S : Set V)) ∧ v ∈ e)) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_erase.mp ((Finset.mem_filter.mp h1).2 v (Finset.mem_filter.mp h2).2.2)).1 rfl
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine (Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_).symm
  · intro u hu
    rw [Finset.mem_inter, mem_neighborFinset] at hu
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hu.1, fun z hz ↦ ?_, Sym2.mem_mk_left v u⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hv
    · exact hu.2
  · intro _ _ _ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    rw [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp he.2.2 with rfl | rfl
    · exact ⟨y, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G v y).mpr he.1, he.2.1 y (Sym2.mem_mk_right _ _)⟩, rfl⟩
    · exact ⟨x, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G v x).mpr he.1.symm, he.2.1 x (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩

/-- Removing a vertex `v` from `G` reduces its edge count by `G.degree v`. -/
theorem card_edgeFinset_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card = (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v := by
  classical
  have h1 := card_edgeFinset_induce_erase G (Finset.mem_univ v)
  have h2 : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
    rw [card_edgeFinset_induce_eq_card_filter]; simp
  have h3 : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
      (G.induce (Finset.univ.erase v : Set V)).edgeFinset.card := by
    rw [card_edgeFinset_induce_eq_card_filter, card_edgeFinset_induce_eq_card_filter]
    congr 1; ext e; simp [Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [h2, ← h3, Finset.inter_univ, card_neighborFinset_eq_degree] at h1
  exact h1

/-- The complement `{v}ᶜ` of a singleton has cardinality `Fintype.card V - 1`. -/
theorem card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  have e : ({v}ᶜ : Set V) ≃ (Finset.univ.erase v : Finset V) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- If `A₁ ∪ A₂ = univ`, `A₁ ∩ A₂ = {c}`, and no edge joins `A₁ \ {c}` to `A₂ \ {c}`, then
the edge count of `G` splits as the sum of the edge counts of `G.induce A₁` and
`G.induce A₂`. -/
theorem card_edgeFinset_union_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A₁ A₂ : Finset V} {c : V}
    (huni : A₁ ∪ A₂ = Finset.univ) (hint : A₁ ∩ A₂ = {c})
    (hno : ∀ x ∈ A₁, ∀ y ∈ A₂, x ≠ c → y ≠ c → ¬ G.Adj x y) :
    G.edgeFinset.card =
      (G.induce (A₁ : Set V)).edgeFinset.card + (G.induce (A₂ : Set V)).edgeFinset.card := by
  classical
  have hsplit : G.edgeFinset =
      G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (A₁ : Set V)) ∪
      G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (A₂ : Set V)) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_coe]
    refine ⟨fun he ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he
    have hc1 : c ∈ A₁ := (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self c)).1
    have hc2 : c ∈ A₂ := (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self c)).2
    have hm : ∀ z, z ∈ A₁ ∨ z ∈ A₂ := fun z ↦ Finset.mem_union.mp (huni ▸ Finset.mem_univ z)
    by_cases h1 : x ∈ A₁ ∧ y ∈ A₁
    · exact Or.inl ⟨mem_edgeFinset.mpr he,
      fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ h1.1) (· ▸ h1.2)⟩
    · have hx2 : x ∈ A₂ := by
        rcases hm x with hx1 | hx2
        · have hy2 : y ∈ A₂ := (hm y).resolve_left fun hy1 ↦ h1 ⟨hx1, hy1⟩
          by_cases hxc : x = c
          · exact hxc ▸ hc2
          · by_cases hyc : y = c
            · exact absurd ⟨hx1, hyc ▸ hc1⟩ h1
            · exact absurd he (hno x hx1 y hy2 hxc hyc)
        · exact hx2
      have hy2 : y ∈ A₂ := by
        rcases hm y with hy1 | hy2
        · have hx2' : x ∈ A₂ := (hm x).resolve_left fun hx1 ↦ h1 ⟨hx1, hy1⟩
          by_cases hyc : y = c
          · exact hyc ▸ hc2
          · by_cases hxc : x = c
            · exact absurd ⟨hxc ▸ hc1, hy1⟩ h1
            · exact absurd he.symm (hno y hy1 x hx2' hyc hxc)
        · exact hy2
      exact Or.inr ⟨mem_edgeFinset.mpr he, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hx2) (· ▸ hy2)⟩
  have hdisj : Disjoint
      (G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (A₁ : Set V)))
      (G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (A₂ : Set V))) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at h1
    have hc_eq : ∀ z ∈ s(x, y), z = c := fun z hz ↦ Finset.mem_singleton.mp
      (hint ▸ Finset.mem_inter.mpr ⟨h1.2 z hz, h2.2 z hz⟩)
    exact h1.1.ne ((hc_eq x (Sym2.mem_mk_left _ _)).trans (hc_eq y (Sym2.mem_mk_right _ _)).symm)
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    ← card_edgeFinset_induce_eq_card_filter, ← card_edgeFinset_induce_eq_card_filter]

/-- For `G ≤ H` and `S : Finset V`, the number of edges outside `S` is monotone from `G` to
`H`. -/
theorem card_edgeFinset_induce_diff_le {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (S : Finset V) :
    G.edgeFinset.card + (H.induce (S : Set V)).edgeFinset.card ≤
      (G.induce (S : Set V)).edgeFinset.card + H.edgeFinset.card := by
  classical
  have hsplit : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = (K.induce (S : Set V)).edgeFinset.card +
        (K.edgeFinset.filter fun e ↦ ¬ ∀ z ∈ e, z ∈ (S : Set V)).card := fun K _ ↦ by
    have hu : K.edgeFinset =
        K.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (S : Set V)) ∪
        K.edgeFinset.filter (fun e ↦ ¬ ∀ z ∈ e, z ∈ (S : Set V)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint
        (K.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ (S : Set V)))
        (K.edgeFinset.filter (fun e ↦ ¬ ∀ z ∈ e, z ∈ (S : Set V))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint hd, ← card_edgeFinset_induce_eq_card_filter]
  have hsub : G.edgeFinset.filter (fun e ↦ ¬ ∀ z ∈ e, z ∈ (S : Set V)) ⊆
      H.edgeFinset.filter (fun e ↦ ¬ ∀ z ∈ e, z ∈ (S : Set V)) := fun e he ↦ by
    rw [Finset.mem_filter] at he ⊢
    refine ⟨?_, he.2⟩
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he ⊢; exact hGH he.1
  have hle := Finset.card_le_card hsub
  rw [hsplit G, hsplit H]; omega

/-- Every vertex in `(G.induce S).alphaCore α` belongs to `G.alphaCore α`. -/
theorem alphaCore_induce_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableEq S] (α : ℕ) :
    ∀ x ∈ (G.induce S).alphaCore α, (x : V) ∈ G.alphaCore α := by
  intro x hx
  let T : Finset V := ((G.induce S).alphaCore α).image Subtype.val
  refine subset_alphaCore_of_forall_lt (G := G) (α := α) (S := T) (fun u hu ↦ ?_)
    (Finset.mem_image_of_mem _ hx)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
  refine (forall_lt_degree_alphaCore (G.induce S) α y hy).trans_le
    (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
  intro z hz
  rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz ⊢
  exact ⟨hz.1, Finset.mem_image_of_mem _ hz.2⟩

/-- When `G.alphaCore α ⊆ S`, the image of `(G.induce S).alphaCore α` under `Subtype.val` equals
`G.alphaCore α`. -/
theorem alphaCore_induce_eq_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℕ} (S : Set V) [Fintype S] [DecidableEq S]
    (hsub : ∀ x ∈ G.alphaCore α, x ∈ S) :
    ((G.induce S).alphaCore α).image Subtype.val = G.alphaCore α := by
  classical
  refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact alphaCore_induce_subset G S α y hy
  · let Gs := G.induce S
    let H' : Finset S := Finset.univ.filter fun y ↦ y.1 ∈ G.alphaCore α
    have hH' : H' ⊆ Gs.alphaCore α := subset_alphaCore_of_forall_lt fun y hy ↦ by
      refine (forall_lt_degree_alphaCore G α y.1 (Finset.mem_filter.mp hy).2).trans_le ?_
      refine (Finset.card_le_card (t := (Gs.neighborFinset y ∩ H').image Subtype.val)
        fun u hu ↦ ?_).trans Finset.card_image_le
      rw [Finset.mem_inter, mem_neighborFinset] at hu
      refine Finset.mem_image.mpr ⟨⟨u, hsub u hu.2⟩, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset Gs y _).mpr hu.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩⟩,
        rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨x, hsub x hx⟩, hH' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩

/-- If `G.alphaCore α ⊆ S`, the edge count of `G.induce S` is bounded by
`(G.alphaCore α).card.choose 2 + (Fintype.card S - (G.alphaCore α).card) * α`. -/
theorem card_edgeFinset_induce_le_of_alphaCore_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℕ} (S : Set V) [Fintype S]
    (hsub : ∀ x ∈ G.alphaCore α, x ∈ S) :
    (G.induce S).edgeFinset.card ≤
      (G.alphaCore α).card.choose 2 + (Fintype.card S - (G.alphaCore α).card) * α := by
  set Gs := G.induce S
  have hcard_eq : (Gs.alphaCore α).card = (G.alphaCore α).card := by
    rw [← alphaCore_induce_eq_of_subset G S hsub,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hpeel := card_cliqueFinset_le_of_alphaCore Gs (α := α) (r := 2) (by omega)
  have hcl : (Gs.cliqueFinsetOn (Gs.alphaCore α) 2).card ≤ (G.alphaCore α).card.choose 2 := by
    simpa [hcard_eq] using card_cliqueFinsetOn_le Gs (Gs.alphaCore α) 2
  rw [card_edgeFinset_eq_card_cliqueFinset_two]
  have hs : (2 - 1 : ℕ) = 1 := rfl
  simp only [hs, Nat.choose_one_right, hcard_eq] at hpeel
  dsimp only [Gs] at hpeel hcl ⊢
  omega

/-- If `H` is a clique in `G`, then `G.induce H` has `H.card.choose 2` edges. -/
theorem card_edgeFinset_induce_of_isClique {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} (hcl : G.IsClique (H : Set V)) :
    (G.induce (H : Set V)).edgeFinset.card = H.card.choose 2 := by
  classical
  rw [card_edgeFinset_eq_card_cliqueFinset_two, card_cliqueFinset_induce_eq_card_cliqueFinsetOn]
  have h : G.cliqueFinsetOn H 2 = H.powersetCard 2 := by
    ext T; simp only [mem_cliqueFinsetOn_iff, isNClique_iff, Finset.mem_powersetCard]
    exact ⟨fun ⟨hT, _, hc⟩ ↦ ⟨hT, hc⟩, fun ⟨hT, hc⟩ ↦ ⟨hT, hcl.subset hT, hc⟩⟩
  rw [h, Finset.card_powersetCard]

/-- If `G.alphaCore α` is strictly contained in `S`, some vertex in `S \ G.alphaCore α` has at
most `α` neighbors in `S`. -/
theorem exists_peel_of_alphaCore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℕ} {S : Finset V}
    (hsub : G.alphaCore α ⊆ S) (hne : S ≠ G.alphaCore α) :
    ∃ v ∈ S, v ∉ G.alphaCore α ∧ (G.neighborFinset v ∩ S).card ≤ α := by
  by_contra hall; push Not at hall
  have hdeg : ∀ v ∈ S, α < (G.neighborFinset v ∩ S).card := fun v hv ↦ by
    by_cases hvC : v ∈ G.alphaCore α
    · exact (forall_lt_degree_alphaCore G α v hvC).trans_le
        (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
    · exact hall v hv hvC
  exact hne (Finset.Subset.antisymm (subset_alphaCore_of_forall_lt hdeg) hsub)

/-- If `(G.induce S).alphaCore t = ∅` with `2 ≤ t` and `2 ≤ S.card`, then
`(G.induce S).edgeFinset.card + (if 3 ≤ t then 2 else 1) ≤ (S.card - 1) * t`. -/
theorem empty_core_edge_bound_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (S : Finset V) (hS2 : 2 ≤ S.card) (hempty : (G.induce (S : Set V)).alphaCore t = ∅) :
    (G.induce (S : Set V)).edgeFinset.card + (if 3 ≤ t then 2 else 1) ≤ (S.card - 1) * t := by
  set Gs := G.induce (S : Set V)
  have hcS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [card_edgeFinset_eq_card_cliqueFinset_two]
  by_cases hSt : S.card ≤ t
  · have hle : (Gs.cliqueFinset 2).card ≤ S.card.choose 2 := by
      have h1 := card_cliqueFinsetOn_le Gs Finset.univ 2
      rw [card_cliqueFinsetOn_univ, Finset.card_univ, hcS] at h1; exact h1
    dsimp only [Gs] at hle
    have h2c := two_mul_choose_two S.card
    split_ifs with ht3
    · by_cases hS2' : S.card = 2
      · rw [hS2'] at hle ⊢; have hc : (2 : ℕ).choose 2 = 1 := rfl; omega
      · have hS3 : 3 ≤ S.card := by omega
        have hmul1 : S.card * (S.card - 1) ≤ t * (S.card - 1) := Nat.mul_le_mul_right _ hSt
        have hc2 : 2 ≤ S.card.choose 2 := by
          have : 3 * 2 ≤ S.card * (S.card - 1) := Nat.mul_le_mul hS3 (by omega)
          omega
        have hcomm : t * (S.card - 1) = (S.card - 1) * t := Nat.mul_comm _ _
        omega
    · have ht2 : t = 2 := by omega
      have hS2' : S.card = 2 := by omega
      rw [hS2'] at hle; rw [hS2', ht2]; have hc : (2 : ℕ).choose 2 = 1 := rfl; omega
  · have hle := card_cliqueFinset_le_of_alphaCore_eq_empty Gs (α := t) (r := 2) (by omega) hempty
      (by rw [hcS]; omega)
    have hs : (2 - 1 : ℕ) = 1 := rfl
    rw [hcS, hs, Nat.choose_one_right] at hle
    dsimp only [Gs] at hle
    have h2c := two_mul_choose_two t
    have hmul : t * (t - 1) + (S.card - t) * t = (S.card - 1) * t := by
      have h1 : t * (t - 1) = (t - 1) * t := Nat.mul_comm _ _
      rw [h1, ← Nat.add_mul, show t - 1 + (S.card - t) = S.card - 1 by omega]
    split_ifs with ht3
    · have hc2 : 2 ≤ t.choose 2 := by
        have : 3 * 2 ≤ t * (t - 1) := Nat.mul_le_mul ht3 (by omega); omega
      omega
    · have hc1 : 1 ≤ t.choose 2 := by
        have : 2 * 1 ≤ t * (t - 1) := Nat.mul_le_mul ht (by omega); omega
      omega

/-- A cut vertex `c` partitions the vertex set into `A₁` and `A₂` meeting only at `c`, with
`|A₁|, |A₂| ≥ 2`, no cross edges, and additive induced edge counts. -/
theorem exists_cut_partition_of_isCutVertex {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {c : W} (hc : G.IsCutVertex c) :
    ∃ A₁ A₂ : Finset W, A₁ ∪ A₂ = Finset.univ ∧ A₁ ∩ A₂ = {c} ∧
      2 ≤ A₁.card ∧ 2 ≤ A₂.card ∧
      G.edgeFinset.card =
        (G.induce (A₁ : Set W)).edgeFinset.card + (G.induce (A₂ : Set W)).edgeFinset.card ∧
      (∀ x ∈ A₁, ∀ y ∈ A₂, x ≠ c → y ≠ c → ¬ G.Adj x y) := by
  classical
  obtain ⟨u, w, huc, hwc, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hc
  let Gc := G.induce ({c}ᶜ : Set W)
  let C₁ : Finset W := Finset.univ.filter fun x ↦ ∃ hx : x ≠ c, Gc.Reachable ⟨u, huc⟩ ⟨x, hx⟩
  let A₁ : Finset W := insert c C₁
  let A₂ : Finset W := insert c (Finset.univ \ A₁)
  have huni : A₁ ∪ A₂ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and, A₂]; tauto
  have hint : A₁ ∩ A₂ = {c} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_singleton, true_and, A₁, A₂]; tauto
  have huC1 : u ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc, Reachable.refl _⟩
  have hwC1 : w ∉ C₁ := fun hw ↦ by
    obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨p⟩ := hr
    have hmem : c ∈ (p.map (Embedding.induce ({c}ᶜ : Set W)).toHom).support := hall _
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, _, hzc⟩ := hmem; exact z.2 (Set.mem_singleton_iff.mpr hzc)
  have hA1 : 2 ≤ A₁.card := Finset.one_lt_card.mpr
    ⟨c, Finset.mem_insert_self c C₁, u, Finset.mem_insert_of_mem huC1, huc.symm⟩
  have hwA2 : w ∈ Finset.univ \ A₁ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, by simp [A₁, hwc, hwC1]⟩
  have hA2 : 2 ≤ A₂.card := Finset.one_lt_card.mpr
    ⟨c, Finset.mem_insert_self c _, w, Finset.mem_insert_of_mem hwA2, hwc.symm⟩
  have hno : ∀ x ∈ A₁, ∀ y ∈ A₂, x ≠ c → y ≠ c → ¬ G.Adj x y := fun x hx y hy hxc hyc hxy ↦ by
    obtain ⟨hx', hr⟩ := (Finset.mem_filter.mp ((Finset.mem_insert.mp hx).resolve_left hxc)).2
    have hyC1 : y ∈ C₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hyc, hr.trans (Adj.reachable (show Gc.Adj ⟨x, hx'⟩ ⟨y, hyc⟩ from hxy))⟩
    exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hy).resolve_left hyc)).2
      (Finset.mem_insert_of_mem hyC1)
  exact ⟨A₁, A₂, huni, hint, hA1, hA2, card_edgeFinset_union_of_cut huni hint hno, hno⟩

/-- If `G.alphaCore t = H ⊊ univ` and `G` attains equality in the `t`-peeling edge bound, some
vertex outside `H` has exactly `t` neighbors in `H`. -/
theorem exists_peel_neighbor_eq_alphaCore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {H : Finset V}
    (hcore : G.alphaCore t = H)
    (hne : (Finset.univ \ H).Nonempty)
    (heq : G.edgeFinset.card = H.card.choose 2 + (Fintype.card V - H.card) * t) :
    ∃ v ∈ Finset.univ \ H, (G.neighborFinset v ∩ H).card = t := by
  have hstep : ∀ m : ℕ, 1 ≤ m → ∀ S : Finset V, H ⊆ S → S.card - H.card = m →
      (G.induce (S : Set V)).edgeFinset.card = H.card.choose 2 + m * t →
      ∃ v ∈ S \ H, (G.neighborFinset v ∩ H).card = t := by
    intro m; induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ S hHS hm hS
      have hneS : S ≠ G.alphaCore t := fun hEq ↦ by
        rw [hcore] at hEq; rw [hEq, Nat.sub_self] at hm; omega
      obtain ⟨v, hvS, hvH, hdeg⟩ := exists_peel_of_alphaCore (hcore ▸ hHS) hneS
      rw [hcore] at hvH
      have her := card_edgeFinset_induce_erase G hvS
      have hHS' : H ⊆ S.erase v := fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hvH (h ▸ hx), hHS hx⟩
      have hm' : (S.erase v).card - H.card = m := by
        rw [Finset.card_erase_of_mem hvS]
        have : H.card < S.card := by
          by_contra hle
          exact hvH ((Finset.eq_of_subset_of_card_le hHS (Nat.le_of_not_lt hle)) ▸ hvS)
        omega
      have hle' := card_edgeFinset_induce_le_of_alphaCore_subset G (S := (S.erase v : Set V))
        (fun x hx ↦ hHS' (hcore ▸ hx))
      have hcEr : Fintype.card ((S.erase v : Finset V) : Set V) = (S.erase v).card :=
        Fintype.card_coe _
      rw [hcore, hcEr, hm'] at hle'
      have hmt : (m + 1) * t = m * t + t := Nat.succ_mul m t
      rw [hmt] at hS
      have hdeg_eq : (G.neighborFinset v ∩ S).card = t := by omega
      have hS'_eq : (G.induce (S.erase v : Set V)).edgeFinset.card = H.card.choose 2 + m * t := by
        omega
      rcases eq_or_ne m 0 with rfl | hmpos
      · have hS'H : S.erase v = H := Finset.Subset.antisymm
          (Finset.eq_of_subset_of_card_le hHS' (by omega)).symm.subset hHS'
        refine ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hvH⟩, ?_⟩
        have hinter : G.neighborFinset v ∩ S = G.neighborFinset v ∩ H := by
          ext x; simp only [Finset.mem_inter, mem_neighborFinset]
          exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨hx, hS'H ▸ Finset.mem_erase.mpr
            ⟨fun h ↦ G.loopless.irrefl v (h ▸ hx), hxS⟩⟩, fun ⟨hx, hxH⟩ ↦ ⟨hx, hHS hxH⟩⟩
        rw [hinter] at hdeg_eq; exact hdeg_eq
      · obtain ⟨w, hw, hwt⟩ := ih (by omega) (S.erase v) hHS' hm' hS'_eq
        exact ⟨w, Finset.mem_sdiff.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩, hwt⟩
  have h1 : 1 ≤ Fintype.card V - H.card := by
    obtain ⟨w, hw⟩ := hne
    have : H.card < (Finset.univ : Finset V).card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨w, Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩)
    rw [Finset.card_univ] at this; omega
  have he_univ : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
      H.card.choose 2 + (Fintype.card V - H.card) * t := by
    classical
    rw [card_edgeFinset_induce_eq_card_filter]; simpa using heq
  exact hstep (Fintype.card V - H.card) h1 Finset.univ (Finset.subset_univ _)
    (by rw [Finset.card_univ]) he_univ

/-- Pulling back a graph isomorphism `G.induce {v}ᶜ ≃g extremalSplitGraph n' k' t` yields a
three-part decomposition `A ∪ C ∪ B = univ.erase v` with the extremal split-graph adjacency
structure on `{v}ᶜ`. -/
theorem pullback_extremalSplitGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {k' t : ℕ}
    (hk' : 2 * t ≤ k') (hn' : k' - t ≤ Fintype.card ({v}ᶜ : Set V))
    (e' : G.induce ({v}ᶜ : Set V) ≃g extremalSplitGraph (Fintype.card ({v}ᶜ : Set V)) k' t) :
    ∃ A C B : Finset V,
      A.card = t ∧ C.card = k' - 2 * t ∧ B.card = Fintype.card ({v}ᶜ : Set V) - (k' - t) ∧
      Disjoint A C ∧ Disjoint A (C ∪ B) ∧ Disjoint C B ∧
      v ∉ A ∧ v ∉ C ∧ v ∉ B ∧
      G.IsClique ((A ∪ C) : Set V) ∧
      (∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u) ∧
      (∀ x y, x ≠ v → y ≠ v → G.Adj x y → x ∈ A ∨ y ∈ A ∨ (x ∈ C ∧ y ∈ C)) ∧
      A ∪ C ∪ B = Finset.univ.erase v := by
  set n' := Fintype.card ({v}ᶜ : Set V)
  let φ : Fin n' → V := fun i ↦ (e'.symm i).1
  have hφ : Function.Injective φ := Subtype.val_injective.comp e'.symm.injective
  let A := (extremalSplitGraphPartA n' t).image φ
  let C := (extremalSplitGraphPartC n' k' t).image φ
  let B := (extremalSplitGraphPartB n' k' t).image φ
  have hdisj_img : ∀ {S₁ S₂ : Finset (Fin n')}, Disjoint S₁ S₂ →
      Disjoint (S₁.image φ) (S₂.image φ) := fun h ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
    exact Finset.disjoint_left.mp h ((hφ hij).symm ▸ hi) hj
  have hAC_disj := hdisj_img (disjoint_extremalSplitGraphPartA_partC n' k' t)
  have hCB_disj := hdisj_img (disjoint_extremalSplitGraphPartC_partB n' k' t)
  have hAB_disj := hdisj_img (disjoint_extremalSplitGraphPartA_partB hk')
  have hφ_ne : ∀ S : Finset (Fin n'), v ∉ S.image φ := fun S hmem ↦ by
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.mp hmem; exact (e'.symm i).2 (Set.mem_singleton_iff.mpr hi)
  have hadj_of : ∀ i j, (extremalSplitGraph n' k' t).Adj i j → G.Adj (φ i) (φ j) := fun i j hij ↦
    (e'.symm.map_rel_iff).mpr hij
  refine ⟨A, C, B, ?_, ?_, ?_, hAC_disj, Finset.disjoint_union_right.mpr ⟨hAC_disj, hAB_disj⟩,
    hCB_disj, hφ_ne _, hφ_ne _, hφ_ne _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ, card_extremalSplitGraphPartA (by omega)]
  · rw [Finset.card_image_of_injective _ hφ, card_extremalSplitGraphPartC hn']
  · rw [Finset.card_image_of_injective _ hφ, card_extremalSplitGraphPartB]
  · intro x hx y hy hxy; rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe] at hx hy
    have get_idx : ∀ z, z ∈ A ∨ z ∈ C →
        ∃ i ∈ extremalSplitGraphPartA n' t ∪ extremalSplitGraphPartC n' k' t, φ i = z := by
      rintro z (hzA | hzC)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzA; exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzC; exact ⟨i, Finset.mem_union_right _ hi, rfl⟩
    obtain ⟨i, hi, rfl⟩ := get_idx x hx; obtain ⟨j, hj, rfl⟩ := get_idx y hy
    exact hadj_of i j
      (isClique_extremalSplitGraph_partA_union_partC hk' hi hj fun h ↦ hxy (h ▸ rfl))
  · intro a ha u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have huCB : ∃ j ∈ extremalSplitGraphPartC n' k' t ∪ extremalSplitGraphPartB n' k' t, φ j =
      u := by
      rcases Finset.mem_union.mp hu with huC | huB
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huC; exact ⟨j, Finset.mem_union_left _ hj, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huB; exact ⟨j, Finset.mem_union_right _ hj, rfl⟩
    obtain ⟨j, hj, rfl⟩ := huCB; rw [mem_extremalSplitGraphPartA] at hi
    have hj_ge : t ≤ j.1 :=
      (Finset.mem_union.mp hj).elim (fun h ↦ (mem_extremalSplitGraphPartC.mp h).1)
      (fun h ↦ le_trans (by omega) (mem_extremalSplitGraphPartB.mp h))
    exact hadj_of i j ((extremalSplitGraph_adj).mpr ⟨fun h ↦ by omega, Or.inl hi⟩)
  · intro x y hxv hyv hxy
    have hadj' : (extremalSplitGraph n' k' t).Adj (e' ⟨x, hxv⟩) (e' ⟨y, hyv⟩) :=
      (e'.map_rel_iff).mpr hxy
    rw [extremalSplitGraph_adj] at hadj'
    have hmem_A : ∀ z (hz : z ≠ v), (e' ⟨z, hz⟩).1 < t → z ∈ A := fun z hz hlt ↦
      Finset.mem_image.mpr ⟨e' ⟨z, hz⟩, mem_extremalSplitGraphPartA.mpr hlt,
        by simp only [φ, e'.symm_apply_apply]⟩
    have hmem_C : ∀ z (hz : z ≠ v), t ≤ (e' ⟨z, hz⟩).1 → (e' ⟨z, hz⟩).1 < k' - t → z ∈ C :=
      fun z hz hge hlt ↦ Finset.mem_image.mpr ⟨e' ⟨z, hz⟩,
        mem_extremalSplitGraphPartC.mpr ⟨hge, hlt⟩, by simp only [φ, e'.symm_apply_apply]⟩
    rcases hadj'.2 with hxlt | hylt | ⟨hxlt, hylt⟩
    · exact Or.inl (hmem_A x hxv hxlt)
    · exact Or.inr (Or.inl (hmem_A y hyv hylt))
    · by_cases hx1 : (e' ⟨x, hxv⟩).1 < t
      · exact Or.inl (hmem_A x hxv hx1)
      · by_cases hy1 : (e' ⟨y, hyv⟩).1 < t
        · exact Or.inr (Or.inl (hmem_A y hyv hy1))
        · exact Or.inr (Or.inr ⟨hmem_C x hxv (by omega) hxlt, hmem_C y hyv (by omega) hylt⟩)
  · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true, A, C, B]
    refine ⟨?_, fun hxv ↦ ?_⟩
    · rintro ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) <;>
        exact fun h ↦ (e'.symm i).2 (Set.mem_singleton_iff.mpr h)
    · have hi : e' ⟨x, hxv⟩ ∈ extremalSplitGraphPartA n' t ∪ extremalSplitGraphPartC n' k' t ∪
          extremalSplitGraphPartB n' k' t := by
        rw [extremalSplitGraphPartA_union_partC_union_partB]; exact Finset.mem_univ _
      have hφx : φ (e' ⟨x, hxv⟩) = x := congrArg Subtype.val (e'.symm_apply_apply ⟨x, hxv⟩)
      rcases Finset.mem_union.mp hi with hAC | hB
      · rcases Finset.mem_union.mp hAC with hA | hC
        · exact Or.inl (Or.inl ⟨_, hA, hφx⟩)
        · exact Or.inl (Or.inr ⟨_, hC, hφx⟩)
      · exact Or.inr ⟨_, hB, hφx⟩

end StructuralLemmas

section CaseTAndEmpty

/-- Handshaking lemma: twice the number of edges equals the sum of all vertex degrees. -/
theorem two_mul_card_edgeFinset_eq_sum_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ v : V, G.degree v := by
  classical
  have h1 : ∑ e ∈ G.edgeFinset, (Finset.univ.filter fun v : V ↦ v ∈ e).card =
      2 * G.edgeFinset.card := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he
    have hs : Finset.univ.filter (fun v : V ↦ v ∈ s(x, y)) = {x, y} := by
      ext v; simp [Sym2.mem_iff]
    rw [hs, Finset.card_pair he.ne]
  have h2 : ∑ v : V, (G.edgeFinset.filter fun e ↦ v ∈ e).card = ∑ v : V, G.degree v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_).symm
    · intro u hu; rw [mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hu, Sym2.mem_mk_left v u⟩
    · intro u₁ _ u₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he; rw [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨y, (mem_neighborFinset G v y).mpr he.1, rfl⟩
      · exact ⟨x, (mem_neighborFinset G v x).mpr he.1.symm, Sym2.eq_swap⟩
  have h1' : (∑ e ∈ G.edgeFinset, (Finset.univ.filter fun v : V ↦ v ∈ e).card) =
      ∑ e ∈ G.edgeFinset, ∑ v : V, if v ∈ e then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
  have h2' : (∑ v : V, (G.edgeFinset.filter fun e ↦ v ∈ e).card) =
      ∑ v : V, ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
  have hcomm : (∑ e ∈ G.edgeFinset, ∑ v : V, if v ∈ e then 1 else 0) =
      ∑ v : V, ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := Finset.sum_comm
  exact h1.symm.trans (h1'.trans (hcomm.trans (h2'.symm.trans h2)))

/-- In a `C_{≥ k}`-free graph (`3 ≤ k`), an alternating path `P` supported on `SA ∪ SB` and an
internally disjoint path `Q` between the same endpoints with `P.length + Q.length ≥ k` yield a
contradiction. -/
theorem isLongCycle_of_alt_path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hcyc : G.IsLongCycleFree k) {SA SB : Finset V} {x y : V}
    (hxy : x ≠ y) {P Q : G.Walk x y} (hP : P.IsPath) (hQ : Q.IsPath)
    (hPsupp : ∀ z, z ∈ P.support ↔ z ∈ SA ∨ z ∈ SB)
    (hdisj : ∀ z, z ∈ Q.support → z ∈ SA ∨ z ∈ SB → z = x ∨ z = y)
    (hlen : k ≤ P.length + Q.length) (hk3 : 3 ≤ k) : False := by
  have hc := isCycle_append_reverse_of_disjoint hP hQ hxy
    (fun z hzP hzQ ↦ hdisj z hzQ ((hPsupp z).mp hzP)) (by omega)
  have hlen' : k ≤ (P.append Q.reverse).length := by
    rw [Walk.length_append, Walk.length_reverse]; exact hlen
  exact not_lt_of_ge hlen' (hcyc _ hc)

end CaseTAndEmpty

end Papers.arxiv_2412_18853
