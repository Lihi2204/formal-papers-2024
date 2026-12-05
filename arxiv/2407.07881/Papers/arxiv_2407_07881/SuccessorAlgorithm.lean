module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   deletion order and Coxeter groups", arXiv:2407.07881, https://arxiv.org/abs/2407.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.041. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07881.CoxeterNormalForm
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Successor Algorithm and Prim Minimum Spanning Tree

Formalization of Section 5 ("Successor Algorithm") of Nicolaides and Rowley,
*The deletion order and Coxeter groups* (`arXiv:2407.07881`).

## Main declarations

* `Papers.arxiv_2407_07881.coxeterCayleyGraph`,
  `Papers.arxiv_2407_07881.cayleyEdgeCost`:
  the right-multiplication Cayley graph `Cay(W, S)` and canonical generator-index edge weights.
* `Papers.arxiv_2407_07881.algoStep`, `Papers.arxiv_2407_07881.algoState`,
  `Papers.arxiv_2407_07881.algoLabel`, `Papers.arxiv_2407_07881.algoSpanningTree`,
  `Papers.arxiv_2407_07881.algoLabelEquiv`:
  Algorithm 5.1 (`Algorithm min min`), its vertex bijection `W ≃ {1, ..., |W|}`, and its output
  spanning tree.
* `Papers.arxiv_2407_07881.isSpanningTree_algoSpanningTree`,
  `Papers.arxiv_2407_07881.algoSpanningTree_mst`:
  Prim minimum-spanning-tree optimality of `algoSpanningTree`.
* `Papers.arxiv_2407_07881.algoLabel_eq_rank`,
  `Papers.arxiv_2407_07881.algoLabel_lt_iff_coxDeletionLT`:
  `Theorem 5.3` and `Corollary 5.4` identifying `algoLabel` with the `<_Δ^W`-rank.
* `Papers.arxiv_2407_07881.example_algoLabel_sym3`,
  `Papers.arxiv_2407_07881.example_algoLabel_sym4`:
  explicit verification of Tables 2 and 3 and the spanning trees for `Sym 3` and `Sym 4`.
-/

public section

namespace Papers.arxiv_2407_07881

open CoxeterSystem

/-! ### The Cayley graph `Cay(W, S)` and canonical edge weights -/

section CayleyGraph

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The right-multiplication Cayley graph `Cay(W, S)` (`main.tex:496`). -/
def coxeterCayleyGraph : SimpleGraph W :=
  SimpleGraph.mulCayley (Set.range cs.simple)

theorem coxeterCayleyGraph_def :
    coxeterCayleyGraph cs = SimpleGraph.mulCayley (Set.range cs.simple) := by
  rw [coxeterCayleyGraph]

@[simp]
theorem coxeterCayleyGraph_adj_iff (u v : W) :
    (coxeterCayleyGraph cs).Adj u v ↔ ∃ i : B, v = u * cs.simple i := by
  rw [coxeterCayleyGraph_def, SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨_, g, ⟨i, rfl⟩, rfl | rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨i, by rw [cs.simple_mul_simple_cancel_right]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨?_, cs.simple i, ⟨i, rfl⟩, Or.inl rfl⟩
    intro heq
    have h1 : (1 : W) = cs.simple i := by simpa using congrArg (u⁻¹ * ·) heq
    exact cs.simple_ne_one i h1.symm

theorem coxeterCayleyGraph_adj_mul_simple (u : W) (i : B) :
    (coxeterCayleyGraph cs).Adj u (u * cs.simple i) :=
  (coxeterCayleyGraph_adj_iff cs u (u * cs.simple i)).mpr ⟨i, rfl⟩

theorem coxeterCayleyGraph_adj_existsUnique {u v : W}
    (h : (coxeterCayleyGraph cs).Adj u v) : ∃! i : B, v = u * cs.simple i := by
  obtain ⟨i, rfl⟩ := (coxeterCayleyGraph_adj_iff cs u v).mp h
  refine ⟨i, rfl, fun j hj ↦ (cs.simple_injective (mul_left_cancel hj)).symm⟩

/-- `Cay(W, S)` is connected because `S` generates `W`. -/
theorem coxeterCayleyGraph_connected : (coxeterCayleyGraph cs).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable (coxeterCayleyGraph cs)).2 ⟨1, ?_⟩
  intro w
  refine cs.simple_induction_right w (.refl 1) fun u i hu ↦ ?_
  exact hu.trans (coxeterCayleyGraph_adj_mul_simple cs u i).reachable

private lemma sym2_mul_simple_eq_imp_idx {u₁ u₂ : W} {i₁ i₂ : B}
    (h : s(u₁, u₁ * cs.simple i₁) = s(u₂, u₂ * cs.simple i₂)) : i₁ = i₂ := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact cs.simple_injective (mul_left_cancel h2)
  · have h3 : cs.simple i₂ * cs.simple i₁ = 1 := by
      simpa [mul_assoc] using congrArg (u₂⁻¹ * ·) h2
    have h4 : cs.simple i₁ = cs.simple i₂ := by
      simpa [cs.inv_simple] using eq_inv_of_mul_eq_one_right h3
    exact cs.simple_injective h4

/-- Canonical edge cost on `Cay(W, S)` (`main.tex:516`): assigns `1`-based rank of generator `i`
to edges `s(u, u * s_i)` and `0` to non-edges. -/
noncomputable def cayleyEdgeCost [Fintype B] [LinearOrder B] (e : Sym2 W) : ℤ :=
  @dite ℤ (∃ i : B, ∃ u : W, e = s(u, u * cs.simple i)) (Classical.propDecidable _)
    (fun h ↦ ((Finset.univ.filter (· < h.choose)).card : ℤ) + 1)
    (fun _ ↦ 0)

theorem cayleyEdgeCost_def [Fintype B] [LinearOrder B] (e : Sym2 W) :
    cayleyEdgeCost cs e =
      @dite ℤ (∃ i : B, ∃ u : W, e = s(u, u * cs.simple i)) (Classical.propDecidable _)
        (fun h ↦ ((Finset.univ.filter (· < h.choose)).card : ℤ) + 1)
        (fun _ ↦ 0) := by
  rw [cayleyEdgeCost]

@[simp]
theorem cayleyEdgeCost_mul_simple [Fintype B] [LinearOrder B] (u : W) (i : B) :
    cayleyEdgeCost cs s(u, u * cs.simple i) =
      ((Finset.univ.filter (· < i)).card : ℤ) + 1 := by
  rw [cayleyEdgeCost_def]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h.choose_spec
    rw [(sym2_mul_simple_eq_imp_idx cs hv).symm]
  · exact absurd ⟨i, u, rfl⟩ h

theorem cayleyEdgeCost_of_not_adj [Fintype B] [LinearOrder B] {u v : W}
    (h : ¬ (coxeterCayleyGraph cs).Adj u v) : cayleyEdgeCost cs s(u, v) = 0 := by
  have hno : ¬ ∃ i : B, ∃ w : W, s(u, v) = s(w, w * cs.simple i) := by
    rintro ⟨i, w, hw⟩
    apply h
    rw [← SimpleGraph.mem_edgeSet, show s(u, v) = s(w, w * cs.simple i) from hw,
      SimpleGraph.mem_edgeSet]
    exact coxeterCayleyGraph_adj_mul_simple cs w i
  rw [cayleyEdgeCost_def]
  split_ifs
  rfl

private lemma card_filter_lt_lt_iff {i₁ i₂ : B} [Fintype B] [LinearOrder B] :
    (Finset.univ.filter (· < i₁)).card < (Finset.univ.filter (· < i₂)).card ↔ i₁ < i₂ := by
  constructor
  · intro hcard
    by_contra hnot
    have hle : i₂ ≤ i₁ := not_lt.mp hnot
    have hsub : Finset.univ.filter (· < i₂) ⊆ Finset.univ.filter (· < i₁) := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
    exact (Finset.card_le_card hsub).not_gt hcard
  · intro hlt
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hmem ↦ ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hlt⟩
    · have hi := Finset.mem_filter.mp (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hlt⟩))
      exact (lt_irrefl i₁) hi.2

theorem cayleyEdgeCost_lt_iff [Fintype B] [LinearOrder B] {u₁ u₂ : W} {i₁ i₂ : B} :
    cayleyEdgeCost cs s(u₁, u₁ * cs.simple i₁) < cayleyEdgeCost cs s(u₂, u₂ * cs.simple i₂) ↔
      i₁ < i₂ := by
  rw [cayleyEdgeCost_mul_simple, cayleyEdgeCost_mul_simple, add_lt_add_iff_right, Int.ofNat_lt,
    card_filter_lt_lt_iff]

theorem cayleyEdgeCost_le_iff [Fintype B] [LinearOrder B] {u₁ u₂ : W} {i₁ i₂ : B} :
    cayleyEdgeCost cs s(u₁, u₁ * cs.simple i₁) ≤ cayleyEdgeCost cs s(u₂, u₂ * cs.simple i₂) ↔
      i₁ ≤ i₂ := by
  rw [← not_lt, ← not_lt, cayleyEdgeCost_lt_iff]

end CayleyGraph

/-! ### Algorithm 5.1 (`Algorithm min min`) and Prim MST optimality -/

section AlgorithmMinMin

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

omit [Fintype B] [LinearOrder B] in
private lemma exists_crossing_generator_of_ne_univ [Fintype W] {V : Finset W}
    (hV : V.Nonempty) (hV_ne : V ≠ Finset.univ) :
    ∃ i : B, ∃ w ∈ V, w * cs.simple i ∉ V := by
  obtain ⟨u, hu⟩ := hV
  have hv_ex : ∃ v : W, v ∉ V := by
    by_contra hnot
    push Not at hnot
    exact hV_ne (Finset.eq_univ_iff_forall.mpr hnot)
  obtain ⟨v, hv⟩ := hv_ex
  obtain ⟨p⟩ := coxeterCayleyGraph_connected cs u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (V : Set W) hu hv
  obtain ⟨i, hi⟩ := (coxeterCayleyGraph_adj_iff cs d.fst d.snd).mp d.adj
  exact ⟨i, d.fst, hd1, hi ▸ hd2⟩

/-- One greedy Prim step of Algorithm 5.1 (`Algorithm min min`, `main.tex:505-512`). -/
noncomputable def algoStep (state : Finset W × (W → ℕ) × Finset (Sym2 W)) :
    Finset W × (W → ℕ) × Finset (Sym2 W) :=
  let _ : DecidableEq W := Classical.decEq W
  let _ : DecidablePred fun i : B ↦ ∃ w ∈ state.1, w * cs.simple i ∉ state.1 :=
    Classical.decPred _
  let Y : Finset B := Finset.univ.filter fun i ↦ ∃ w ∈ state.1, w * cs.simple i ∉ state.1
  if hY : Y.Nonempty then
    let y : B := Y.min' hY
    let _ : DecidablePred fun w : W ↦ w * cs.simple y ∉ state.1 := Classical.decPred _
    let Xy : Finset W := state.1.filter fun w ↦ w * cs.simple y ∉ state.1
    have hXy : Xy.Nonempty := by
      obtain ⟨w, hw, hwn⟩ := (Finset.mem_filter.mp (Finset.min'_mem Y hY)).2
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwn⟩⟩
    let x : W := (Xy.exists_min_image state.2.1 hXy).choose
    let next : W := x * cs.simple y
    (insert next state.1, Function.update state.2.1 next (state.1.card + 1),
      insert s(x, next) state.2.2)
  else state

/-- Iterative state `(visited, label, tree)` after `t` iterations of Algorithm 5.1. -/
noncomputable def algoState : ℕ → Finset W × (W → ℕ) × Finset (Sym2 W)
  | 0 =>
    let _ : DecidableEq W := Classical.decEq W
    ({1}, Function.update (fun _ ↦ 0) 1 1, ∅)
  | t + 1 => algoStep cs (algoState t)

theorem algoState_zero :
    algoState cs 0 =
      (let _ : DecidableEq W := Classical.decEq W
      ({1}, Function.update (fun _ ↦ 0) 1 1, ∅)) := by
  rw [algoState]

theorem algoState_succ (t : ℕ) :
    algoState cs (t + 1) = algoStep cs (algoState cs t) := by
  rw [algoState]

/-- Output vertex labelling `L : W → ℕ` of Algorithm 5.1 (`main.tex:501`). -/
noncomputable def algoLabel [Fintype W] (w : W) : ℕ :=
  (algoState cs (Fintype.card W - 1)).2.1 w

/-- Output spanning tree `T'` of Algorithm 5.1 (`main.tex:501`). -/
noncomputable def algoSpanningTree [Fintype W] : Finset (Sym2 W) :=
  (algoState cs (Fintype.card W - 1)).2.2

theorem algoLabel_def [Fintype W] (w : W) :
    algoLabel cs w = (algoState cs (Fintype.card W - 1)).2.1 w := by
  rw [algoLabel]

theorem algoSpanningTree_def [Fintype W] :
    algoSpanningTree cs = (algoState cs (Fintype.card W - 1)).2.2 := by
  rw [algoSpanningTree]

private lemma algoStep_spec [Fintype W]
    {V : Finset W} {L : W → ℕ} {T : Finset (Sym2 W)}
    (hV : V.Nonempty) (hV_ne : V ≠ Finset.univ) :
    ∃ x ∈ V, ∃ y : B,
      x * cs.simple y ∉ V ∧
      (∀ x' ∈ V, ∀ y' : B, x' * cs.simple y' ∉ V → y ≤ y') ∧
      (∀ x' ∈ V, x' * cs.simple y ∉ V → L x ≤ L x') ∧
      (∀ (V' : Finset W) (L' : W → ℕ) (T' : Finset (Sym2 W)),
        algoStep cs (V, L, T) = (V', L', T') →
        (∀ w, w ∈ V' ↔ w = x * cs.simple y ∨ w ∈ V) ∧
        L' (x * cs.simple y) = V.card + 1 ∧
        (∀ w, w ≠ x * cs.simple y → L' w = L w) ∧
        (∀ e, e ∈ T' ↔ e = s(x, x * cs.simple y) ∨ e ∈ T)) := by
  let _ : DecidableEq W := Classical.decEq W
  let _ : DecidablePred fun i : B ↦ ∃ w ∈ V, w * cs.simple i ∉ V := Classical.decPred _
  let Y : Finset B := Finset.univ.filter fun i ↦ ∃ w ∈ V, w * cs.simple i ∉ V
  have hY : Y.Nonempty := by
    obtain ⟨i, w, hw, hwn⟩ := exists_crossing_generator_of_ne_univ cs hV hV_ne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hw, hwn⟩⟩
  let y : B := Y.min' hY
  let _ : DecidablePred fun w : W ↦ w * cs.simple y ∉ V := Classical.decPred _
  let Xy : Finset W := V.filter fun w ↦ w * cs.simple y ∉ V
  have hXy : Xy.Nonempty := by
    obtain ⟨w, hw, hwn⟩ := (Finset.mem_filter.mp (Finset.min'_mem Y hY)).2
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwn⟩⟩
  let x : W := (Xy.exists_min_image L hXy).choose
  have hx_spec := (Xy.exists_min_image L hXy).choose_spec
  refine ⟨x, (Finset.mem_filter.mp hx_spec.1).1, y, (Finset.mem_filter.mp hx_spec.1).2,
    fun x' hx' y' hxy' ↦ Finset.min'_le Y y'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y', x', hx', hxy'⟩),
    fun x' hx' hxy' ↦ hx_spec.2 x' (Finset.mem_filter.mpr ⟨hx', hxy'⟩),
    fun V' L' T' hstep ↦ ?_⟩
  have hstep' :
      (insert (x * cs.simple y) V,
        Function.update L (x * cs.simple y) (V.card + 1),
        insert s(x, x * cs.simple y) T) = (V', L', T') := by
    rw [← hstep, algoStep, dite_eq_left hY]
  obtain ⟨rfl, h2⟩ := Prod.mk.inj hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨fun w ↦ Finset.mem_insert, Function.update_self _ _ _,
    fun w hw ↦ Function.update_of_ne hw _ _, fun e ↦ Finset.mem_insert⟩

omit [Group W] in
private lemma reachable_of_mem_edges_subset {V : Finset W} {T : Finset (Sym2 W)}
    (hT : ∀ ⦃a b : W⦄, s(a, b) ∈ T → a ∈ V ∧ b ∈ V) {u v : W}
    (huv : (SimpleGraph.fromEdgeSet (T : Set (Sym2 W))).Reachable u v) (hu : u ∈ V) : v ∈ V := by
  obtain ⟨p⟩ := huv
  revert hu
  induction p with
  | nil => exact id
  | @cons a b c hadj _ ih =>
    intro ha
    have hab : s(a, b) ∈ T := by
      rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_fromEdgeSet] at hadj
      exact hadj.1
    exact ih (hT hab).2

private lemma algoState_invariant [Fintype W] :
    ∀ t : ℕ, t < Fintype.card W →
      let st := algoState cs t
      1 ∈ st.1 ∧
      st.1.card = t + 1 ∧
      st.2.1 1 = 1 ∧
      (∀ w ∈ st.1, 1 ≤ st.2.1 w ∧ st.2.1 w ≤ t + 1) ∧
      Set.InjOn st.2.1 st.1 ∧
      (st.2.2 : Set (Sym2 W)) ⊆ (coxeterCayleyGraph cs).edgeSet ∧
      (∀ ⦃a b : W⦄, s(a, b) ∈ st.2.2 → a ∈ st.1 ∧ b ∈ st.1) ∧
      (SimpleGraph.fromEdgeSet (st.2.2 : Set (Sym2 W))).IsAcyclic ∧
      (∀ w ∈ st.1, (SimpleGraph.fromEdgeSet (st.2.2 : Set (Sym2 W))).Reachable 1 w) := by
  intro t
  induction t with
  | zero =>
    intro _
    classical
    rw [algoState_zero]
    dsimp only
    refine ⟨by simp, by simp, by simp, fun w hw ↦ ?_, fun a ha b hb _ ↦ ?_, by simp,
      fun a b hab ↦ by simp at hab, by simp, fun w hw ↦ ?_⟩
    · simp only [Finset.mem_singleton] at hw; subst hw; simp
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    · simp only [Finset.mem_singleton] at hw; subst hw; rfl
  | succ t ih =>
    intro ht
    obtain ⟨h1, hcard, hL1, hIcc, hInj, hTG, hTverts, hAcyc, hReach⟩ := ih (Nat.lt_of_succ_lt ht)
    classical
    set st := algoState cs t
    have hV_ne : st.1 ≠ Finset.univ := by
      intro heq
      have hc := congrArg Finset.card heq
      rw [hcard, Finset.card_univ] at hc
      omega
    obtain ⟨x, hxV, y, hxy_not, _, _, hspec⟩ := algoStep_spec cs ⟨1, h1⟩ hV_ne
    have hsucc : algoState cs (t + 1) = algoStep cs st := algoState_succ cs t
    obtain ⟨hV', hLnext, hLold, hT'⟩ :=
      hspec (algoState cs (t + 1)).1 (algoState cs (t + 1)).2.1
        (algoState cs (t + 1)).2.2 hsucc.symm
    have hnext_ne1 : x * cs.simple y ≠ 1 := fun heq ↦ hxy_not (heq ▸ h1)
    have hV'_eq : (algoState cs (t + 1)).1 = insert (x * cs.simple y) st.1 := by
      ext w; rw [hV', Finset.mem_insert]
    have hT'_eq : (algoState cs (t + 1)).2.2 = insert s(x, x * cs.simple y) st.2.2 := by
      ext e; rw [hT', Finset.mem_insert]
    have hadj : (coxeterCayleyGraph cs).Adj x (x * cs.simple y) :=
      coxeterCayleyGraph_adj_mul_simple cs x y
    refine ⟨(hV' 1).mpr (Or.inr h1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hV'_eq, Finset.card_insert_of_notMem hxy_not, hcard]
    · rw [hLold 1 hnext_ne1.symm, hL1]
    · intro w hw
      rw [hV'] at hw
      rcases hw with rfl | hw
      · rw [hLnext, hcard]; omega
      · rw [hLold w (fun h ↦ hxy_not (h ▸ hw))]
        have hbw := hIcc w hw
        dsimp only [st] at hbw
        exact ⟨hbw.1, Nat.le_succ_of_le hbw.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, hV'] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exfalso
        rw [hLnext, hLold b (fun h ↦ hxy_not (h ▸ hb)), hcard] at hab
        have hbb := hIcc b hb; dsimp only [st] at hbb
        exact absurd (hab ▸ hbb.2) (Nat.not_succ_le_self _)
      · exfalso
        rw [hLnext, hLold a (fun h ↦ hxy_not (h ▸ ha)), hcard] at hab
        have haa := hIcc a ha; dsimp only [st] at haa
        exact absurd (hab ▸ haa.2) (Nat.not_succ_le_self _)
      · rw [hLold a (fun h ↦ hxy_not (h ▸ ha)), hLold b (fun h ↦ hxy_not (h ▸ hb))] at hab
        exact hInj ha hb hab
    · rw [hT'_eq, Finset.coe_insert]
      exact Set.insert_subset ((SimpleGraph.mem_edgeSet _).mpr hadj) hTG
    · intro a b hab
      rw [hT'] at hab
      rcases hab with hab | hab
      · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(hV' _).mpr (Or.inr hxV), (hV' _).mpr (Or.inl rfl)⟩
        · exact ⟨(hV' _).mpr (Or.inl rfl), (hV' _).mpr (Or.inr hxV)⟩
      · have h0 := hTverts hab
        exact ⟨(hV' a).mpr (Or.inr h0.1), (hV' b).mpr (Or.inr h0.2)⟩
    · rw [hT'_eq, Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union, sup_comm]
      have hnreach : ¬ (SimpleGraph.fromEdgeSet (st.2.2 : Set (Sym2 W))).Reachable
          x (x * cs.simple y) :=
        fun hr ↦ hxy_not (reachable_of_mem_edges_subset hTverts hr hxV)
      exact hAcyc.sup_edge_of_not_reachable hnreach
    · intro w hw
      have hmono : SimpleGraph.fromEdgeSet (st.2.2 : Set (Sym2 W)) ≤
          SimpleGraph.fromEdgeSet ((algoState cs (t + 1)).2.2 : Set (Sym2 W)) := by
        apply SimpleGraph.fromEdgeSet_mono
        rw [hT'_eq, Finset.coe_insert]
        exact Set.subset_insert _ _
      have hadj' : (SimpleGraph.fromEdgeSet ((algoState cs (t + 1)).2.2 : Set (Sym2 W))).Adj
          x (x * cs.simple y) := by
        rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
        refine ⟨(hT' s(x, x * cs.simple y)).mpr (Or.inl rfl), ?_⟩
        simp [Sym2.mem_diagSet, hadj.ne]
      rw [hV'] at hw
      rcases hw with rfl | hw
      · exact ((hReach x hxV).mono hmono).trans hadj'.reachable
      · exact (hReach w hw).mono hmono

private lemma algoState_last_visited_eq_univ [Fintype W] :
    (algoState cs (Fintype.card W - 1)).1 = Finset.univ := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := algoState_invariant cs (Fintype.card W - 1) (by omega)
  apply Finset.eq_univ_of_card
  rw [hinv.2.1]
  omega

theorem algoLabel_one [Fintype W] : algoLabel cs 1 = 1 := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := algoState_invariant cs (Fintype.card W - 1) (by omega)
  rw [algoLabel_def, hinv.2.2.1]

theorem algoLabel_mem_Icc [Fintype W] (w : W) :
    1 ≤ algoLabel cs w ∧ algoLabel cs w ≤ Fintype.card W := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := algoState_invariant cs (Fintype.card W - 1) (by omega)
  have hw : w ∈ (algoState cs (Fintype.card W - 1)).1 := by
    rw [algoState_last_visited_eq_univ cs]; exact Finset.mem_univ w
  have hIcc := hinv.2.2.2.1 w hw
  rw [algoLabel_def]
  omega

theorem algoLabel_injective [Fintype W] : Function.Injective (algoLabel cs) := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := algoState_invariant cs (Fintype.card W - 1) (by omega)
  intro a b hab
  have ha : a ∈ ((algoState cs (Fintype.card W - 1)).1 : Set W) := by
    rw [algoState_last_visited_eq_univ cs]; exact Finset.mem_coe.mpr (Finset.mem_univ a)
  have hb : b ∈ ((algoState cs (Fintype.card W - 1)).1 : Set W) := by
    rw [algoState_last_visited_eq_univ cs]; exact Finset.mem_coe.mpr (Finset.mem_univ b)
  exact hinv.2.2.2.2.1 ha hb hab

@[simp]
theorem algoLabel_eq_iff [Fintype W] {w₁ w₂ : W} :
    algoLabel cs w₁ = algoLabel cs w₂ ↔ w₁ = w₂ :=
  (algoLabel_injective cs).eq_iff

theorem isSpanningTree_algoSpanningTree [Fintype W] :
    (coxeterCayleyGraph cs).IsSpanningTree (algoSpanningTree cs) := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := algoState_invariant cs (Fintype.card W - 1) (by omega)
  rw [SimpleGraph.isSpanningTree_iff, algoSpanningTree_def]
  refine ⟨hinv.2.2.2.2.2.1, (SimpleGraph.isTree_iff _).mpr
    ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨1, fun w ↦ ?_⟩,
      hinv.2.2.2.2.2.2.2.1⟩⟩
  have hw : w ∈ (algoState cs (Fintype.card W - 1)).1 := by
    rw [algoState_last_visited_eq_univ cs]; exact Finset.mem_univ w
  exact hinv.2.2.2.2.2.2.2.2 w hw

theorem card_algoSpanningTree [Fintype W] :
    (algoSpanningTree cs).card = Fintype.card W - 1 :=
  (isSpanningTree_algoSpanningTree cs).card_eq

/-- Bijection `W ≃ Fin (Fintype.card W)` induced by `algoLabel cs` via `w ↦ algoLabel cs w - 1`. -/
noncomputable def algoLabelEquiv [Fintype W] : W ≃ Fin (Fintype.card W) :=
  Equiv.ofBijective
    (fun w ↦ ⟨algoLabel cs w - 1, by have h := algoLabel_mem_Icc cs w; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab ↦ by
      have h1 := congrArg Fin.val hab
      dsimp only at h1
      have ha := (algoLabel_mem_Icc cs a).1
      have hb := (algoLabel_mem_Icc cs b).1
      exact algoLabel_injective cs (by omega), by simp⟩)

@[simp]
theorem algoLabelEquiv_apply [Fintype W] (w : W) :
    (algoLabelEquiv cs w : ℕ) = algoLabel cs w - 1 := by
  rw [algoLabelEquiv]; rfl

theorem algoLabel_eq_algoLabelEquiv_add_one [Fintype W] (w : W) :
    algoLabel cs w = algoLabelEquiv cs w + 1 := by
  have h := (algoLabel_mem_Icc cs w).1
  rw [algoLabelEquiv_apply]
  omega

@[simp]
theorem algoLabelEquiv_one [Fintype W] : algoLabelEquiv cs 1 = 0 := by
  apply Fin.ext; rw [algoLabelEquiv_apply, algoLabel_one]; rfl

@[simp]
theorem algoLabelEquiv_symm_zero [Fintype W] : (algoLabelEquiv cs).symm 0 = 1 := by
  rw [Equiv.symm_apply_eq, algoLabelEquiv_one]

@[simp]
theorem algoLabel_algoLabelEquiv_symm [Fintype W] (k : Fin (Fintype.card W)) :
    algoLabel cs ((algoLabelEquiv cs).symm k) = k.val + 1 := by
  rw [algoLabel_eq_algoLabelEquiv_add_one, Equiv.apply_symm_apply]

theorem algoLabelEquiv_lt_iff_algoLabel_lt [Fintype W] (w₁ w₂ : W) :
    algoLabelEquiv cs w₁ < algoLabelEquiv cs w₂ ↔ algoLabel cs w₁ < algoLabel cs w₂ := by
  have h1 := (algoLabel_mem_Icc cs w₁).1
  have h2 := (algoLabel_mem_Icc cs w₂).1
  rw [Fin.lt_def, algoLabelEquiv_apply, algoLabelEquiv_apply]
  omega

/-- **Prim MST optimality** (`main.tex:516`): `algoSpanningTree cs` minimizes total edge cost over
all spanning trees of `coxeterCayleyGraph cs`. -/
theorem algoSpanningTree_mst [Fintype W] :
    ∀ T' : Finset (Sym2 W), (coxeterCayleyGraph cs).IsSpanningTree T' →
      ∑ e ∈ algoSpanningTree cs, cayleyEdgeCost cs e ≤ ∑ e ∈ T', cayleyEdgeCost cs e := by
  classical
  let _ : DecidableEq W := Classical.decEq W
  let G := coxeterCayleyGraph cs
  let c := cayleyEdgeCost cs
  have hG : G.Connected := coxeterCayleyGraph_connected cs
  have hMST_ex : ∃ Topt : Finset (Sym2 W), G.IsSpanningTree Topt ∧
      ∀ U : Finset (Sym2 W), G.IsSpanningTree U → ∑ e ∈ Topt, c e ≤ ∑ e ∈ U, c e := by
    obtain ⟨τ, hτ⟩ := exists_equiv_monotone (fun e : ↥G.edgeFinset ↦ c e.val)
    have hkr := hG.kruskal_minimum_spanning_tree hτ
    exact ⟨G.kruskalFinset τ, hkr.1, hkr.2.2.2⟩
  have hinv_mst : ∀ t : ℕ, t < Fintype.card W →
      ∃ Tstar : Finset (Sym2 W), G.IsSpanningTree Tstar ∧
        (∀ U : Finset (Sym2 W), G.IsSpanningTree U → ∑ e ∈ Tstar, c e ≤ ∑ e ∈ U, c e) ∧
        (algoState cs t).2.2 ⊆ Tstar := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨Topt, hTopt, hmin⟩ := hMST_ex
      refine ⟨Topt, hTopt, hmin, ?_⟩
      rw [algoState_zero]
      simp
    | succ t ih =>
      intro ht
      obtain ⟨Tstar, hTstar, hmin, hsub⟩ := ih (Nat.lt_of_succ_lt ht)
      have hinv_t := algoState_invariant cs t (Nat.lt_of_succ_lt ht)
      set st := algoState cs t
      have hV_ne : st.1 ≠ Finset.univ := by
        intro heq
        have hc := congrArg Finset.card heq
        rw [hinv_t.2.1, Finset.card_univ] at hc
        omega
      obtain ⟨x, hxV, y, hxy_not, hy_min, _, hspec⟩ := algoStep_spec cs ⟨1, hinv_t.1⟩ hV_ne
      have hsucc : algoState cs (t + 1) = algoStep cs st := algoState_succ cs t
      obtain ⟨_, _, _, hT'⟩ :=
        hspec (algoState cs (t + 1)).1 (algoState cs (t + 1)).2.1
          (algoState cs (t + 1)).2.2 hsucc.symm
      let next := x * cs.simple y
      let e_new : Sym2 W := s(x, next)
      by_cases he_in : e_new ∈ Tstar
      · refine ⟨Tstar, hTstar, hmin, fun e he ↦ ?_⟩
        rw [hT'] at he
        exact he.elim (fun h ↦ h ▸ he_in) (fun h ↦ hsub h)
      · obtain ⟨p, hp, -⟩ := hTstar.2.existsUnique_path x next
        obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (st.1 : Set W) hxV hxy_not
        let f : Sym2 W := d.edge
        have hf_edges : f ∈ p.edges := List.mem_map_of_mem hd
        have hf_Tstar : f ∈ Tstar := by
          have hp_sub := p.edges_subset_edgeSet hf_edges
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hp_sub
          exact Finset.mem_coe.mp hp_sub.1
        have hd_adjG : G.Adj d.fst d.snd :=
          (SimpleGraph.mem_edgeSet _).mp (hTstar.1 hf_Tstar)
        obtain ⟨j, hj⟩ := (coxeterCayleyGraph_adj_iff cs d.fst d.snd).mp hd_adjG
        have hj_ge : y ≤ j := hy_min d.fst hd1 j (hj ▸ hd2)
        have hcost_le : c e_new ≤ c f := by
          change cayleyEdgeCost cs s(x, x * cs.simple y) ≤ cayleyEdgeCost cs s(d.fst, d.snd)
          rw [hj]
          exact (cayleyEdgeCost_le_iff cs).mpr hj_ge
        let Tnext : Finset (Sym2 W) := (Tstar \ {f}) ∪ {e_new}
        have hTnext : G.IsSpanningTree Tnext :=
          hTstar.sdiff_singleton_union_singleton_of_mem_edges
            (coxeterCayleyGraph_adj_mul_simple cs x y) he_in hp hf_edges
        have hTnext_eq : Tnext = insert e_new (Tstar.erase f) := by
          dsimp only [Tnext]
          rw [Finset.sdiff_singleton_eq_erase, Finset.union_singleton]
        have he_not_erase : e_new ∉ Tstar.erase f := fun hm ↦
          he_in (Finset.mem_of_mem_erase hm)
        have hsum_le : ∑ e ∈ Tnext, c e ≤ ∑ e ∈ Tstar, c e := by
          rw [hTnext_eq, Finset.sum_insert he_not_erase, ← Finset.add_sum_erase Tstar c hf_Tstar]
          exact add_le_add hcost_le le_rfl
        have hsub_next : (algoState cs (t + 1)).2.2 ⊆ Tnext := by
          intro e he
          rw [hT'] at he
          rw [hTnext_eq, Finset.mem_insert]
          rcases he with rfl | he
          · exact Or.inl rfl
          · refine Or.inr (Finset.mem_erase.mpr ⟨?_, hsub he⟩)
            rintro rfl
            exact hd2 (hinv_t.2.2.2.2.2.2.1 he).2
        exact ⟨Tnext, hTnext, fun U hU ↦ hsum_le.trans (hmin U hU), hsub_next⟩
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  obtain ⟨Tstar, hTstar, hmin, hsub⟩ := hinv_mst (Fintype.card W - 1) (by omega)
  rw [← algoSpanningTree_def] at hsub
  have hcard_eq : (algoSpanningTree cs).card = Tstar.card := by
    rw [card_algoSpanningTree cs, hTstar.card_eq]
  rw [Finset.eq_of_subset_of_card_le hsub hcard_eq.ge]
  exact hmin

end AlgorithmMinMin

/-! ### Theorem 5.3 and Corollary 5.4: coincidence with the deletion order `<_Δ^W` -/

section TheoremFiveThree

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

noncomputable instance instDecidableRelCoxDeletionLT : DecidableRel (coxDeletionLT cs) :=
  fun _ _ ↦ Classical.propDecidable _

private noncomputable def coxRank [Fintype W] (w : W) : ℕ :=
  (Finset.univ.filter fun u : W ↦ coxDeletionLT cs u w).card

private lemma coxRank_lt_iff [Fintype W] {u v : W} :
    coxRank cs u < coxRank cs v ↔ coxDeletionLT cs u v := by
  have hlt_imp : ∀ a b : W, coxDeletionLT cs a b → coxRank cs a < coxRank cs b := by
    intro a b hab
    rw [coxRank, coxRank]
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, coxDeletionLT_trans cs hx.2 hab⟩
    · have ha : a ∈ Finset.univ.filter fun x : W ↦ coxDeletionLT cs x a :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
      rw [Finset.mem_filter] at ha
      exact coxDeletionLT_irrefl cs a ha.2
  constructor
  · intro hr
    rcases coxDeletionLT_trichotomous cs u v with h | rfl | h
    · exact h
    · exact absurd hr (lt_irrefl _)
    · exact absurd (hlt_imp v u h) (lt_asymm hr)
  · exact hlt_imp u v

private lemma coxRank_eq_iff [Fintype W] {u v : W} : coxRank cs u = coxRank cs v ↔ u = v := by
  constructor
  · intro h
    rcases coxDeletionLT_trichotomous cs u v with hlt | rfl | hlt
    · exact absurd ((coxRank_lt_iff cs).mpr hlt) (by rw [h]; exact lt_irrefl _)
    · rfl
    · exact absurd ((coxRank_lt_iff cs).mpr hlt) (by rw [h]; exact lt_irrefl _)
  · rintro rfl; rfl

private lemma coxRank_one [Fintype W] : coxRank cs 1 = 0 := by
  rw [coxRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  exact not_coxDeletionLT_one_right cs u

private lemma coxDeletionLE_wordProd_append {x : W} {y : B} :
    deletionLE (deletionNormalForm cs (x * cs.simple y)) (deletionNormalForm cs x ++ [y]) := by
  obtain ⟨σ, hsub, hσ_red, hσ_prod⟩ :=
    cs.exists_isReduced_sublist (deletionNormalForm cs x ++ [y])
  have hprod : cs.wordProd (deletionNormalForm cs x ++ [y]) = x * cs.simple y := by
    rw [cs.wordProd_append, cs.wordProd_singleton, wordProd_deletionNormalForm]
  exact deletionLE_trans
    (deletionLE_deletionNormalForm_of_isReduced cs hσ_red (hσ_prod.trans hprod))
    (deletionLE_of_sublist hsub)

private lemma algoState_rank_invariant [Fintype W] :
    ∀ t : ℕ, t < Fintype.card W →
      let st := algoState cs t
      (∀ u : W, u ∈ st.1 ↔ coxRank cs u ≤ t) ∧
      (∀ u ∈ st.1, st.2.1 u = coxRank cs u + 1) ∧
      (∀ e : Sym2 W, e ∈ st.2.2 ↔
        ∃ (w : W) (hw : w ≠ 1), w ∈ st.1 ∧
          e = s(w * cs.simple (cs.firstRightDescent w hw), w)) := by
  intro t
  induction t with
  | zero =>
    intro _
    classical
    rw [algoState_zero]
    dsimp only
    refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, fun e ↦ ?_⟩
    · rw [Finset.mem_singleton, Nat.le_zero, ← coxRank_one cs, coxRank_eq_iff cs]
    · rw [Finset.mem_singleton] at hu; subst hu; simp [coxRank_one cs]
    · simp only [Finset.notMem_empty, Finset.mem_singleton, false_iff]
      rintro ⟨w, hw, rfl, _⟩
      exact hw rfl
  | succ t ih =>
    intro ht
    obtain ⟨ih_mem, ih_lbl, ih_tree⟩ := ih (Nat.lt_of_succ_lt ht)
    have hinv_t := algoState_invariant cs t (Nat.lt_of_succ_lt ht)
    classical
    set st := algoState cs t
    have hV_ne : st.1 ≠ Finset.univ := by
      intro heq
      have hc := congrArg Finset.card heq
      rw [hinv_t.2.1, Finset.card_univ] at hc
      omega
    have hcompl_ne : (Finset.univ \ st.1).Nonempty := by
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot
      exact hV_ne (Finset.eq_univ_iff_forall.mpr fun u ↦ hnot (Finset.mem_univ u))
    obtain ⟨w, hw_mem, hw_min⟩ := (Finset.univ \ st.1).exists_min_image (coxRank cs) hcompl_ne
    have hw_not : w ∉ st.1 := (Finset.mem_sdiff.mp hw_mem).2
    have hw_ne1 : w ≠ 1 := fun heq ↦ hw_not (heq ▸ hinv_t.1)
    have hfilter_eq : (Finset.univ.filter fun u : W ↦ coxDeletionLT cs u w) = st.1 := by
      ext u
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, huw⟩
        by_contra hu_not
        have hlt := (coxRank_lt_iff cs).mpr huw
        have hle := hw_min u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
        omega
      · intro hu
        have hru : coxRank cs u ≤ t := (ih_mem u).mp hu
        have hrw : ¬ coxRank cs w ≤ t := fun hle ↦ hw_not ((ih_mem w).mpr hle)
        exact ⟨Finset.mem_univ u, (coxRank_lt_iff cs).mp (by omega)⟩
    have hrw_eq : coxRank cs w = t + 1 := by
      rw [coxRank, hfilter_eq, hinv_t.2.1]
    set s := cs.firstRightDescent w hw_ne1
    set u := w * cs.simple s
    have hu_bruhat : cs.BruhatLE u w :=
      (cs.bruhatCovBy_mul_simple_of_isRightDescent
        (cs.isRightDescent_firstRightDescent hw_ne1)).bruhatLE
    have hu_ne : u ≠ w := by
      intro heq
      have hlen := cs.length_mul_simple_firstRightDescent hw_ne1
      change cs.length u + 1 = cs.length w at hlen
      rw [heq] at hlen
      omega
    have hu_lt_w : coxDeletionLT cs u w := coxDeletionLT_of_bruhatLT_ne cs hu_bruhat hu_ne
    have hu_V : u ∈ st.1 := by
      rw [← hfilter_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ u, hu_lt_w⟩
    have hus_eq : u * cs.simple s = w := cs.simple_mul_simple_cancel_right s
    have hnf_w : deletionNormalForm cs w = deletionNormalForm cs u ++ [s] := by
      rw [deletionNormalForm_eq_invShortLexNormalForm, deletionNormalForm_eq_invShortLexNormalForm]
      exact cs.invShortLexNormalForm_ne_one hw_ne1
    obtain ⟨x_step, hx_step_V, y_step, hxy_step_not, hy_step_min, hx_step_min, hspec⟩ :=
      algoStep_spec cs ⟨1, hinv_t.1⟩ hV_ne
    have hsucc : algoState cs (t + 1) = algoStep cs st := algoState_succ cs t
    obtain ⟨hV', hLnext, hLold, hT'⟩ :=
      hspec (algoState cs (t + 1)).1 (algoState cs (t + 1)).2.1
        (algoState cs (t + 1)).2.2 hsucc.symm
    have hcross_cmp : ∀ x' ∈ st.1, ∀ y' : B, x' * cs.simple y' ∉ st.1 →
        s ≤ y' ∧ (y' = s → st.2.1 u ≤ st.2.1 x') := by
      intro x' hx' y' hz_not
      let z := x' * cs.simple y'
      have hz_rank : t + 1 ≤ coxRank cs z := by
        by_contra hlt
        exact hz_not ((ih_mem z).mpr (by omega))
      have hw_le_z : coxDeletionLE cs w z := by
        rw [coxDeletionLE_iff_lt_or_eq, ← coxRank_lt_iff cs, ← coxRank_eq_iff cs, hrw_eq]
        omega
      have hw_le_app : deletionLE (deletionNormalForm cs u ++ [s])
          (deletionNormalForm cs x' ++ [y']) := by
        rw [← hnf_w]
        exact deletionLE_trans ((coxDeletionLE_iff cs w z).mp hw_le_z)
          (coxDeletionLE_wordProd_append cs)
      have hua : deletionLT (deletionNormalForm cs u) (deletionNormalForm cs u ++ [s]) :=
        deletionLT_of_sublist_ne (List.sublist_append_left _ [s]) (by simp)
      have hvb : deletionLT (deletionNormalForm cs x') (deletionNormalForm cs x' ++ [y']) :=
        deletionLT_of_sublist_ne (List.sublist_append_left _ [y']) (by simp)
      have hva : deletionLT (deletionNormalForm cs x') (deletionNormalForm cs u ++ [s]) := by
        rw [← hnf_w, ← coxDeletionLT_iff, ← coxRank_lt_iff cs, hrw_eq]
        have hrx' : coxRank cs x' ≤ t := (ih_mem x').mp hx'
        omega
      have hub : deletionLT (deletionNormalForm cs u) (deletionNormalForm cs x' ++ [y']) := by
        have h1 : deletionLT (deletionNormalForm cs u) (deletionNormalForm cs w) :=
          (coxDeletionLT_iff cs u w).mp hu_lt_w
        have hle_z : deletionLE (deletionNormalForm cs w) (deletionNormalForm cs x' ++ [y']) :=
          deletionLE_trans ((coxDeletionLE_iff cs w z).mp hw_le_z)
            (coxDeletionLE_wordProd_append cs)
        rcases (deletionLE_iff_lt_or_eq _ _).mp hle_z with h2 | h2
        · exact deletionLT_trans h1 h2
        · exact h2 ▸ h1
      have hnot_lt := not_deletionLT_of_le hw_le_app
      rw [deletionLT_split_right_iff (deletionNormalForm cs x') (deletionNormalForm cs u)
        y' s hvb hub hva hua] at hnot_lt
      rw [not_or, not_and] at hnot_lt
      refine ⟨not_lt.mp hnot_lt.1, fun hy_eq ↦ ?_⟩
      have hnot_xu : ¬ coxDeletionLT cs x' u := fun hbad ↦
        hnot_lt.2 hy_eq ((coxDeletionLT_iff cs x' u).mp hbad)
      rw [← coxRank_lt_iff cs] at hnot_xu
      rw [ih_lbl u hu_V, ih_lbl x' hx']
      omega
    have hy_eq_s : y_step = s := by
      have h1 : s ≤ y_step := (hcross_cmp x_step hx_step_V y_step hxy_step_not).1
      have h2 : y_step ≤ s := hy_step_min u hu_V s (hus_eq.symm ▸ hw_not)
      exact le_antisymm h2 h1
    have hx_eq_u : x_step = u := by
      have h1 : st.2.1 u ≤ st.2.1 x_step :=
        (hcross_cmp x_step hx_step_V y_step hxy_step_not).2 hy_eq_s
      have h2 : st.2.1 x_step ≤ st.2.1 u :=
        hx_step_min u hu_V (by rw [hy_eq_s, hus_eq]; exact hw_not)
      exact hinv_t.2.2.2.2.1 hx_step_V hu_V (le_antisymm h2 h1)
    have hnext_eq_w : x_step * cs.simple y_step = w := by rw [hx_eq_u, hy_eq_s, hus_eq]
    rw [hnext_eq_w] at hV' hLnext hLold hT'
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun e ↦ ?_⟩
    · rw [hV', ih_mem v]
      constructor
      · rintro (rfl | hv)
        · rw [hrw_eq]
        · omega
      · intro hv_le
        rcases eq_or_ne v w with rfl | hvw
        · exact Or.inl rfl
        · refine Or.inr ?_
          have hne_rk : coxRank cs v ≠ t + 1 := by
            rw [ne_eq, ← hrw_eq, coxRank_eq_iff cs]; exact hvw
          omega
    · rw [hV'] at hv
      rcases hv with rfl | hv
      · rw [hLnext, hinv_t.2.1, hrw_eq]
      · have hvw : v ≠ w := fun heq ↦ hw_not (heq ▸ hv)
        rw [hLold v hvw, ih_lbl v hv]
    · rw [hT', hx_eq_u, ih_tree e]
      constructor
      · rintro (rfl | ⟨v, hv_ne, hv_st, rfl⟩)
        · exact ⟨w, hw_ne1, (hV' w).mpr (Or.inl rfl), by simp [s, u]⟩
        · exact ⟨v, hv_ne, (hV' v).mpr (Or.inr hv_st), rfl⟩
      · rintro ⟨v, hv_ne, hv_st, rfl⟩
        rw [hV'] at hv_st
        rcases hv_st with rfl | hv_st
        · exact Or.inl (by simp [s, u])
        · exact Or.inr ⟨v, hv_ne, hv_st, rfl⟩

/-- **Theorem 5.3 (`Theorem min min equal deletion`)**: `algoLabel cs w` equals `1` plus the number
of elements strictly below `w` in the deletion order `<_Δ^W`. -/
theorem algoLabel_eq_rank [Fintype W] (w : W)
    [DecidablePred fun u : W ↦ coxDeletionLT cs u w] :
    algoLabel cs w = (Finset.univ.filter fun u : W ↦ coxDeletionLT cs u w).card + 1 := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := (algoState_rank_invariant cs (Fintype.card W - 1) (by omega)).2.1
  have hw : w ∈ (algoState cs (Fintype.card W - 1)).1 := by
    rw [algoState_last_visited_eq_univ cs]; exact Finset.mem_univ w
  rw [algoLabel_def, hinv w hw, coxRank]
  congr 2
  apply Finset.filter_congr_decidable

/-- **Corollary 5.4 (`Corollary min min equal deletion`)**: `algoLabel cs` is an order embedding
from `(W, <_Δ^W)` to `ℕ`. -/
theorem algoLabel_lt_iff_coxDeletionLT [Fintype W] (w₁ w₂ : W) :
    algoLabel cs w₁ < algoLabel cs w₂ ↔ coxDeletionLT cs w₁ w₂ := by
  rw [algoLabel_eq_rank cs w₁, algoLabel_eq_rank cs w₂, Nat.add_lt_add_iff_right]
  exact coxRank_lt_iff cs

theorem algoLabel_le_iff_coxDeletionLE [Fintype W] (w₁ w₂ : W) :
    algoLabel cs w₁ ≤ algoLabel cs w₂ ↔ coxDeletionLE cs w₁ w₂ := by
  rw [le_iff_lt_or_eq, algoLabel_lt_iff_coxDeletionLT cs, algoLabel_eq_iff cs,
    coxDeletionLE_iff_lt_or_eq]

theorem algoLabelEquiv_lt_iff_coxDeletionLT [Fintype W] (w₁ w₂ : W) :
    algoLabelEquiv cs w₁ < algoLabelEquiv cs w₂ ↔ coxDeletionLT cs w₁ w₂ := by
  rw [Fin.lt_def, algoLabelEquiv_apply, algoLabelEquiv_apply,
    ← algoLabel_lt_iff_coxDeletionLT cs w₁ w₂]
  have h1 := (algoLabel_mem_Icc cs w₁).1
  have h2 := (algoLabel_mem_Icc cs w₂).1
  omega

theorem card_filter_algoLabel_lt [Fintype W] (w : W) :
    (Finset.univ.filter fun u : W ↦ algoLabel cs u < algoLabel cs w).card =
      algoLabel cs w - 1 := by
  have heq : (Finset.univ.filter fun u : W ↦ algoLabel cs u < algoLabel cs w) =
      (Finset.univ.filter fun u : W ↦ coxDeletionLT cs u w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, algoLabel_lt_iff_coxDeletionLT]
  rw [heq, algoLabel_eq_rank cs w, Nat.add_sub_cancel]

theorem algoLabel_gt_one_of_ne_one [Fintype W] {w : W} (hw : w ≠ 1) : 1 < algoLabel cs w := by
  rw [← algoLabel_one cs, algoLabel_lt_iff_coxDeletionLT cs]
  exact (coxDeletionLT_one_iff cs w).mpr hw

@[simp]
theorem algoLabel_simple_lt_iff [Fintype W] (i j : B) :
    algoLabel cs (cs.simple i) < algoLabel cs (cs.simple j) ↔ i < j := by
  rw [algoLabel_lt_iff_coxDeletionLT cs, coxDeletionLT_simple_iff]

/-- Exact parent-edge characterization of the Prim spanning tree `algoSpanningTree cs`. -/
theorem mem_algoSpanningTree_iff [Fintype W] {e : Sym2 W} :
    e ∈ algoSpanningTree cs ↔
      ∃ (w : W) (hw : w ≠ 1), e = s(w * cs.simple (cs.firstRightDescent w hw), w) := by
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hinv := (algoState_rank_invariant cs (Fintype.card W - 1) (by omega)).2.2
  rw [algoSpanningTree_def, hinv e]
  constructor
  · rintro ⟨w, hw, _, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_, rfl⟩
    rw [algoState_last_visited_eq_univ cs]; exact Finset.mem_univ w

end TheoremFiveThree

/-! ### Examples: `Sym 3` and `Sym 4` (Tables 2 & 3, `Images/sym3*.png`, `sym4*.png`) -/

section Examples

private def permWord {n : ℕ} (ω : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (ω.map TauCeti.BraidGroup.transposition).prod

private lemma permWord_eq {n : ℕ} (ω : List (Fin (n - 1))) :
    (TauCeti.permCoxeterSystem n).wordProd ω = permWord ω :=
  TauCeti.permCoxeterSystem_wordProd ω

private def swapNat (i x : ℕ) : ℕ :=
  if x = i then i + 1 else if x = i + 1 then i else x

private def wordApplyNat : List ℕ → ℕ → ℕ
  | [], x => x
  | i :: ω, x => swapNat i (wordApplyNat ω x)

private def wordPermList (n : ℕ) (ω : List ℕ) : List ℕ :=
  (List.range n).map (wordApplyNat ω)

private def permToNatList (n : ℕ) (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun k ↦ (σ k).val

private lemma val_transposition_apply {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (TauCeti.BraidGroup.transposition i x).val = swapNat i.val x.val := by
  rw [TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_def, swapNat]
  by_cases h1 : x = TauCeti.BraidGroup.strand i
  · subst h1; simp [TauCeti.BraidGroup.val_strand]
  · by_cases h2 : x = TauCeti.BraidGroup.strandSucc i
    · subst h2
      have hne_s : TauCeti.BraidGroup.strandSucc i ≠ TauCeti.BraidGroup.strand i := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc] at hv
      simp [hne_s, TauCeti.BraidGroup.val_strandSucc]
    · have hne1 : x.val ≠ i.val := fun h ↦
        h1 (Fin.ext (h.trans (TauCeti.BraidGroup.val_strand i).symm))
      have hne2 : x.val ≠ i.val + 1 := fun h ↦
        h2 (Fin.ext (h.trans (TauCeti.BraidGroup.val_strandSucc i).symm))
      simp [h1, h2, hne1, hne2]

private lemma val_permWord_apply {n : ℕ} :
    ∀ (ω : List (Fin (n - 1))) (x : Fin n),
      (permWord ω x).val = wordApplyNat (ω.map Fin.val) x.val
  | [], _ => by simp [permWord, wordApplyNat]
  | i :: ω, x => by
    simp only [permWord, List.map_cons, List.prod_cons, Equiv.Perm.coe_mul,
      Function.comp_apply, wordApplyNat]
    rw [val_transposition_apply]
    exact congrArg (swapNat i.val) (val_permWord_apply ω x)

private lemma permToNatList_permWord {n : ℕ} (ω : List (Fin (n - 1))) :
    permToNatList n (permWord ω) = wordPermList n (ω.map Fin.val) := by
  refine List.ext_getElem (by simp [permToNatList, wordPermList]) fun k hk _ ↦ ?_
  simp [permToNatList, wordPermList, val_permWord_apply]

private lemma permToNatList_injective {n : ℕ} : Function.Injective (permToNatList n) := by
  intro σ₁ σ₂ h
  ext k
  have hk := congrArg (fun l : List ℕ ↦ l[k.val]!) h
  have hlt₁ : k.val < (permToNatList n σ₁).length := by simp [permToNatList]
  have hlt₂ : k.val < (permToNatList n σ₂).length := by simp [permToNatList]
  rw [getElem!_pos (permToNatList n σ₁) k.val hlt₁,
    getElem!_pos (permToNatList n σ₂) k.val hlt₂] at hk
  simp only [permToNatList, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hk
  exact hk

private def listFirstDescent? (v : List ℕ) : Option ℕ :=
  (List.range (v.length - 1)).find? fun i ↦ decide (v[i + 1]! < v[i]!)

private lemma permToNatList_descent_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    (permToNatList n σ)[i.val + 1]! < (permToNatList n σ)[i.val]! ↔
      (TauCeti.permCoxeterSystem n).IsRightDescent σ i := by
  have hlen : (permToNatList n σ).length = n := by simp [permToNatList]
  have h1 : i.val < (permToNatList n σ).length := by rw [hlen]; omega
  have h2 : i.val + 1 < (permToNatList n σ).length := by rw [hlen]; omega
  rw [getElem!_pos (permToNatList n σ) (i.val + 1) h2,
    getElem!_pos (permToNatList n σ) i.val h1]
  simp only [permToNatList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hs1 : (⟨i.val, by omega⟩ : Fin n) = TauCeti.BraidGroup.strand i :=
    Fin.ext (TauCeti.BraidGroup.val_strand i).symm
  have hs2 : (⟨i.val + 1, by omega⟩ : Fin n) = TauCeti.BraidGroup.strandSucc i :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc i).symm
  rw [hs1, hs2, ← Fin.lt_def, TauCeti.isRightDescent_permCoxeterSystem_iff]

private lemma listFirstDescent?_eq_none_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    listFirstDescent? (permToNatList n σ) = none ↔ σ = 1 := by
  have hlen : (permToNatList n σ).length = n := by simp [permToNatList]
  rw [listFirstDescent?, hlen, List.find?_eq_none]
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := (TauCeti.permCoxeterSystem n).exists_rightDescent_of_ne_one hne
    exact absurd (decide_eq_true ((permToNatList_descent_iff σ i).mpr hi))
      (h i.val (List.mem_range.mpr i.isLt))
  · rintro rfl k hk
    rw [List.mem_range] at hk
    rw [decide_eq_true_eq, permToNatList_descent_iff 1 ⟨k, hk⟩]
    simp only [TauCeti.isRightDescent_permCoxeterSystem_iff, Equiv.Perm.coe_one, id_eq,
      Fin.lt_def, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    omega

private lemma listFirstDescent?_eq_some {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    listFirstDescent? (permToNatList n σ) =
      some ((TauCeti.permCoxeterSystem n).firstRightDescent σ hσ).val := by
  have hne : listFirstDescent? (permToNatList n σ) ≠ none := by
    rwa [ne_eq, listFirstDescent?_eq_none_iff]
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hi]
  have hlen : (permToNatList n σ).length = n := by simp [permToNatList]
  rw [listFirstDescent?, hlen, List.find?_eq_some_iff_getElem] at hi
  obtain ⟨hp, k, hk, hget, hmin⟩ := hi
  simp only [List.getElem_range] at hp hget
  have hk_lt : k < n - 1 := by simpa using hk
  subst hget
  congr 1
  symm
  have hfirst : (TauCeti.permCoxeterSystem n).firstRightDescent σ hσ = ⟨k, hk_lt⟩ := by
    rw [(TauCeti.permCoxeterSystem n).firstRightDescent_eq_iff hσ]
    refine ⟨(permToNatList_descent_iff σ ⟨k, hk_lt⟩).mp (of_decide_eq_true hp),
      fun j hj hjd ↦ ?_⟩
    exact absurd (decide_eq_true ((permToNatList_descent_iff σ j).mpr hjd))
      (by simpa using hmin j.val hj)
  exact congrArg Fin.val hfirst

private def swapListAt (i : ℕ) (v : List ℕ) : List ℕ :=
  (List.range v.length).map fun k ↦
    if k = i then v[i + 1]! else if k = i + 1 then v[i]! else v[k]!

private lemma swapListAt_permToNatList {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    swapListAt i.val (permToNatList n σ) =
      permToNatList n (σ * TauCeti.BraidGroup.transposition i) := by
  have hlen : (permToNatList n σ).length = n := by simp [permToNatList]
  refine List.ext_getElem (by simp [swapListAt, permToNatList]) fun k hk _ ↦ ?_
  have hk_n : k < n := by simpa [swapListAt, hlen] using hk
  dsimp only [swapListAt]
  simp only [hlen, List.getElem_map, List.getElem_range]
  have h1 : i.val < (permToNatList n σ).length := by rw [hlen]; omega
  have h2 : i.val + 1 < (permToNatList n σ).length := by rw [hlen]; omega
  have h3 : k < (permToNatList n σ).length := by rw [hlen]; exact hk_n
  rw [getElem!_pos (permToNatList n σ) (i.val + 1) h2,
    getElem!_pos (permToNatList n σ) i.val h1,
    getElem!_pos (permToNatList n σ) k h3]
  simp only [permToNatList, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
    Equiv.Perm.coe_mul, Function.comp_apply]
  have htr : TauCeti.BraidGroup.transposition i ⟨k, hk_n⟩ =
      if k = i.val then ⟨i.val + 1, by omega⟩
      else if k = i.val + 1 then ⟨i.val, by omega⟩
      else ⟨k, hk_n⟩ := by
    apply Fin.ext
    rw [val_transposition_apply, swapNat]
    split_ifs <;> rfl
  rw [htr]
  split_ifs <;> rfl

private def rlexListAux : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v =>
    match listFirstDescent? v with
    | none => []
    | some i => rlexListAux fuel (swapListAt i v) ++ [i]

private def rlexList (v : List ℕ) : List ℕ :=
  rlexListAux (v.length * v.length) v

private lemma rlexListAux_eq_invShortLexNormalForm {n : ℕ} :
    ∀ (fuel : ℕ) (σ : Equiv.Perm (Fin n)),
      (TauCeti.permCoxeterSystem n).length σ ≤ fuel →
      rlexListAux fuel (permToNatList n σ) =
        ((TauCeti.permCoxeterSystem n).invShortLexNormalForm σ).map Fin.val
  | 0, σ, hlen => by
    have h0 : (TauCeti.permCoxeterSystem n).length σ = 0 := Nat.eq_zero_of_le_zero hlen
    rw [(TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp h0,
      rlexListAux, (TauCeti.permCoxeterSystem n).invShortLexNormalForm_one, List.map_nil]
  | fuel + 1, σ, hlen => by
    by_cases hσ : σ = 1
    · subst hσ
      rw [rlexListAux, (listFirstDescent?_eq_none_iff 1).mpr rfl,
        (TauCeti.permCoxeterSystem n).invShortLexNormalForm_one, List.map_nil]
    · let i := (TauCeti.permCoxeterSystem n).firstRightDescent σ hσ
      rw [rlexListAux, listFirstDescent?_eq_some hσ]
      dsimp only
      have hlen' : (TauCeti.permCoxeterSystem n).length
          (σ * TauCeti.BraidGroup.transposition i) ≤ fuel := by
        have hstep := (TauCeti.permCoxeterSystem n).length_mul_simple_firstRightDescent hσ
        rw [TauCeti.permCoxeterSystem_simple] at hstep
        change (TauCeti.permCoxeterSystem n).length
          (σ * TauCeti.BraidGroup.transposition i) + 1 =
          (TauCeti.permCoxeterSystem n).length σ at hstep
        omega
      rw [swapListAt_permToNatList σ i, rlexListAux_eq_invShortLexNormalForm fuel _ hlen',
        (TauCeti.permCoxeterSystem n).invShortLexNormalForm_ne_one hσ,
        TauCeti.permCoxeterSystem_simple, List.map_append, List.map_cons, List.map_nil]

private lemma rlexList_eq_invShortLexNormalForm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rlexList (permToNatList n σ) =
      ((TauCeti.permCoxeterSystem n).invShortLexNormalForm σ).map Fin.val := by
  have hlen : (permToNatList n σ).length = n := by simp [permToNatList]
  rw [rlexList, hlen]
  refine rlexListAux_eq_invShortLexNormalForm (n * n) σ ?_
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
  exact (Finset.card_filter_le _ _).trans (by simp)

private def parentList (v : List ℕ) : List ℕ :=
  match listFirstDescent? v with
  | none => List.range v.length
  | some i => swapListAt i v

private lemma parentList_eq_permToNatList {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    parentList (permToNatList n σ) =
      permToNatList n (σ * (TauCeti.permCoxeterSystem n).simple
        ((TauCeti.permCoxeterSystem n).firstRightDescent σ hσ)) := by
  rw [parentList, listFirstDescent?_eq_some hσ]
  dsimp only
  rw [swapListAt_permToNatList, TauCeti.permCoxeterSystem_simple]

private def delSeqNat (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs =>
    if x = a then [] :: delSeqNat a xs
    else match delSeqNat a xs with | [] => [[x]] | b :: bs => (x :: b) :: bs

private lemma delSeqNat_map {m : ℕ} (a : Fin m) :
    ∀ w : List (Fin m), delSeqNat a.val (w.map Fin.val) = (deletionSeq a w).map (List.map Fin.val)
  | [] => by simp [delSeqNat]
  | x :: xs => by
    by_cases hx : x = a
    · subst hx
      simp [delSeqNat, delSeqNat_map x xs]
    · have hval : x.val ≠ a.val := fun h ↦ hx (Fin.ext h)
      rw [List.map_cons, delSeqNat, ite_eq_right_iff.mpr fun h ↦ absurd h hval, delSeqNat_map a xs]
      rcases hds : deletionSeq a xs with _ | ⟨b, bs⟩
      · exact absurd hds (deletionSeq_ne_nil a xs)
      · simp [deletionSeq_cons_of_ne hx, hds]

private def listLexBool {β : Type*} [DecidableEq β] (r : β → β → Bool) :
    List β → List β → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => r x y || (decide (x = y) && listLexBool r xs ys)

private lemma listLexBool_map {β γ : Type*} [DecidableEq γ]
    {f : β → γ} (hf : Function.Injective f) {r : γ → γ → Bool} {R : β → β → Prop}
    (hr : ∀ x y : β, r (f x) (f y) = true ↔ R x y) :
    ∀ a b : List β, listLexBool r (a.map f) (b.map f) = true ↔ List.Lex R a b
  | [], [] => by simp [listLexBool]
  | [], _ :: _ => by simp [listLexBool]
  | _ :: _, [] => by simp [listLexBool]
  | x :: xs, y :: ys => by
    rw [List.map_cons, List.map_cons, listLexBool, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hr, hf.eq_iff, listLexBool_map hf hr xs ys]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact .rel h
      · exact .cons h
    · intro h; cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl, h⟩

private def delLTNat : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | k + 1, u, v =>
    let du := delSeqNat k u
    let dv := delSeqNat k v
    if du.length != dv.length then du.length < dv.length
    else listLexBool (delLTNat k) du dv

private lemma filter_lt_max_eq {m k : ℕ} (hk : k + 1 ≤ m) :
    let s : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ x.val < k + 1
    let a : Fin m := ⟨k, hk⟩
    s.Nonempty ∧ s.max' ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.lt_succ_self k⟩⟩ = a ∧
      s.erase a = Finset.univ.filter fun x : Fin m ↦ x.val < k := by
  intro s a
  have ha : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.lt_succ_self k⟩
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · refine (Finset.max'_eq_iff s ⟨a, ha⟩ a).mpr ⟨ha, fun x hx ↦ ?_⟩
    rw [Finset.mem_filter] at hx
    exact Nat.lt_succ_iff.mp hx.2
  · ext x
    simp only [s, a, Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega

private lemma delLTNat_eq_true_iff_ofSet {m : ℕ} :
    ∀ (k : ℕ), k ≤ m → ∀ (u v : List (Fin m)),
      delLTNat k (u.map Fin.val) (v.map Fin.val) = true ↔
        deletionLTOfSet (Finset.univ.filter fun x : Fin m ↦ x.val < k) u v
  | 0, _, u, v => by
    have hempty : (Finset.univ.filter fun x : Fin m ↦ x.val < 0) = ∅ := by ext x; simp
    rw [hempty]
    simp [delLTNat]
  | k + 1, hk, u, v => by
    obtain ⟨hs, hmax, herase⟩ := filter_lt_max_eq hk
    rw [delLTNat, deletionLTOfSet_iff_shortlex hs, hmax, herase,
      delSeqNat_map ⟨k, hk⟩ u, delSeqNat_map ⟨k, hk⟩ v, List.shortlex_def]
    simp only [List.length_map, bne_iff_ne, ne_eq]
    have hlex : listLexBool (delLTNat k)
        ((deletionSeq ⟨k, hk⟩ u).map (List.map Fin.val))
        ((deletionSeq ⟨k, hk⟩ v).map (List.map Fin.val)) = true ↔
        List.Lex (deletionLTOfSet (Finset.univ.filter fun x : Fin m ↦ x.val < k))
          (deletionSeq ⟨k, hk⟩ u) (deletionSeq ⟨k, hk⟩ v) :=
      listLexBool_map (List.map_injective_iff.mpr Fin.val_injective)
        (fun x y ↦ delLTNat_eq_true_iff_ofSet k (Nat.le_of_succ_le hk) x y) _ _
    by_cases hlen : (deletionSeq ⟨k, hk⟩ u).length = (deletionSeq ⟨k, hk⟩ v).length
    · simp only [hlen, not_true_eq_false, ↓reduceIte, hlex, lt_self_iff_false, true_and,
        false_or]
    · have hne : (¬(deletionSeq ⟨k, hk⟩ u).length = (deletionSeq ⟨k, hk⟩ v).length) = True :=
        eq_true hlen
      simp only [hne, ↓reduceIte, decide_eq_true_eq]
      exact ⟨fun hlt ↦ Or.inl hlt, fun h ↦ h.elim id fun h' ↦ absurd h'.1 hlen⟩

private lemma delLTNat_eq_true_iff_deletionLT {m : ℕ} (u v : List (Fin m)) :
    delLTNat m (u.map Fin.val) (v.map Fin.val) = true ↔ deletionLT u v := by
  have h := delLTNat_eq_true_iff_ofSet m le_rfl u v
  have huniv : (Finset.univ.filter fun x : Fin m ↦ x.val < m) = Finset.univ := by
    ext x; simp
  rwa [huniv, ← deletionLT_iff_ofSet] at h

private lemma isChain_pairwise_of_trans {α : Type*} {r : α → α → Prop}
    (htrans : ∀ ⦃a b c⦄, r a b → r b c → r a c) :
    ∀ {l : List α}, l.IsChain r → l.Pairwise r
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton r _
  | _ :: _ :: _, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_pairwise_of_trans htrans h.2
    rw [List.pairwise_cons]
    refine ⟨fun c hc ↦ ?_, ih⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact htrans h.1 ((List.pairwise_cons.mp ih).1 c hc)

private lemma permCoxeterSystem_table_check (n : ℕ)
    (rows : List (ℕ × List ℕ × List (Fin (n - 1))))
    (treePairs : List (ℕ × ℕ))
    (hlen : rows.length = Nat.factorial n)
    (hhead : ∀ h : 0 < rows.length, rows[0].2.2 = [])
    (hchain : (rows.map fun r ↦ r.2.2.map Fin.val).IsChain
      (fun u v ↦ delLTNat (n - 1) u v = true))
    (hrows : ∀ i : Fin rows.length,
      rows[i.val].1 = i.val + 1 ∧
      rlexList (wordPermList n (rows[i.val].2.2.map Fin.val)) = rows[i.val].2.2.map Fin.val ∧
      (wordPermList n (rows[i.val].2.2.reverse.map Fin.val)).map (· + 1) = rows[i.val].2.1)
    (htree_len : treePairs.length = rows.length - 1)
    (htree_rows : ∀ j : Fin treePairs.length,
      treePairs[j.val].2 = j.val + 2 ∧
      1 ≤ treePairs[j.val].1 ∧ treePairs[j.val].1 ≤ rows.length ∧
      parentList (wordPermList n (rows[j.val + 1]!.2.2.map Fin.val)) =
        wordPermList n (rows[treePairs[j.val].1 - 1]!.2.2.map Fin.val)) :
    let cs := TauCeti.permCoxeterSystem n
    let verts := rows.map fun r ↦ cs.wordProd r.2.2
    (∀ r ∈ rows,
      let w := cs.wordProd r.2.2
      algoLabel cs w = r.1 ∧
      deletionNormalForm cs w = r.2.2 ∧
      ((List.finRange n).map fun i ↦ (w⁻¹ i : ℕ) + 1) = r.2.1) ∧
    algoSpanningTree cs =
      (treePairs.map fun p ↦ s(verts[p.1 - 1]!, verts[p.2 - 1]!)).toFinset := by
  classical
  let cs := TauCeti.permCoxeterSystem n
  let verts := rows.map fun r ↦ cs.wordProd r.2.2
  have hverts_len : verts.length = rows.length := List.length_map _
  have hnf_row : ∀ i : Fin rows.length,
      deletionNormalForm cs verts[i.val] = rows[i.val].2.2 := by
    intro i
    have hr := (hrows i).2.1
    rw [← permToNatList_permWord, ← permWord_eq, rlexList_eq_invShortLexNormalForm] at hr
    dsimp only [verts]
    rw [List.getElem_map, deletionNormalForm_eq_invShortLexNormalForm]
    exact List.map_injective_iff.mpr Fin.val_injective hr
  have hchain_verts : verts.IsChain (coxDeletionLT cs) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi_rows : i + 1 < rows.length := by omega
    rw [List.isChain_iff_getElem] at hchain
    have hc := hchain i (by simpa using hi_rows)
    simp only [List.getElem_map] at hc
    rw [coxDeletionLT_iff, hnf_row ⟨i, by omega⟩, hnf_row ⟨i + 1, hi_rows⟩]
    exact (delLTNat_eq_true_iff_deletionLT _ _).mp hc
  have hpair_verts : verts.Pairwise (coxDeletionLT cs) :=
    isChain_pairwise_of_trans (r := coxDeletionLT cs)
      (fun _ _ _ h1 h2 ↦ coxDeletionLT_trans cs h1 h2) hchain_verts
  have hnodup_verts : verts.Nodup :=
    List.nodup_iff_pairwise_ne.mpr
      (List.Pairwise.imp (fun {a b} h ↦ ne_of_coxDeletionLT cs h) hpair_verts)
  have hcard_verts : verts.toFinset.card = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [List.toFinset_card_of_nodup hnodup_verts, hverts_len, hlen, Fintype.card_perm,
      Fintype.card_fin]
  have huniv_verts : verts.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_verts
  have hlabel_get : ∀ i : Fin rows.length, algoLabel cs verts[i.val] = i.val + 1 := by
    intro i
    rw [algoLabel_eq_rank cs]
    let S : Finset (Fin rows.length) := Finset.univ.filter fun j : Fin rows.length ↦ j < i
    have himg : S.image (fun j : Fin rows.length ↦ verts[j.val]) =
        Finset.univ.filter fun u : Equiv.Perm (Fin n) ↦ coxDeletionLT cs u verts[i.val] := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (List.pairwise_iff_getElem.mp hpair_verts) j.val i.val (by omega) (by omega) hj
      · intro hu
        have hu_mem : u ∈ verts := List.mem_toFinset.mp (huniv_verts ▸ Finset.mem_univ u)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu_mem
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot : i.val ≤ k) with heq | hlt
        · subst heq; exact coxDeletionLT_irrefl cs _ hu
        · exact coxDeletionLT_asymm cs
            ((List.pairwise_iff_getElem.mp hpair_verts) i.val k (by omega) hk hlt) hu
    have hcardS : S.card = i.val := by
      have hS_eq : S = Finset.Iio i := by ext j; simp [S]
      rw [hS_eq, Fin.card_Iio]
    rw [← himg, Finset.card_image_of_injective _ (fun a b hab ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup_verts).mp hab)), hcardS]
  have hpart1 : ∀ r ∈ rows,
      let w := cs.wordProd r.2.2
      algoLabel cs w = r.1 ∧
      deletionNormalForm cs w = r.2.2 ∧
      ((List.finRange n).map fun i ↦ (w⁻¹ i : ℕ) + 1) = r.2.1 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hlbl : algoLabel cs (cs.wordProd rows[i].2.2) = rows[i].1 := by
      have h1 := hlabel_get ⟨i, hi⟩
      have hrow1 := (hrows ⟨i, hi⟩).1
      dsimp only [verts] at h1; dsimp only at hrow1
      rw [List.getElem_map] at h1; rw [h1, hrow1]
    have hnf : deletionNormalForm cs (cs.wordProd rows[i].2.2) = rows[i].2.2 := by
      have h1 := hnf_row ⟨i, hi⟩
      dsimp only [verts] at h1; rwa [List.getElem_map] at h1
    have himg : ((List.finRange n).map fun j ↦
        (((cs.wordProd rows[i].2.2)⁻¹ j : ℕ) + 1)) = rows[i].2.1 := by
      rw [← cs.wordProd_reverse, permWord_eq]
      have h2 := (hrows ⟨i, hi⟩).2.2
      dsimp only at h2
      rw [← permToNatList_permWord, permToNatList, List.map_map] at h2
      exact h2
    exact ⟨hlbl, hnf, himg⟩
  have hpos_rows : 0 < rows.length := by rw [hlen]; exact Nat.factorial_pos n
  have hverts0 : verts[0]'(by omega) = 1 := by
    dsimp only [verts]
    rw [List.getElem_map, hhead hpos_rows, cs.wordProd_nil]
  have hpar_idx : ∀ (j : Fin treePairs.length) (hne : verts[j.val + 1]'(by omega) ≠ 1),
      s(verts[treePairs[j.val].1 - 1]!, verts[treePairs[j.val].2 - 1]!) =
        s(verts[j.val + 1]'(by omega) *
            cs.simple (cs.firstRightDescent (verts[j.val + 1]'(by omega)) hne),
          verts[j.val + 1]'(by omega)) := by
    intro j hne
    obtain ⟨hj2, hj1a, hj1b, hjpar⟩ := htree_rows j
    have hj_succ : j.val + 1 < rows.length := by omega
    have hj_par : treePairs[j.val].1 - 1 < rows.length := by omega
    rw [getElem!_pos rows (j.val + 1) hj_succ, getElem!_pos rows (treePairs[j.val].1 - 1) hj_par,
      ← permToNatList_permWord, ← permToNatList_permWord, ← permWord_eq, ← permWord_eq] at hjpar
    have hne' : cs.wordProd rows[j.val + 1].2.2 ≠ 1 := by simpa [verts] using hne
    rw [parentList_eq_permToNatList hne'] at hjpar
    have hjpar' := permToNatList_injective hjpar
    have hp1_lt : treePairs[j.val].1 - 1 < verts.length := by omega
    have hp2_lt : treePairs[j.val].2 - 1 < verts.length := by omega
    rw [getElem!_pos verts (treePairs[j.val].1 - 1) hp1_lt,
      getElem!_pos verts (treePairs[j.val].2 - 1) hp2_lt]
    have h1 : verts[treePairs[j.val].1 - 1] =
        verts[j.val + 1]'(by omega) *
          cs.simple (cs.firstRightDescent (verts[j.val + 1]'(by omega)) hne) := by
      dsimp only [verts]
      simp only [List.getElem_map]
      exact hjpar'.symm
    have h2 : verts[treePairs[j.val].2 - 1] = verts[j.val + 1]'(by omega) := by
      simp only [hj2, show j.val + 2 - 1 = j.val + 1 by omega]
    rw [h1, h2]
  refine ⟨hpart1, ?_⟩
  ext e
  rw [mem_algoSpanningTree_iff, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw_mem : w ∈ verts := List.mem_toFinset.mp (huniv_verts ▸ Finset.mem_univ w)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw_mem
    have hk_ne0 : k ≠ 0 := fun h0 ↦ hw (h0 ▸ hverts0)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne0
    let j : Fin treePairs.length := ⟨k - 1, by omega⟩
    have hk_eq : k = j.val + 1 := by dsimp only [j]; omega
    have hne' : verts[j.val + 1]'(by omega) ≠ 1 := by
      simp only [← hk_eq]; exact hw
    refine ⟨treePairs[j.val], List.getElem_mem j.isLt, ?_⟩
    simp only [hk_eq]
    exact hpar_idx j hne'
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hkne1 : verts[j + 1]'(by omega) ≠ 1 := by
      intro heq
      have h0 : (0 : ℕ) = j + 1 :=
        (List.Nodup.getElem_inj_iff hnodup_verts).mp (hverts0.trans heq.symm)
      omega
    exact ⟨verts[j + 1]'(by omega), hkne1, hpar_idx ⟨j, hj⟩ hkne1⟩

/-- **Example `Sym 3`** (`main.tex:522-557`, Table 2, `Images/sym3.png`, `sym3tree.png`):
verifies all 6 vertex labels, normal forms, right-action permutation images `(1)w, (2)w, (3)w`,
and all 5 spanning-tree edges `{1,2},{1,3},{3,4},{2,5},{5,6}`. -/
theorem example_algoLabel_sym3 :
    let cs := TauCeti.permCoxeterSystem 3
    let rows : List (ℕ × List ℕ × List (Fin 2)) :=
      [ (1, [1, 2, 3], []), (2, [2, 1, 3], [0]), (3, [1, 3, 2], [1]),
        (4, [2, 3, 1], [1, 0]), (5, [3, 1, 2], [0, 1]), (6, [3, 2, 1], [0, 1, 0]) ]
    let verts := rows.map fun r ↦ cs.wordProd r.2.2
    let treePairs : List (ℕ × ℕ) := [(1, 2), (1, 3), (3, 4), (2, 5), (5, 6)]
    (∀ r ∈ rows,
      let w := cs.wordProd r.2.2
      algoLabel cs w = r.1 ∧
      deletionNormalForm cs w = r.2.2 ∧
      ((List.finRange 3).map fun i ↦ (w⁻¹ i : ℕ) + 1) = r.2.1) ∧
    algoSpanningTree cs =
      (treePairs.map fun p ↦ s(verts[p.1 - 1]!, verts[p.2 - 1]!)).toFinset := by
  exact permCoxeterSystem_table_check 3 _ _
    rfl (fun _ ↦ rfl) (by decide) (by decide) rfl (by decide)

/-- **Example `Sym 4`** (`main.tex:559-628`, Table 3, `Images/sym4.png`, `sym4tree.png`):
verifies all 24 vertex labels, normal forms, right-action permutation images `(1)w,…,(4)w`,
and all 23 spanning-tree edges matching `Images/sym4tree.png`. -/
theorem example_algoLabel_sym4 :
    let cs := TauCeti.permCoxeterSystem 4
    let rows : List (ℕ × List ℕ × List (Fin 3)) :=
      [ (1,  [1, 2, 3, 4], []), (2,  [2, 1, 3, 4], [0]),
        (3,  [1, 3, 2, 4], [1]), (4,  [2, 3, 1, 4], [1, 0]),
        (5,  [3, 1, 2, 4], [0, 1]), (6,  [3, 2, 1, 4], [0, 1, 0]),
        (7,  [1, 2, 4, 3], [2]), (8,  [2, 1, 4, 3], [2, 0]),
        (9,  [1, 3, 4, 2], [2, 1]), (10, [2, 3, 4, 1], [2, 1, 0]),
        (11, [3, 1, 4, 2], [2, 0, 1]), (12, [3, 2, 4, 1], [2, 0, 1, 0]),
        (13, [1, 4, 2, 3], [1, 2]), (14, [2, 4, 1, 3], [1, 2, 0]),
        (15, [1, 4, 3, 2], [1, 2, 1]), (16, [2, 4, 3, 1], [1, 2, 1, 0]),
        (17, [3, 4, 1, 2], [1, 2, 0, 1]), (18, [3, 4, 2, 1], [1, 2, 0, 1, 0]),
        (19, [4, 1, 2, 3], [0, 1, 2]), (20, [4, 2, 1, 3], [0, 1, 2, 0]),
        (21, [4, 1, 3, 2], [0, 1, 2, 1]), (22, [4, 2, 3, 1], [0, 1, 2, 1, 0]),
        (23, [4, 3, 1, 2], [0, 1, 2, 0, 1]), (24, [4, 3, 2, 1], [0, 1, 2, 0, 1, 0]) ]
    let verts := rows.map fun r ↦ cs.wordProd r.2.2
    let treePairs : List (ℕ × ℕ) :=
      [ (1, 2), (1, 3), (3, 4), (2, 5), (5, 6), (1, 7), (7, 8), (7, 9),
        (9, 10), (8, 11), (11, 12), (3, 13), (13, 14), (13, 15), (15, 16),
        (14, 17), (17, 18), (5, 19), (19, 20), (19, 21), (21, 22), (20, 23),
        (23, 24) ]
    (∀ r ∈ rows,
      let w := cs.wordProd r.2.2
      algoLabel cs w = r.1 ∧
      deletionNormalForm cs w = r.2.2 ∧
      ((List.finRange 4).map fun i ↦ (w⁻¹ i : ℕ) + 1) = r.2.1) ∧
    algoSpanningTree cs =
      (treePairs.map fun p ↦ s(verts[p.1 - 1]!, verts[p.2 - 1]!)).toFinset := by
  exact permCoxeterSystem_table_check 4 _ _
    rfl (fun _ ↦ rfl) (by decide) (by decide) rfl (by decide)

end Examples

end Papers.arxiv_2407_07881
