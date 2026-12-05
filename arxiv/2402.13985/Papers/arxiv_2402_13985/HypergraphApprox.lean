module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.HypergraphSimCongest
public import Papers.arxiv_2402_13985.PrimalDualProtocol

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Theorem 3 (`theorem:threeInLOCAL`): `3`- and `(3 + ε)`-Approx for MTET in `LOCAL` & `CONGEST`

This module combines the distributed primal-dual MHVC protocol (`PrimalDualProtocol.lean`,
Claim 11) with the `LOCAL` and `CONGEST` hypergraph simulation compilers (`HypergraphSim.lean`,
`HypergraphSimCongest.lean`, Claim 9) on `reducedHypergraph G` (Observation 2) to prove all
variants of **Theorem 3** (`theorem:threeInLOCAL`, Section 4):

- `local_mtet_three_approx` & `local_weighted_mtet_three_approx`
- `local_mtet_three_plus_eps_approx` & `local_weighted_mtet_three_plus_eps_approx`
- `congest_mtet_three_approx` & `congest_weighted_mtet_three_approx`
- `congest_mtet_three_plus_eps_approx` & `congest_weighted_mtet_three_plus_eps_approx`
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### 3. Theorem 3 (`theorem:threeInLOCAL`): `3`- and `(3 + ε)`-Approx in `LOCAL` & `CONGEST` -/

section Theorem3

/-- Degree bound for `reducedHypergraph G`: every edge `{u, v}` belongs to at most `deg(u) ≤ Δ`
triangles of `G`. -/
private lemma reducedHypergraph_hasMaxDegLe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ) :
    (reducedHypergraph G).HasMaxDegLe Δ := by
  rw [FinHypergraph.hasMaxDegLe_iff]
  intro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    -- Every triangle containing `{u, v}` is uniquely determined by its third vertex `w ∈ N(u)`.
    let third : {t : Finset V // t ∈ G.cliqueFinset 3} → V := fun t =>
      if h : ((t.1.erase u).erase v).Nonempty then Classical.choose h else u
    have hinj : Set.InjOn third
        ((Finset.univ.filter fun t : {t : Finset V // t ∈ G.cliqueFinset 3} =>
          ⟨s(u, v), he⟩ ∈ (reducedHypergraph G).verts t) : Set _) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have hcov₁ : EdgeCoversTriangle s(u, v) t₁.1 :=
        mem_reducedHypergraph_verts_iff.mp (Finset.mem_filter.mp ht₁).2
      have hcov₂ : EdgeCoversTriangle s(u, v) t₂.1 :=
        mem_reducedHypergraph_verts_iff.mp (Finset.mem_filter.mp ht₂).2
      have hcl₁ := SimpleGraph.mem_cliqueFinset_iff.mp t₁.2
      have hcl₂ := SimpleGraph.mem_cliqueFinset_iff.mp t₂.2
      obtain ⟨hu₁, hv₁⟩ := edgeCoversTriangle_mk_iff.mp hcov₁
      obtain ⟨hu₂, hv₂⟩ := edgeCoversTriangle_mk_iff.mp hcov₂
      have hc₁ : ((t₁.1.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv₁⟩),
          Finset.card_erase_of_mem hu₁, hcl₁.2]
      have hc₂ : ((t₂.1.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv₂⟩),
          Finset.card_erase_of_mem hu₂, hcl₂.2]
      have hne₁ : ((t₁.1.erase u).erase v).Nonempty := Finset.card_pos.mp (by omega)
      have hne₂ : ((t₂.1.erase u).erase v).Nonempty := Finset.card_pos.mp (by omega)
      have hw₁ := Classical.choose_spec hne₁
      have hw₂ := Classical.choose_spec hne₂
      dsimp only [third] at hEq
      rw [dite_eq_left hne₁, dite_eq_left hne₂] at hEq
      have heq_er : (t₁.1.erase u).erase v = (t₂.1.erase u).erase v := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc₁
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc₂
        have hw1' : Classical.choose hne₁ = a := Finset.mem_singleton.mp (ha ▸ hw₁)
        have hw2' : Classical.choose hne₂ = b := Finset.mem_singleton.mp (hb ▸ hw₂)
        rw [ha, hb, ← hw1', ← hw2', hEq]
      apply Subtype.ext
      ext z
      by_cases hzu : z = u
      · subst hzu; exact ⟨fun _ => hu₂, fun _ => hu₁⟩
      · by_cases hzv : z = v
        · subst hzv; exact ⟨fun _ => hv₂, fun _ => hv₁⟩
        · have hz1 : z ∈ (t₁.1.erase u).erase v ↔ z ∈ t₁.1 := by simp [hzu, hzv]
          have hz2 : z ∈ (t₂.1.erase u).erase v ↔ z ∈ t₂.1 := by simp [hzu, hzv]
          rw [← hz1, ← hz2, heq_er]
    have hsub : (Finset.univ.filter fun t : {t : Finset V // t ∈ G.cliqueFinset 3} =>
          ⟨s(u, v), he⟩ ∈ (reducedHypergraph G).verts t).image third ⊆ G.neighborFinset u := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      have hcov : EdgeCoversTriangle s(u, v) t.1 :=
        mem_reducedHypergraph_verts_iff.mp (Finset.mem_filter.mp ht).2
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp t.2
      obtain ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp hcov
      have hc : ((t.1.erase u).erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv⟩),
          Finset.card_erase_of_mem hu, hcl.2]
      have hne : ((t.1.erase u).erase v).Nonempty := Finset.card_pos.mp (by omega)
      dsimp only [third]
      rw [dite_eq_left hne]
      have hspec := Classical.choose_spec hne
      have hwu : Classical.choose hne ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hspec).2).1
      have hwt : Classical.choose hne ∈ t.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hspec).2).2
      exact (G.mem_neighborFinset u _).mpr (hcl.1 hu hwt hwu.symm)
    rw [FinHypergraph.deg_eq_card, ← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (hdeg u)

private lemma reducedHypergraph_edge_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ} {id : V → ℕ}
    (hid : Function.Injective id) (hid_lt : ∀ v, id v < 2 ^ b) :
    Fintype.card {e : Sym2 V // e ∈ G.edgeFinset} ≤ 2 ^ (2 * b) := by
  have hcardV : Fintype.card V ≤ 2 ^ b := by
    let f : V → Fin (2 ^ b) := fun x => ⟨id x, hid_lt x⟩
    have hf : Function.Injective f := fun x y h => hid (congrArg Fin.val h)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hsym : Fintype.card (Sym2 V) ≤ (Fintype.card V) ^ 2 := by
    rw [Sym2.card, Nat.choose_two_right]
    have hn : (Fintype.card V + 1) * Fintype.card V / 2 ≤ Fintype.card V * Fintype.card V := by
      cases hV : Fintype.card V with
      | zero => simp
      | succ m => exact Nat.div_le_of_le_mul (by nlinarith)
    simpa [sq] using hn
  rw [Fintype.card_coe]
  calc G.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
    _ ≤ (Fintype.card V) ^ 2 := hsym
    _ ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left hcardV 2
    _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]

private lemma reducedHypergraph_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (reducedHypergraph G).HasRankLe 3 ∧
    (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, ((reducedHypergraph G).verts t).Nonempty) := by
  have hunif := FinHypergraph.isUniform_iff.mp (reducedHypergraph_isUniform G)
  refine ⟨FinHypergraph.hasRankLe_iff.mpr fun t => le_of_eq (hunif t), fun t => ?_⟩
  exact Finset.card_pos.mp (by rw [hunif t]; omega)

private lemma natWeight_map_subtype {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → ℕ)
    (C : Finset {e : Sym2 V // e ∈ G.edgeFinset}) :
    (∑ e ∈ C.map (Function.Embedding.subtype _), w e) = ∑ e ∈ C, w e.1 := by
  rw [Finset.sum_map]
  rfl

private lemma realWeight_map_subtype {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (C : Finset {e : Sym2 V // e ∈ G.edgeFinset}) :
    (∑ e ∈ C.map (Function.Embedding.subtype _), w e) =
      FinHypergraph.coverWeight (fun e : {e : Sym2 V // e ∈ G.edgeFinset} => w e.1) C := by
  rw [Finset.sum_map, FinHypergraph.coverWeight_eq_sum]
  rfl

private lemma lift_tet_to_reducedHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {OPT : Finset (Sym2 V)}
    (hOPT : IsTriangleEdgeTransversal G OPT) :
    ∃ C : Finset {e : Sym2 V // e ∈ G.edgeFinset},
      (reducedHypergraph G).IsVertexCover C ∧ C.map (Function.Embedding.subtype _) = OPT := by
  let C : Finset {e : Sym2 V // e ∈ G.edgeFinset} := Finset.univ.filter fun e => e.1 ∈ OPT
  have hmap : C.map (Function.Embedding.subtype _) = OPT := by
    ext e
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, C, Finset.mem_filter,
      Finset.mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(isTriangleEdgeTransversal_iff_finset.mp hOPT).1 h, h⟩⟩
  exact ⟨C, (reducedHypergraph_isVertexCover_iff G C).mpr (hmap ▸ hOPT), hmap⟩

/-- **Theorem 3 (weighted `3`-approximation in `LOCAL`)** (`theorem:threeInLOCAL`, Section 4):
For any identifier bit-width `b ≥ 1` (`id v < 2 ^ b`, `n ≤ 2 ^ b`) and integer weight bound
`W ≥ 1`, there is a deterministic `LOCAL` protocol running in
`T ≤ 386 * b + 192 * Nat.clog 2 (W + 1) + 779` (`O(log(n W))`, or `O(log n)` for `poly(n)`
weights) rounds that computes a `3`-approximation to weighted MTET. -/
theorem local_weighted_mtet_three_approx.{u}
    (b W : ℕ) (hW : 1 ≤ W) :
    ∃ (State Msg : Type) (P : LocalProtocol ℕ (ℕ → ℝ) State Msg (ℕ → Bool)) (T : ℕ),
      T ≤ 386 * b + 192 * Nat.clog 2 (W + 1) + 779 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b)
        (w : Sym2 V → ℕ) (_hw1 : ∀ e ∈ G.edgeFinset, 1 ≤ w e)
        (_hwW : ∀ e ∈ G.edgeFinset, w e ≤ W)
        (inp : V → ℕ → ℝ) (_hinp : ∀ u v, G.Adj u v → inp u (id v) = (w s(u, v) : ℝ)),
        let S := selectedEdges G id (P.run G id inp T)
        IsTriangleEdgeTransversal G S ∧
        ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
          (∑ e ∈ S, w e) ≤ 3 * (∑ e ∈ OPT, w e) := by
  set N := 2 ^ (2 * b)
  set Δ := 2 ^ b
  set ε := (1 : ℝ) / (2 * ((N * W + 1 : ℕ) : ℝ))
  set δ := ε / (((3 : ℕ) : ℝ) + ε)
  set B_H := pdMsgBits W δ
  set R := 2 + 4 * pdMaxIters 3 Δ δ 2
  obtain ⟨U, hR_le, hU⟩ := claim11_f_approx (Sym2 ℕ) (Finset ℕ) 3 Δ N W (by omega) hW
  have hT_le : R + 1 ≤ 386 * b + 192 * Nat.clog 2 (W + 1) + 779 := by
    have hclogΔ : Nat.clog 2 (max Δ 1) = b := by
      have h1 : 1 ≤ Δ := Nat.one_le_pow _ _ (by omega)
      rw [max_eq_left h1]; exact Nat.clog_pow _ _ (by omega)
    have harg_le : 2 * 3 * (N * W + 1) + 2 ≤ 2 ^ (2 * b + Nat.clog 2 (W + 1) + 4) := by
      have hW_le : W + 1 ≤ 2 ^ Nat.clog 2 (W + 1) := Nat.le_pow_clog (by omega) (W + 1)
      have hN_ge : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
      have h1 : N * W + 1 ≤ N * (W + 1) := by nlinarith
      have h2 : 2 * 3 * (N * W + 1) + 2 ≤ 16 * (N * (W + 1)) := by nlinarith
      have h3 : 16 * (N * (W + 1)) ≤ 16 * (2 ^ (2 * b) * 2 ^ Nat.clog 2 (W + 1)) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left N hW_le)
      have h4 : 16 * (2 ^ (2 * b) * 2 ^ Nat.clog 2 (W + 1)) =
          2 ^ (2 * b + Nat.clog 2 (W + 1) + 4) := by
        rw [pow_add, pow_add]; ring
      omega
    have hclog2 : Nat.clog 2 (2 * 3 * (N * W + 1) + 2) ≤ 2 * b + Nat.clog 2 (W + 1) + 4 :=
      Nat.clog_le_of_le_pow harg_le
    rw [hclogΔ] at hR_le
    change 2 + 4 * pdMaxIters 3 Δ δ 2 + 1 ≤ _
    dsimp only [δ, ε]
    omega
  refine ⟨SimLocalState ℝ (PDVState (Finset ℕ)) (PDEState (Sym2 ℕ)) (BitVec B_H),
    SimLocalMsg (BitVec B_H), simLocal U, R + 1, hT_le, ?_⟩
  intro V _ _ G _ id hid hid_lt w hw1 hwW inp hinp
  have hdegG : ∀ v : V, (G.neighborFinset v).card ≤ Δ := fun v => by
    have hcardV : Fintype.card V ≤ 2 ^ b := by
      let f : V → Fin (2 ^ b) := fun x => ⟨id x, hid_lt x⟩
      have hf : Function.Injective f := fun x y h => hid (congrArg Fin.val h)
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    exact (Finset.card_le_univ _).trans hcardV
  obtain ⟨hrank, hne⟩ := reducedHypergraph_props G
  have hdegH := reducedHypergraph_hasMaxDegLe hdegG
  have hcardH := reducedHypergraph_edge_card_le G hid hid_lt
  obtain ⟨hcov, happrox⟩ := hU (reducedHypergraph G) hcardH hrank hdegH hne
    (edgeIdOf id) (edgeIdOf_injective hid) (triIdOf id) (triIdOf_injective hid)
    (fun e => w e.1) (fun e => hw1 e.1 e.2) (fun e => hwW e.1 e.2)
  dsimp only
  rw [simLocal_selectedEdges U G hid (vInp := fun e => (w e.1 : ℝ)) (fun u v huv => hinp u v huv) R]
  refine ⟨(reducedHypergraph_isVertexCover_iff G _).mp hcov, fun OPT hOPT => ?_⟩
  obtain ⟨C_opt, hC_opt, hmap_opt⟩ := lift_tet_to_reducedHypergraph hOPT
  rw [natWeight_map_subtype, ← hmap_opt, natWeight_map_subtype]
  exact happrox C_opt hC_opt

/-- Specialize a weighted `LOCAL`/`CONGEST` protocol with input `ℕ → ℝ` to constant unit weights
`1`, yielding an unweighted protocol with `Unit` local input. -/
private def unitWeightProtocol {State Msg Out : Type*}
    (Pw : LocalProtocol ℕ (ℕ → ℝ) State Msg Out) : LocalProtocol ℕ Unit State Msg Out where
  init uId _ nbs := Pw.init uId (fun _ => 1) nbs
  send := Pw.send
  recv := Pw.recv
  output := Pw.output

private lemma unitWeightProtocol_run {V State Msg Out : Type*} [Fintype V]
    (Pw : LocalProtocol ℕ (ℕ → ℝ) State Msg Out) (G : SimpleGraph V) (id : V → ℕ) (T : ℕ) :
    (unitWeightProtocol Pw).run G id (fun _ => ()) T = Pw.run G id (fun _ _ => 1) T := by
  funext v
  exact congrArg Pw.output
    (LocalProtocol.state_eq_of_eq_transitions (unitWeightProtocol Pw) Pw G id
      (fun _ => ()) (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) T v)

/-- **Theorem 3 (unweighted `3`-approximation in `LOCAL`)** (`theorem:threeInLOCAL`, Section 4):
For any identifier bit-width `b ≥ 1`, there is a deterministic `LOCAL` protocol running in
`T ≤ 386 * b + 971` (`O(log n)`) rounds that computes a `3`-approximation to unweighted MTET. -/
theorem local_mtet_three_approx.{u}
    (b : ℕ) :
    ∃ (State Msg : Type) (P : LocalProtocol ℕ Unit State Msg (ℕ → Bool)) (T : ℕ),
      T ≤ 386 * b + 971 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b),
        let S := selectedEdges G id (P.run G id (fun _ => ()) T)
        IsTriangleEdgeTransversal G S ∧ S.card ≤ 3 * mtetNum G := by
  obtain ⟨State, Msg, Pw, T, hT_le, hPw⟩ := local_weighted_mtet_three_approx.{u} b 1 le_rfl
  have hT_b : T ≤ 386 * b + 971 := by
    have hlog : Nat.clog 2 (1 + 1) = 1 := by decide
    omega
  refine ⟨State, Msg, unitWeightProtocol Pw, T, hT_b, ?_⟩
  intro V _ _ G _ id hid hid_lt
  dsimp only
  rw [unitWeightProtocol_run Pw G id T]
  obtain ⟨hTET, happrox⟩ := hPw G id hid hid_lt (fun _ => 1) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => 1) (fun _ _ _ => by norm_num)
  refine ⟨hTET, ?_⟩
  obtain ⟨OPT, hOPT_min, hOPT_card⟩ := exists_isMinTriangleEdgeTransversal G
  simpa [hOPT_card] using happrox OPT hOPT_min.isTET

/-- **Theorem 3 (weighted `(3 + ε)`-approximation in `LOCAL`)** (`theorem:threeInLOCAL`, Section 4):
For `b ≥ 2` (`id v < 2 ^ b`), maximum degree bound `Δ ≥ 4` (in particular `Δ = 2 ^ b`), weight
bound `W ≥ 1`, and `ε > 0` with `2 ^ (-c * (⌈log₂ Δ⌉)^{0.99}) ≤ ε` (`c ≥ 1`), there is a
deterministic `LOCAL` protocol running in `O(c * ⌈log₂ Δ⌉ / log ⌈log₂ Δ⌉)` (`O(log n / log log n)`)
rounds that computes a `(3 + ε)`-approximation to weighted MTET. -/
theorem local_weighted_mtet_three_plus_eps_approx.{u}
    (Δ W : ℕ) (hΔ : 4 ≤ Δ) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε)
    (hε_ge : (2 : ℝ) ^ (-c * ((Nat.clog 2 Δ : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ ε) :
    ∃ (State Msg : Type) (P : LocalProtocol ℕ (ℕ → ℝ) State Msg (ℕ → Bool)) (T : ℕ),
      (T : ℝ) ≤ 120009 * (c + 5) * ((Nat.clog 2 Δ : ℝ) / Real.log (Nat.clog 2 Δ : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
        (id : V → ℕ) (_hid : Function.Injective id)
        (w : Sym2 V → ℝ) (_hw1 : ∀ e ∈ G.edgeFinset, 1 ≤ w e)
        (_hwW : ∀ e ∈ G.edgeFinset, w e ≤ W)
        (inp : V → ℕ → ℝ) (_hinp : ∀ u v, G.Adj u v → inp u (id v) = w s(u, v)),
        let S := selectedEdges G id (P.run G id inp T)
        IsTriangleEdgeTransversal G S ∧
        ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
          (∑ e ∈ S, w e) ≤ (3 + ε) * (∑ e ∈ OPT, w e) := by
  obtain ⟨U, hR_le, hU⟩ :=
    claim11_f_plus_eps_approx (Sym2 ℕ) (Finset ℕ) 3 Δ W (by omega) hΔ hc hε hε_ge
  set L := Nat.clog 2 Δ
  set q := max 2 (Nat.log 2 L / 200)
  set δ := ε / ((3 : ℝ) + ε)
  set B_H := pdMsgBits W δ
  set R := 2 + 4 * pdMaxIters 3 Δ δ q
  have hT_le : ((R + 1 : ℕ) : ℝ) ≤ 120009 * (c + 5) * ((L : ℝ) / Real.log (L : ℝ)) := by
    have hlog4 : Nat.clog 2 (3 + 1) = 2 := by decide
    rw [hlog4] at hR_le
    have hL_ge2 : 2 ≤ L := by
      by_contra hle; push Not at hle
      have h3 : Δ ≤ 2 ^ 1 :=
        (Nat.le_pow_clog (by omega) Δ).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have h1_le : (1 : ℝ) ≤ (L : ℝ) / Real.log (L : ℝ) :=
      (one_le_div hlogL_pos).mpr ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hR_eq : R = 2 + 4 * pdMaxIters 3 Δ (ε / ((3 : ℕ) + ε)) q := by
      dsimp only [R, δ]; push_cast; rfl
    have h12 : (1 : ℝ) ≤ (c + 5) * ((L : ℝ) / Real.log (L : ℝ)) := by nlinarith
    rw [hR_eq]; push_cast at hR_le ⊢
    linarith
  refine ⟨SimLocalState ℝ (PDVState (Finset ℕ)) (PDEState (Sym2 ℕ)) (BitVec B_H),
    SimLocalMsg (BitVec B_H), simLocal U, R + 1, hT_le, ?_⟩
  intro V _ _ G _ hdeg id hid w hw1 hwW inp hinp
  obtain ⟨hrank, hne⟩ := reducedHypergraph_props G
  have hdegH := reducedHypergraph_hasMaxDegLe hdeg
  obtain ⟨hcov, happrox⟩ := hU (reducedHypergraph G) hrank hdegH hne
    (edgeIdOf id) (edgeIdOf_injective hid) (triIdOf id) (triIdOf_injective hid)
    (fun e => w e.1) (fun e => hw1 e.1 e.2) (fun e => hwW e.1 e.2)
  have hR_eq : R = 2 + 4 * pdMaxIters 3 Δ (ε / ((3 : ℕ) + ε)) q := by
    dsimp only [R, δ]; push_cast; rfl
  dsimp only
  rw [simLocal_selectedEdges U G hid (vInp := fun e => w e.1) (fun u v huv => hinp u v huv) R,
    hR_eq]
  refine ⟨(reducedHypergraph_isVertexCover_iff G _).mp hcov, fun OPT hOPT => ?_⟩
  obtain ⟨C_opt, hC_opt, hmap_opt⟩ := lift_tet_to_reducedHypergraph hOPT
  rw [realWeight_map_subtype, ← hmap_opt, realWeight_map_subtype]
  have h1 := happrox C_opt hC_opt
  simpa using h1

/-- **Theorem 3 (unweighted `(3 + ε)`-approximation in `LOCAL`)** (`theorem:threeInLOCAL`,
Section 4): for `b ≥ 2` (`n ≤ 2 ^ b`) and `2 ^ (-c * b^{0.99}) ≤ ε` (`c ≥ 1`), computes a
`(3 + ε)`-approximation to unweighted MTET in `O(c * b / log b) = O(log n / log log n)` `LOCAL`
rounds. -/
theorem local_mtet_three_plus_eps_approx.{u}
    (b : ℕ) (hb : 2 ≤ b) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε)
    (hε_ge : (2 : ℝ) ^ (-c * (b : ℝ) ^ (99 / 100 : ℝ)) ≤ ε) :
    ∃ (State Msg : Type) (P : LocalProtocol ℕ Unit State Msg (ℕ → Bool)) (T : ℕ),
      (T : ℝ) ≤ 120009 * (c + 5) * ((b : ℝ) / Real.log (b : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b),
        let S := selectedEdges G id (P.run G id (fun _ => ()) T)
        IsTriangleEdgeTransversal G S ∧ (S.card : ℝ) ≤ (3 + ε) * (mtetNum G : ℝ) := by
  have hΔ : 4 ≤ 2 ^ b := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  have hclog : Nat.clog 2 (2 ^ b) = b := Nat.clog_pow _ _ (by omega)
  have hε_ge' : (2 : ℝ) ^ (-c * ((Nat.clog 2 (2 ^ b) : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ ε := by
    rwa [hclog]
  obtain ⟨State, Msg, Pw, T, hT_le, hPw⟩ :=
    local_weighted_mtet_three_plus_eps_approx.{u} (2 ^ b) 1 hΔ hc hε hε_ge'
  rw [hclog] at hT_le
  refine ⟨State, Msg, unitWeightProtocol Pw, T, hT_le, ?_⟩
  intro V _ _ G _ id hid hid_lt
  have hdegG : ∀ v : V, (G.neighborFinset v).card ≤ 2 ^ b := fun v => by
    let f : V → Fin (2 ^ b) := fun x => ⟨id x, hid_lt x⟩
    have hf : Function.Injective f := fun x y h => hid (congrArg Fin.val h)
    exact (Finset.card_le_univ _).trans
      (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf)
  dsimp only
  rw [unitWeightProtocol_run Pw G id T]
  obtain ⟨hTET, happrox⟩ := hPw G hdegG id hid (fun _ => 1) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) (fun _ _ => 1) (fun _ _ _ => rfl)
  refine ⟨hTET, ?_⟩
  obtain ⟨OPT, hOPT_min, hOPT_card⟩ := exists_isMinTriangleEdgeTransversal G
  simpa [hOPT_card] using happrox OPT hOPT_min.isTET

/-- **Theorem 3 (weighted `3`-approximation in `CONGEST`)** (`theorem:threeInLOCAL`, Section 4):
For identifier bit-width `b ≥ 1`, maximum degree bound `Δ`, and integer weight bound `W ≥ 1`, there
is a deterministic `CONGEST` protocol with `B = max (b + 1) (pdMsgBits W δ)` (`O(log n)` for
`W ≤ poly(n)`) bit messages running in `T ≤ (386 * b + 192 * Nat.clog 2 (W + 1) + 779) * Δ`
(`O(Δ log(n W))`) rounds that computes a `3`-approximation to weighted MTET. -/
theorem congest_weighted_mtet_three_approx.{u}
    (b Δ W : ℕ) (hb : 1 ≤ b) (hΔ_le : Δ ≤ 2 ^ b) (hW : 1 ≤ W) :
    ∃ (State : Type) (B : ℕ) (P : CongestProtocol ℕ (ℕ → ℝ) State (ℕ → Bool) B) (T : ℕ),
      B ≤ b + Nat.clog 2 (2 * b + Nat.clog 2 (W + 1) + 5) + 4 ∧
      T ≤ (386 * b + 192 * Nat.clog 2 (W + 1) + 779) * Δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b)
        (w : Sym2 V → ℕ) (_hw1 : ∀ e ∈ G.edgeFinset, 1 ≤ w e)
        (_hwW : ∀ e ∈ G.edgeFinset, w e ≤ W)
        (inp : V → ℕ → ℝ) (_hinp : ∀ u v, G.Adj u v → inp u (id v) = (w s(u, v) : ℝ)),
        let S := selectedEdges G id (P.run G id inp T)
        IsTriangleEdgeTransversal G S ∧
        ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
          (∑ e ∈ S, w e) ≤ 3 * (∑ e ∈ OPT, w e) := by
  set N := 2 ^ (2 * b)
  set ε := (1 : ℝ) / (2 * ((N * W + 1 : ℕ) : ℝ))
  set δ := ε / (((3 : ℕ) : ℝ) + ε)
  set B_H := pdMsgBits W δ
  set B := max (b + 1) B_H
  set R := 2 + 4 * pdMaxIters 3 Δ δ 2
  obtain ⟨U, hR_le, hU⟩ := claim11_f_approx (Sym2 ℕ) (Finset ℕ) 3 Δ N W (by omega) hW
  have harg_le : 2 * 3 * (N * W + 1) + 2 ≤ 2 ^ (2 * b + Nat.clog 2 (W + 1) + 4) := by
    have hW_le : W + 1 ≤ 2 ^ Nat.clog 2 (W + 1) := Nat.le_pow_clog (by omega) (W + 1)
    have hN_ge : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    have h1 : N * W + 1 ≤ N * (W + 1) := by nlinarith
    have h2 : 2 * 3 * (N * W + 1) + 2 ≤ 16 * (N * (W + 1)) := by nlinarith
    have h3 : 16 * (N * (W + 1)) ≤ 16 * (2 ^ (2 * b) * 2 ^ Nat.clog 2 (W + 1)) :=
      Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left N hW_le)
    have h4 : 16 * (2 ^ (2 * b) * 2 ^ Nat.clog 2 (W + 1)) =
        2 ^ (2 * b + Nat.clog 2 (W + 1) + 4) := by rw [pow_add, pow_add]; ring
    omega
  have hLδ_le : Nat.clog 2 (Nat.ceil (1 / δ)) ≤ 2 * b + Nat.clog 2 (W + 1) + 4 := by
    have hinv : 1 / δ = (3 : ℝ) * (2 * ((N * W + 1 : ℕ) : ℝ)) + 1 := by
      dsimp only [δ, ε]
      push_cast
      have hpos : (0 : ℝ) < (N * W + 1 : ℕ) := by positivity
      field_simp [ne_of_gt hpos]
    have hceil : Nat.ceil (1 / δ) ≤ 2 * 3 * (N * W + 1) + 2 := by
      rw [Nat.ceil_le, hinv]; push_cast; linarith
    exact (Nat.clog_mono_right 2 hceil).trans (Nat.clog_le_of_le_pow harg_le)
  have hB_bound : B ≤ b + Nat.clog 2 (2 * b + Nat.clog 2 (W + 1) + 5) + 4 := by
    have hlogW : Nat.log 2 W ≤ Nat.clog 2 (W + 1) :=
      (Nat.log_mono_right (Nat.le_succ W)).trans (Nat.log_le_clog 2 (W + 1))
    have hmax_le : max (Nat.log 2 W) (4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3) + 1 ≤
        4 * (2 * b + Nat.clog 2 (W + 1) + 5) := by omega
    have hBH_le : B_H ≤ Nat.clog 2 (2 * b + Nat.clog 2 (W + 1) + 5) + 2 := by
      have h1 : B_H ≤ Nat.clog 2 (4 * (2 * b + Nat.clog 2 (W + 1) + 5)) :=
        Nat.clog_mono_right 2 hmax_le
      have h2 : 4 * (2 * b + Nat.clog 2 (W + 1) + 5) ≤
          2 ^ (Nat.clog 2 (2 * b + Nat.clog 2 (W + 1) + 5) + 2) := by
        rw [pow_add]
        have := Nat.le_pow_clog (by omega : 1 < 2) (2 * b + Nat.clog 2 (W + 1) + 5)
        nlinarith
      exact h1.trans (Nat.clog_le_of_le_pow h2)
    dsimp only [B]; omega
  have hT_le : (R + 1) * Δ ≤ (386 * b + 192 * Nat.clog 2 (W + 1) + 779) * Δ := by
    apply Nat.mul_le_mul_right Δ
    have hclogΔ : Nat.clog 2 (max Δ 1) ≤ b := by
      have h1 : max Δ 1 ≤ 2 ^ b := max_le hΔ_le (Nat.one_le_pow _ _ (by omega))
      exact Nat.clog_le_of_le_pow h1
    have hclog2 : Nat.clog 2 (2 * 3 * (N * W + 1) + 2) ≤ 2 * b + Nat.clog 2 (W + 1) + 4 :=
      Nat.clog_le_of_le_pow harg_le
    change 2 + 4 * pdMaxIters 3 Δ δ 2 + 1 ≤ _
    dsimp only [δ, ε]
    omega
  refine ⟨SimCongestState ℝ (PDVState (Finset ℕ)) (PDEState (Sym2 ℕ)) B_H, B,
    simCongest Δ B_H B U, (R + 1) * Δ, hB_bound, hT_le, ?_⟩
  intro V _ _ G _ hdeg id hid hid_lt w hw1 hwW inp hinp
  obtain ⟨hrank, hne⟩ := reducedHypergraph_props G
  have hdegH := reducedHypergraph_hasMaxDegLe hdeg
  have hcardH := reducedHypergraph_edge_card_le G hid hid_lt
  obtain ⟨hcov, happrox⟩ := hU (reducedHypergraph G) hcardH hrank hdegH hne
    (edgeIdOf id) (edgeIdOf_injective hid) (triIdOf id) (triIdOf_injective hid)
    (fun e => w e.1) (fun e => hw1 e.1 e.2) (fun e => hwW e.1 e.2)
  dsimp only
  rw [simCongest_selectedEdges (b := b) (le_max_left _ _) (le_max_right _ _) U G hdeg hid hid_lt
    (vInp := fun e => (w e.1 : ℝ)) (fun u v huv => hinp u v huv) R]
  refine ⟨(reducedHypergraph_isVertexCover_iff G _).mp hcov, fun OPT hOPT => ?_⟩
  obtain ⟨C_opt, hC_opt, hmap_opt⟩ := lift_tet_to_reducedHypergraph hOPT
  rw [natWeight_map_subtype, ← hmap_opt, natWeight_map_subtype]
  exact happrox C_opt hC_opt

/-- **Theorem 3 (unweighted `3`-approximation in `CONGEST`)** (`theorem:threeInLOCAL`, Section 4):
For identifier bit-width `b ≥ 1` and maximum degree `Δ ≤ 2 ^ b`, computes a `3`-approximation to
unweighted MTET in `T ≤ (386 * b + 971) * Δ` (`O(Δ log n)`) `CONGEST` rounds using
`B ≤ 2 * b + 10` (`O(log n)`) bit messages. -/
theorem congest_mtet_three_approx.{u}
    (b Δ : ℕ) (hb : 1 ≤ b) (hΔ_le : Δ ≤ 2 ^ b) :
    ∃ (State : Type) (B : ℕ) (P : CongestProtocol ℕ Unit State (ℕ → Bool) B) (T : ℕ),
      B ≤ 2 * b + 10 ∧
      T ≤ (386 * b + 971) * Δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b),
        let S := selectedEdges G id (P.run G id (fun _ => ()) T)
        IsTriangleEdgeTransversal G S ∧ S.card ≤ 3 * mtetNum G := by
  obtain ⟨State, B, Pw, T, hB_le, hT_le, hPw⟩ :=
    congest_weighted_mtet_three_approx.{u} b Δ 1 hb hΔ_le le_rfl
  have hlog2 : Nat.clog 2 (1 + 1) = 1 := by decide
  have hB_b : B ≤ 2 * b + 10 := by
    rw [hlog2] at hB_le
    have hcl : Nat.clog 2 (2 * b + 1 + 5) ≤ b + 6 := by
      apply Nat.clog_le_of_le_pow
      have h1 : b < 2 ^ b := Nat.lt_two_pow_self
      have h2 : 2 ^ (b + 6) = 64 * 2 ^ b := by rw [pow_add]; ring
      omega
    omega
  have hT_b : T ≤ (386 * b + 971) * Δ := by
    rw [hlog2] at hT_le
    exact hT_le
  refine ⟨State, B, unitWeightProtocol Pw, T, hB_b, hT_b, ?_⟩
  intro V _ _ G _ hdeg id hid hid_lt
  dsimp only
  rw [unitWeightProtocol_run Pw G id T]
  obtain ⟨hTET, happrox⟩ := hPw G hdeg id hid hid_lt (fun _ => 1) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => 1) (fun _ _ _ => by norm_num)
  refine ⟨hTET, ?_⟩
  obtain ⟨OPT, hOPT_min, hOPT_card⟩ := exists_isMinTriangleEdgeTransversal G
  simpa [hOPT_card] using happrox OPT hOPT_min.isTET

/-- **Theorem 3 (weighted `(3 + ε)`-approximation in `CONGEST`)** (`theorem:threeInLOCAL`,
Section 4): for `b ≥ 2`, `4 ≤ Δ ≤ 2 ^ b`, weight bound `W ≥ 1`, and
`2 ^ (-c * (⌈log₂ Δ⌉)^{0.99}) ≤ ε`
(`c ≥ 1`), computes a `(3 + ε)`-approximation to weighted MTET in
`O(Δ * c * ⌈log₂ Δ⌉ / log ⌈log₂ Δ⌉)` `CONGEST` rounds using `O(b + log log W + log c)`-bit
messages. -/
theorem congest_weighted_mtet_three_plus_eps_approx.{u}
    (b Δ W : ℕ) (hΔ : 4 ≤ Δ) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε)
    (hε_ge : (2 : ℝ) ^ (-c * ((Nat.clog 2 Δ : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ ε) :
    ∃ (State : Type) (B : ℕ) (P : CongestProtocol ℕ (ℕ → ℝ) State (ℕ → Bool) B) (T : ℕ),
      B ≤ max (b + 1) (pdMsgBits W (ε / (3 + ε))) ∧
      (T : ℝ) ≤ 120009 * (c + 5) * ((Nat.clog 2 Δ : ℝ) / Real.log (Nat.clog 2 Δ : ℝ)) * (Δ : ℝ) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b)
        (w : Sym2 V → ℝ) (_hw1 : ∀ e ∈ G.edgeFinset, 1 ≤ w e)
        (_hwW : ∀ e ∈ G.edgeFinset, w e ≤ W)
        (inp : V → ℕ → ℝ) (_hinp : ∀ u v, G.Adj u v → inp u (id v) = w s(u, v)),
        let S := selectedEdges G id (P.run G id inp T)
        IsTriangleEdgeTransversal G S ∧
        ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
          (∑ e ∈ S, w e) ≤ (3 + ε) * (∑ e ∈ OPT, w e) := by
  set L := Nat.clog 2 Δ
  set q := max 2 (Nat.log 2 L / 200)
  set δ := ε / (((3 : ℕ) : ℝ) + ε)
  set B_H := pdMsgBits W δ
  set B := max (b + 1) B_H
  set R := 2 + 4 * pdMaxIters 3 Δ δ q
  obtain ⟨U, hR_le, hU⟩ :=
    claim11_f_plus_eps_approx (Sym2 ℕ) (Finset ℕ) 3 Δ W (by omega) hΔ hc hε hε_ge
  have hB_le : B ≤ max (b + 1) (pdMsgBits W (ε / (3 + ε))) := by
    dsimp only [B, B_H, δ]; push_cast; exact le_rfl
  have hT_le : (((R + 1) * Δ : ℕ) : ℝ) ≤
      120009 * (c + 5) * ((L : ℝ) / Real.log (L : ℝ)) * (Δ : ℝ) := by
    have hlog4 : Nat.clog 2 (3 + 1) = 2 := by decide
    rw [hlog4] at hR_le
    have hL_ge2 : 2 ≤ L := by
      by_contra hle; push Not at hle
      have h3 : Δ ≤ 2 ^ 1 :=
        (Nat.le_pow_clog (by omega) Δ).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have h1_le : (1 : ℝ) ≤ (L : ℝ) / Real.log (L : ℝ) :=
      (one_le_div hlogL_pos).mpr ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have h12 : (1 : ℝ) ≤ (c + 5) * ((L : ℝ) / Real.log (L : ℝ)) := by nlinarith
    have hR1 : (R : ℝ) + 1 ≤ 120009 * (c + 5) * ((L : ℝ) / Real.log (L : ℝ)) := by
      change ((2 + 4 * pdMaxIters 3 Δ δ q : ℕ) : ℝ) + 1 ≤ _
      dsimp only [δ]
      push_cast at hR_le ⊢; linarith
    push_cast
    exact mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg Δ)
  refine ⟨SimCongestState ℝ (PDVState (Finset ℕ)) (PDEState (Sym2 ℕ)) B_H, B,
    simCongest Δ B_H B U, (R + 1) * Δ, hB_le, hT_le, ?_⟩
  intro V _ _ G _ hdeg id hid hid_lt w hw1 hwW inp hinp
  obtain ⟨hrank, hne⟩ := reducedHypergraph_props G
  have hdegH := reducedHypergraph_hasMaxDegLe hdeg
  obtain ⟨hcov, happrox⟩ := hU (reducedHypergraph G) hrank hdegH hne
    (edgeIdOf id) (edgeIdOf_injective hid) (triIdOf id) (triIdOf_injective hid)
    (fun e => w e.1) (fun e => hw1 e.1 e.2) (fun e => hwW e.1 e.2)
  dsimp only
  rw [simCongest_selectedEdges (b := b) (le_max_left _ _) (le_max_right _ _) U G hdeg hid hid_lt
    (vInp := fun e => w e.1) (fun u v huv => hinp u v huv) R]
  refine ⟨(reducedHypergraph_isVertexCover_iff G _).mp hcov, fun OPT hOPT => ?_⟩
  obtain ⟨C_opt, hC_opt, hmap_opt⟩ := lift_tet_to_reducedHypergraph hOPT
  rw [realWeight_map_subtype, ← hmap_opt, realWeight_map_subtype]
  have h1 := happrox C_opt hC_opt
  simpa [R, δ, q, L] using h1

/-- **Theorem 3 (unweighted `(3 + ε)`-approximation in `CONGEST`)** (`theorem:threeInLOCAL`,
Section 4): for `b ≥ 2`, `4 ≤ Δ ≤ 2 ^ b`, and `2 ^ (-c * (⌈log₂ Δ⌉)^{0.99}) ≤ ε` (`c ≥ 1`),
computes a `(3 + ε)`-approximation to unweighted MTET in `O(Δ * c * log Δ / log log Δ)`
(`O(Δ log n / log log n)`) `CONGEST` rounds using `O(b + log c)`-bit (`O(log n)`-bit) messages. -/
theorem congest_mtet_three_plus_eps_approx.{u}
    (b Δ : ℕ) (hΔ : 4 ≤ Δ) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε)
    (hε_ge : (2 : ℝ) ^ (-c * ((Nat.clog 2 Δ : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ ε) :
    ∃ (State : Type) (B : ℕ) (P : CongestProtocol ℕ Unit State (ℕ → Bool) B) (T : ℕ),
      B ≤ max (b + 1) (pdMsgBits 1 (ε / (3 + ε))) ∧
      (T : ℝ) ≤ 120009 * (c + 5) * ((Nat.clog 2 Δ : ℝ) / Real.log (Nat.clog 2 Δ : ℝ)) * (Δ : ℝ) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b),
        let S := selectedEdges G id (P.run G id (fun _ => ()) T)
        IsTriangleEdgeTransversal G S ∧ (S.card : ℝ) ≤ (3 + ε) * (mtetNum G : ℝ) := by
  obtain ⟨State, B, Pw, T, hB_le, hT_le, hPw⟩ :=
    congest_weighted_mtet_three_plus_eps_approx.{u} b Δ 1 hΔ hc hε hε_ge
  refine ⟨State, B, unitWeightProtocol Pw, T, hB_le, hT_le, ?_⟩
  intro V _ _ G _ hdeg id hid hid_lt
  dsimp only
  rw [unitWeightProtocol_run Pw G id T]
  obtain ⟨hTET, happrox⟩ := hPw G hdeg id hid hid_lt (fun _ => 1) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) (fun _ _ => 1) (fun _ _ _ => rfl)
  refine ⟨hTET, ?_⟩
  obtain ⟨OPT, hOPT_min, hOPT_card⟩ := exists_isMinTriangleEdgeTransversal G
  simpa [hOPT_card] using happrox OPT hOPT_min.isTET

end Theorem3

end Papers.arxiv_2402_13985
