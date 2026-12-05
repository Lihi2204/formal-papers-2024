module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasong Liu and Huazhong Lü,
   "The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of
   the balanced shuffle-cube", arXiv:2409.14015 (v1), https://arxiv.org/abs/2409.14015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity
public import Papers.arxiv_2409_14015.Defs

/-!
# Base Quotient Graphs, Vertex-Transitivity, and Base Cases for Shuffle-Cubes

This module establishes vertex-transitivity, Hamiltonian connectedness, and edge-prescribed
Hamiltonian cycles for the 4-bit base quotient graphs `ssqBaseGraph` and
`bsqBaseGraph`, vertex-transitivity of the $n$-dimensional simplified and balanced
shuffle-cubes $SSQ_n$ and $BSQ_n$ (`n % 4 = 2`), and the $n = 2$ base cases of vertex-bipancyclicity
and edge-prescribed Hamiltonian cycles for $BSQ_2$, following Sections 2–4 of Yasong Liu and
Huazhong Lü, *The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity
of the balanced shuffle-cube* (`arXiv:2409.14015v1`, 2024), proved under standard Lean axioms.

## Main declarations

* Hamiltonian connectedness predicate: `IsHamiltonianConnected`,
  `isHamiltonianConnected_def`, `isHamiltonianConnected_iff`,
  `iso_isHamiltonianConnected_iff`,
  `isVertexTransitive_isHamiltonianConnected_iff_at`.
* Base graph $SSQ$ properties: `ssqBaseGraph_isVertexTransitive`,
  `ssqBaseGraph_isHamiltonianConnected`,
  `exists_fin_equiv_ssqBaseGraph_of_adj`.
* Base graph $BSQ$ properties: `bsqBaseGraph_isVertexTransitive`,
  `exists_fin_equiv_bsqBaseGraph_of_adj`.
* Vertex-transitivity of $SSQ_n$ and $BSQ_n$:
  `simplifiedShuffleCube_isVertexTransitive`,
  `balancedShuffleCube_isVertexTransitive`.
* Base cases ($n = 2$) for $BSQ_2$:
  `balancedShuffleCube_two_isVertexBipancyclic`,
  `balancedShuffleCube_two_every_edge_in_hamiltonianCycle`.

## Source correspondence

* Section 1 & Section 2: `IsHamiltonianConnected`,
  `ssqBaseGraph_isHamiltonianConnected`.
* Section 2, Lemma 1 ($SSQ_n$ vertex-transitivity for $n \ge 2$ with $n \equiv 2 \pmod{4}$):
  `ssqBaseGraph_isVertexTransitive`,
  `simplifiedShuffleCube_isVertexTransitive`.
* Section 2, Lemma 3 ($BSQ_n$ vertex-transitivity for $n \ge 2$ with $n \equiv 2 \pmod{4}$):
  `bsqBaseGraph_isVertexTransitive`,
  `balancedShuffleCube_isVertexTransitive`.
* Section 3, base-graph ingredients for Hamiltonian connectedness and $16$-cycle stitching:
  `ssqBaseGraph_isHamiltonianConnected`,
  `exists_fin_equiv_ssqBaseGraph_of_adj`.
* Section 4, base-graph $16$-cycle stitching and $n = 2$ base cases (`\label{BHC}`, Theorem 10):
  `exists_fin_equiv_bsqBaseGraph_of_adj`,
  `balancedShuffleCube_two_isVertexBipancyclic`,
  `balancedShuffleCube_two_every_edge_in_hamiltonianCycle`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2409_14015

open SimpleGraph

section HamiltonianConnectedDef

/-- A simple graph `G` on `V` is *Hamiltonian-connected* if every pair of distinct vertices
`u ≠ v` is joined by a Hamiltonian walk `p : G.Walk u v`. -/
@[expose] def IsHamiltonianConnected {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian

/-- Definitional expansion of `IsHamiltonianConnected`. -/
theorem isHamiltonianConnected_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsHamiltonianConnected G = ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian := rfl

/-- Logical characterization of `IsHamiltonianConnected`. -/
@[simp, grind =]
theorem isHamiltonianConnected_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsHamiltonianConnected G ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian :=
  Iff.rfl

private theorem isHamiltonianConnected_of_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsHamiltonianConnected G) :
    IsHamiltonianConnected H := by
  intro u v huv
  obtain ⟨p, hp⟩ := hG (e.symm.injective.ne huv)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v),
    Walk.isHamiltonian_copy.mpr (hp.map e.bijective)⟩

/-- Graph isomorphisms preserve `IsHamiltonianConnected`. -/
theorem iso_isHamiltonianConnected_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsHamiltonianConnected G ↔ IsHamiltonianConnected H :=
  ⟨isHamiltonianConnected_of_iso e, isHamiltonianConnected_of_iso e.symm⟩

/-- For a vertex-transitive graph, `IsHamiltonianConnected` reduces to Hamiltonian paths starting
at a single base vertex `u₀`. -/
theorem isVertexTransitive_isHamiltonianConnected_iff_at {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (u₀ : V) :
    IsHamiltonianConnected G ↔ ∀ v : V, u₀ ≠ v → ∃ p : G.Walk u₀ v, p.IsHamiltonian := by
  refine ⟨fun h v huv ↦ h huv, fun h u v huv ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (isVertexTransitive_iff.mp hvt) u₀ u
  have hne : u₀ ≠ φ.symm v := fun heq ↦ huv (by rw [← hφ, heq, φ.apply_symm_apply])
  obtain ⟨p, hp⟩ := h (φ.symm v) hne
  exact ⟨(p.map φ.toHom).copy hφ (φ.apply_symm_apply v),
    Walk.isHamiltonian_copy.mpr (hp.map φ.bijective)⟩

end HamiltonianConnectedDef

section Helpers

private lemma isVertexTransitive_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsVertexTransitive) : G.IsVertexTransitive := by
  rw [isVertexTransitive_iff] at hH ⊢
  intro u v
  obtain ⟨ψ, hψ⟩ := hH (e u) (e v)
  exact ⟨(e.trans ψ).trans e.symm, by simp [hψ]⟩

private lemma nat_mod_four_eq_two_rec {P : ∀ n : ℕ, n % 4 = 2 → Prop}
    (h2 : P 2 (by decide))
    (hstep : ∀ n (hn : n % 4 = 2), P n hn → P (n + 4) (by omega)) :
    ∀ n (hn : n % 4 = 2), P n hn := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h2n : n = 2
    · subst h2n; exact h2
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hm : m % 4 = 2 := by omega
      exact hstep m hm (ih m (by omega) hm)

private noncomputable def finEquivOfCycleList {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (L : List V) (hcyc : G.isCycleList L = true) (hlen : L.length = n)
    (hcard : Fintype.card V = n) : Fin n ≃ V :=
  let hnd : L.Nodup := ((isCycleList_eq_true_iff L).mp hcyc).2.1
  let f : Fin n → V := fun i ↦ L[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hij' : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij')
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  Equiv.ofBijective f hbij

private lemma finEquivOfCycleList_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (L : List V) (hcyc : G.isCycleList L = true) (hlen : L.length = n)
    (hcard : Fintype.card V = n) (i : Fin n) :
    finEquivOfCycleList L hcyc hlen hcard i = L[i.val]'(by omega) := rfl

private lemma finEquivOfCycleList_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (L : List V) (hcyc : G.isCycleList L = true) (hlen : L.length = n)
    (hcard : Fintype.card V = n) (i : Fin n) :
    G.Adj (finEquivOfCycleList L hcyc hlen hcard i)
      (finEquivOfCycleList L hcyc hlen hcard (finCyclicSucc i)) := by
  obtain ⟨_, _, hchain, hne, hlast⟩ := (isCycleList_eq_true_iff L).mp hcyc
  simp only [finEquivOfCycleList_apply]
  by_cases hlt : i.val + 1 < n
  · have hval : (finCyclicSucc i).val = i.val + 1 := by
      simp [val_finCyclicSucc, Nat.mod_eq_of_lt hlt]
    have h1 := List.isChain_iff_getElem.mp hchain i.val (by omega)
    convert h1 using 2
  · have hi : i.val = L.length - 1 := by omega
    have hval : (finCyclicSucc i).val = 0 := by
      simp [val_finCyclicSucc, show i.val + 1 = n by omega]
    have hgetLast : L[i.val]'(by omega) = L.getLast hne := by
      simp [List.getLast_eq_getElem, hi]
    have hhead : L[(finCyclicSucc i).val]'(by omega) = L.head hne := by
      rw [List.head_eq_getElem_zero]
      congr 1
    rw [hgetLast, hhead]
    exact hlast

private lemma exists_fin_equiv_of_cycleList_trans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} [NeZero n]
    (φ : G ≃g G) {p q u₀ v₀ : V} (hp : φ p = u₀) (hq : φ q = v₀)
    (L : List V) (hcyc : G.isCycleList L = true) (hlen : L.length = n)
    (hcard : Fintype.card V = n) (h0 : L.head? = some u₀) (h1 : L[1]? = some v₀) :
    ∃ g : Fin n ≃ V, g 0 = p ∧ g 1 = q ∧ ∀ i : Fin n, G.Adj (g i) (g (finCyclicSucc i)) := by
  have h3 : 3 ≤ L.length := ((isCycleList_eq_true_iff L).mp hcyc).1
  let g₀ := finEquivOfCycleList L hcyc hlen hcard
  refine ⟨g₀.trans φ.symm.toEquiv, ?_, ?_, ?_⟩
  · have hg0 : g₀ 0 = u₀ := by
      rw [finEquivOfCycleList_apply]
      have h0' : L[0]? = some u₀ := by rwa [← List.head?_eq_getElem?]
      exact (List.getElem?_eq_some_iff.mp h0').2
    simp [hg0, ← hp]
  · have hn3 : 3 ≤ n := hlen ▸ h3
    have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hg1 : g₀ 1 = v₀ := by
      rw [finEquivOfCycleList_apply]
      have h1' := (List.getElem?_eq_some_iff.mp h1).2
      simp only [h1val]
      exact h1'
    simp [hg1, ← hq]
  · intro i
    exact φ.symm.map_adj_iff.mpr (finEquivOfCycleList_adj L hcyc hlen hcard i)

end Helpers

/-! ### Base quotient graph `ssqBaseGraph` -/

section SSQBaseGraph

private def ssq0000 : SSQBlock := ⟨bits4 false false false false, rfl⟩
private def ssq0001 : SSQBlock := ⟨bits4 false false false true, rfl⟩
private def ssq0010 : SSQBlock := ⟨bits4 false false true false, rfl⟩
private def ssq0011 : SSQBlock := ⟨bits4 false false true true, rfl⟩
private def ssq1100 : SSQBlock := ⟨bits4 true true false false, rfl⟩
private def ssq1101 : SSQBlock := ⟨bits4 true true false true, rfl⟩
private def ssq1110 : SSQBlock := ⟨bits4 true true true false, rfl⟩
private def ssq1111 : SSQBlock := ⟨bits4 true true true true, rfl⟩

/-- `ssqBaseGraph` is vertex-transitive via coordinatewise `xor` translations. -/
theorem ssqBaseGraph_isVertexTransitive : ssqBaseGraph.IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro u v
  let d : Fin 4 → Bool := fun i ↦ xor (u.1 i) (v.1 i)
  have hd32 : d 3 = d 2 := by dsimp [d]; rw [u.2, v.2]
  let f : SSQBlock → SSQBlock := fun x ↦ ⟨fun i ↦ xor (x.1 i) (d i), by
    dsimp only; rw [x.2, hd32]⟩
  have hf_inv : ∀ x : SSQBlock, f (f x) = x := fun x ↦ Subtype.ext <| funext fun i ↦ by
    dsimp [f]; cases x.1 i <;> cases d i <;> rfl
  refine ⟨⟨⟨f, f, hf_inv, hf_inv⟩, fun {x y} ↦ ?_⟩, ?_⟩
  · simp only [Equiv.coe_fn_mk, ssqBaseGraph_adj]
    have hxor : (fun i ↦ xor ((f x).1 i) ((f y).1 i)) = (fun i ↦ xor (x.1 i) (y.1 i)) :=
      funext fun i ↦ by dsimp [f]; cases x.1 i <;> cases y.1 i <;> cases d i <;> rfl
    rw [hxor]
  · exact Subtype.ext <| funext fun i ↦ by
      dsimp [f, d]; cases u.1 i <;> cases v.1 i <;> rfl

/-- `ssqBaseGraph` is Hamiltonian-connected. -/
theorem ssqBaseGraph_isHamiltonianConnected : IsHamiltonianConnected ssqBaseGraph := by
  rw [isVertexTransitive_isHamiltonianConnected_iff_at ssqBaseGraph_isVertexTransitive ssq0000]
  intro v hne
  have hv_cases :
      v = ssq0000 ∨ v = ssq0001 ∨ v = ssq0010 ∨ v = ssq0011 ∨
      v = ssq1100 ∨ v = ssq1101 ∨ v = ssq1110 ∨ v = ssq1111 := by
    have hall : ∀ x : SSQBlock,
        x = ssq0000 ∨ x = ssq0001 ∨ x = ssq0010 ∨ x = ssq0011 ∨
        x = ssq1100 ∨ x = ssq1101 ∨ x = ssq1110 ∨ x = ssq1111 := by decide
    exact hall v
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq0001
        [ssq0000, ssq1111, ssq1110, ssq1101, ssq1100, ssq0011, ssq0010, ssq0001] = true)
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq0010
        [ssq0000, ssq1111, ssq1110, ssq1101, ssq1100, ssq0011, ssq0001, ssq0010] = true)
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq0011
        [ssq0000, ssq1111, ssq1100, ssq1101, ssq1110, ssq0001, ssq0010, ssq0011] = true)
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq1100
        [ssq0000, ssq0010, ssq0011, ssq0001, ssq1110, ssq1111, ssq1101, ssq1100] = true)
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq1101
        [ssq0000, ssq0001, ssq0010, ssq0011, ssq1100, ssq1110, ssq1111, ssq1101] = true)
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq1110
        [ssq0000, ssq0001, ssq0010, ssq0011, ssq1100, ssq1101, ssq1111, ssq1110] = true)
  · exact exists_isHamiltonian_of_isHamPathList (by
      decide : ssqBaseGraph.isHamPathList ssq0000 ssq1111
        [ssq0000, ssq0001, ssq0010, ssq0011, ssq1100, ssq1101, ssq1110, ssq1111] = true)

/-- Any adjacent pair `(p, q)` in `ssqBaseGraph` extends to a Hamiltonian cycle
ordering `g : Fin 8 ≃ SSQBlock` with `g 0 = p` and `g 1 = q`. -/
theorem exists_fin_equiv_ssqBaseGraph_of_adj {p q : SSQBlock} (hpq : ssqBaseGraph.Adj p q) :
    ∃ g : Fin 8 ≃ SSQBlock,
      g 0 = p ∧ g 1 = q ∧ ∀ i : Fin 8, ssqBaseGraph.Adj (g i) (g (finCyclicSucc i)) := by
  obtain ⟨φ, hφ⟩ := (isVertexTransitive_iff.mp ssqBaseGraph_isVertexTransitive) p ssq0000
  have hadj : ssqBaseGraph.Adj ssq0000 (φ q) := hφ ▸ φ.map_adj_iff.mpr hpq
  have hnbr : φ q = ssq0001 ∨ φ q = ssq0010 ∨ φ q = ssq0011 ∨ φ q = ssq1111 := by
    have hall : ∀ x : SSQBlock, ssqBaseGraph.Adj ssq0000 x →
        x = ssq0001 ∨ x = ssq0010 ∨ x = ssq0011 ∨ x = ssq1111 := by decide
    exact hall (φ q) hadj
  rcases hnbr with hq | hq | hq | hq
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [ssq0000, ssq0001, ssq0010, ssq0011, ssq1100, ssq1101, ssq1110, ssq1111]
      (by decide) rfl card_ssqBlock rfl rfl
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [ssq0000, ssq0010, ssq0001, ssq0011, ssq1100, ssq1101, ssq1110, ssq1111]
      (by decide) rfl card_ssqBlock rfl rfl
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [ssq0000, ssq0011, ssq0001, ssq0010, ssq1101, ssq1100, ssq1110, ssq1111]
      (by decide) rfl card_ssqBlock rfl rfl
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [ssq0000, ssq1111, ssq1110, ssq1101, ssq1100, ssq0011, ssq0010, ssq0001]
      (by decide) rfl card_ssqBlock rfl rfl

end SSQBaseGraph

/-! ### Base quotient graph `bsqBaseGraph` -/

section BSQBaseGraph

private def bsqTwoBitsEquiv : (Bool × Bool) ≃ ZMod 4 where
  toFun x := bsqTwoBitsVal x.1 x.2
  invFun z := (decide (2 ≤ z.val), decide (z.val % 2 = 1))
  left_inv x := by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

private lemma bsqTwoBitsEquiv_symm_val (a b : Bool) :
    bsqTwoBitsEquiv.symm (bsqTwoBitsVal a b) = (a, b) :=
  bsqTwoBitsEquiv.left_inv (a, b)

private def bsqProdEquiv : (Fin 4 → Bool) ≃ ZMod 4 × ZMod 4 where
  toFun p := (bsqTwoBitsVal (p 3) (p 2), bsqTwoBitsVal (p 1) (p 0))
  invFun ab := bits4
    (bsqTwoBitsEquiv.symm ab.1).1 (bsqTwoBitsEquiv.symm ab.1).2
    (bsqTwoBitsEquiv.symm ab.2).1 (bsqTwoBitsEquiv.symm ab.2).2
  left_inv p := by
    funext i
    dsimp only
    rw [bsqTwoBitsEquiv_symm_val (p 3) (p 2), bsqTwoBitsEquiv_symm_val (p 1) (p 0)]
    fin_cases i <;> rfl
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl

private lemma zmodVal_mod_two_bsqTwoBitsVal (a b : Bool) :
    (bsqTwoBitsVal a b).val % 2 = if b then 1 else 0 := by
  cases a <;> cases b <;> rfl

private lemma bsqProdEquiv_fst (p : Fin 4 → Bool) :
    (bsqProdEquiv p).1 = bsqTwoBitsVal (p 3) (p 2) := rfl

private lemma bsqProdEquiv_snd (p : Fin 4 → Bool) :
    (bsqProdEquiv p).2 = bsqTwoBitsVal (p 1) (p 0) := rfl

private lemma bsqBaseGraph_adj_iff_prodEquiv (p q : Fin 4 → Bool) :
    bsqBaseGraph.Adj p q ↔
      (bsqProdEquiv p).1.val % 2 ≠ (bsqProdEquiv q).1.val % 2 ∧
      ((bsqProdEquiv q).1 = (bsqProdEquiv p).1 + 1 ∨
       (bsqProdEquiv q).1 = (bsqProdEquiv p).1 - 1) ∧
      ((bsqProdEquiv q).2 = (bsqProdEquiv p).2 +
         (if (bsqProdEquiv p).1.val % 2 = 0 then (1 : ZMod 4) else -1) ∨
       (bsqProdEquiv q).2 = (bsqProdEquiv p).2) := by
  simp only [bsqBaseGraph_adj, bsqProdEquiv_fst, bsqProdEquiv_snd,
    zmodVal_mod_two_bsqTwoBitsVal (p 3) (p 2),
    zmodVal_mod_two_bsqTwoBitsVal (q 3) (q 2)]
  cases p 2 <;> cases q 2 <;> simp

private def bsqTranslateEquiv (sa sb : ZMod 4) : (ZMod 4 × ZMod 4) ≃ (ZMod 4 × ZMod 4) where
  toFun ab := (ab.1 + sa, (if sa.val % 2 = 0 then ab.2 else -ab.2) + sb)
  invFun ab := (ab.1 - sa, if sa.val % 2 = 0 then ab.2 - sb else -(ab.2 - sb))
  left_inv ab := by
    rcases ab with ⟨a, b⟩
    dsimp only
    split_ifs <;> refine Prod.ext ?_ ?_ <;> ring
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    dsimp only
    split_ifs <;> refine Prod.ext ?_ ?_ <;> ring

private lemma bsqTranslateEquiv_adj_iff (sa sb a b c d : ZMod 4) :
    let t := bsqTranslateEquiv sa sb
    ((t (a, b)).1.val % 2 ≠ (t (c, d)).1.val % 2 ∧
      ((t (c, d)).1 = (t (a, b)).1 + 1 ∨ (t (c, d)).1 = (t (a, b)).1 - 1) ∧
      ((t (c, d)).2 = (t (a, b)).2 +
         (if (t (a, b)).1.val % 2 = 0 then (1 : ZMod 4) else -1) ∨
       (t (c, d)).2 = (t (a, b)).2)) ↔
    (a.val % 2 ≠ c.val % 2 ∧
      (c = a + 1 ∨ c = a - 1) ∧
      (d = b + (if a.val % 2 = 0 then (1 : ZMod 4) else -1) ∨ d = b)) := by
  dsimp only [bsqTranslateEquiv, Equiv.coe_fn_mk]
  have ha_mod : (a + sa).val % 2 = (a.val + sa.val) % 2 := by rw [ZMod.val_add]; omega
  have hc_mod : (c + sa).val % 2 = (c.val + sa.val) % 2 := by rw [ZMod.val_add]; omega
  have hparity : (a + sa).val % 2 ≠ (c + sa).val % 2 ↔ a.val % 2 ≠ c.val % 2 := by
    rw [ha_mod, hc_mod]; omega
  have hplus : c + sa = a + sa + 1 ↔ c = a + 1 := by
    rw [show a + sa + 1 = a + 1 + sa by ring, add_right_cancel_iff]
  have hminus : c + sa = a + sa - 1 ↔ c = a - 1 := by
    rw [show a + sa - 1 = a - 1 + sa by ring, add_right_cancel_iff]
  refine and_congr hparity (and_congr (or_congr hplus hminus) ?_)
  by_cases hsa : sa.val % 2 = 0
  · have ha_eq : (a + sa).val % 2 = a.val % 2 := by rw [ha_mod]; omega
    simp only [hsa, ↓reduceIte, ha_eq]
    have hstep1 : d + sb = b + sb + (if a.val % 2 = 0 then (1 : ZMod 4) else -1) ↔
        d = b + (if a.val % 2 = 0 then (1 : ZMod 4) else -1) := by
      rw [add_right_comm, add_right_cancel_iff]
    exact or_congr hstep1 add_right_cancel_iff
  · have ha_flip : (a + sa).val % 2 = 0 ↔ a.val % 2 ≠ 0 := by rw [ha_mod]; omega
    have hsign : (if (a + sa).val % 2 = 0 then (1 : ZMod 4) else -1) =
        -(if a.val % 2 = 0 then (1 : ZMod 4) else -1) := by
      by_cases ha0 : a.val % 2 = 0
      · have ha' : (a + sa).val % 2 ≠ 0 := by omega
        simp [ha0, ha']
      · have ha' : (a + sa).val % 2 = 0 := ha_flip.mpr ha0
        simp [ha0, ha']
    simp only [hsa, ↓reduceIte, hsign]
    have hstep1 : -d + sb = -b + sb + -(if a.val % 2 = 0 then (1 : ZMod 4) else -1) ↔
        d = b + (if a.val % 2 = 0 then (1 : ZMod 4) else -1) := by
      rw [show -b + sb + -(if a.val % 2 = 0 then (1 : ZMod 4) else -1) =
        -(b + (if a.val % 2 = 0 then (1 : ZMod 4) else -1)) + sb by ring,
        add_right_cancel_iff, neg_inj]
    have hstep2 : -d + sb = -b + sb ↔ d = b := by
      rw [add_right_cancel_iff, neg_inj]
    exact or_congr hstep1 hstep2

private def bsqTranslate (sa sb : ZMod 4) : bsqBaseGraph ≃g bsqBaseGraph where
  toEquiv := (bsqProdEquiv.trans (bsqTranslateEquiv sa sb)).trans bsqProdEquiv.symm
  map_rel_iff' {p q} := by
    rw [bsqBaseGraph_adj_iff_prodEquiv, bsqBaseGraph_adj_iff_prodEquiv]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact bsqTranslateEquiv_adj_iff sa sb
      (bsqProdEquiv p).1 (bsqProdEquiv p).2 (bsqProdEquiv q).1 (bsqProdEquiv q).2

private lemma bsqTranslate_zero (sa sb : ZMod 4) :
    bsqTranslate sa sb (bsqProdEquiv.symm (0, 0)) = bsqProdEquiv.symm (sa, sb) := by
  dsimp only [bsqTranslate, RelIso.coe_fn_mk, Equiv.trans_apply]
  rw [bsqProdEquiv.apply_symm_apply]
  congr 1
  dsimp only [bsqTranslateEquiv, Equiv.coe_fn_mk]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp

/-- `bsqBaseGraph` is vertex-transitive via `ZMod 4 × ZMod 4` parity-twisted
translations. -/
theorem bsqBaseGraph_isVertexTransitive : bsqBaseGraph.IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro u v
  let φ₁ := bsqTranslate (bsqProdEquiv u).1 (bsqProdEquiv u).2
  let φ₂ := bsqTranslate (bsqProdEquiv v).1 (bsqProdEquiv v).2
  refine ⟨φ₁.symm.trans φ₂, ?_⟩
  have h1 : φ₁ (bsqProdEquiv.symm (0, 0)) = u := by
    simpa [φ₁] using bsqTranslate_zero (bsqProdEquiv u).1 (bsqProdEquiv u).2
  have h2 : φ₂ (bsqProdEquiv.symm (0, 0)) = v := by
    simpa [φ₂] using bsqTranslate_zero (bsqProdEquiv v).1 (bsqProdEquiv v).2
  have h1' : φ₁.symm u = bsqProdEquiv.symm (0, 0) := φ₁.symm_apply_eq.mpr h1.symm
  change φ₂ (φ₁.symm u) = v
  rw [h1', h2]

private def bsq0000 : Fin 4 → Bool := bits4 false false false false
private def bsq0001 : Fin 4 → Bool := bits4 false false false true
private def bsq0010 : Fin 4 → Bool := bits4 false false true false
private def bsq0011 : Fin 4 → Bool := bits4 false false true true
private def bsq0100 : Fin 4 → Bool := bits4 false true false false
private def bsq0101 : Fin 4 → Bool := bits4 false true false true
private def bsq0110 : Fin 4 → Bool := bits4 false true true false
private def bsq0111 : Fin 4 → Bool := bits4 false true true true
private def bsq1000 : Fin 4 → Bool := bits4 true false false false
private def bsq1001 : Fin 4 → Bool := bits4 true false false true
private def bsq1010 : Fin 4 → Bool := bits4 true false true false
private def bsq1011 : Fin 4 → Bool := bits4 true false true true
private def bsq1100 : Fin 4 → Bool := bits4 true true false false
private def bsq1101 : Fin 4 → Bool := bits4 true true false true
private def bsq1110 : Fin 4 → Bool := bits4 true true true false
private def bsq1111 : Fin 4 → Bool := bits4 true true true true

/-- Any adjacent pair `(p, q)` in `bsqBaseGraph` extends to a Hamiltonian cycle
ordering `g : Fin 16 ≃ (Fin 4 → Bool)` with `g 0 = p` and `g 1 = q`. -/
theorem exists_fin_equiv_bsqBaseGraph_of_adj {p q : Fin 4 → Bool} (hpq : bsqBaseGraph.Adj p q) :
    ∃ g : Fin 16 ≃ (Fin 4 → Bool),
      g 0 = p ∧ g 1 = q ∧ ∀ i : Fin 16, bsqBaseGraph.Adj (g i) (g (finCyclicSucc i)) := by
  obtain ⟨φ, hφ⟩ := (isVertexTransitive_iff.mp bsqBaseGraph_isVertexTransitive) p bsq0000
  have hadj : bsqBaseGraph.Adj bsq0000 (φ q) := hφ ▸ φ.map_adj_iff.mpr hpq
  have hnbr : φ q = bsq0100 ∨ φ q = bsq0101 ∨ φ q = bsq1100 ∨ φ q = bsq1101 := by
    have hall : ∀ x : Fin 4 → Bool, bsqBaseGraph.Adj bsq0000 x →
        x = bsq0100 ∨ x = bsq0101 ∨ x = bsq1100 ∨ x = bsq1101 := by decide
    exact hall (φ q) hadj
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by simp
  rcases hnbr with hq | hq | hq | hq
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [bsq0000, bsq0100, bsq1000, bsq1100, bsq0011, bsq0111, bsq1011, bsq1111,
       bsq0010, bsq0110, bsq1010, bsq1110, bsq0001, bsq0101, bsq1001, bsq1101]
      (by decide) rfl hcard rfl rfl
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [bsq0000, bsq0101, bsq1001, bsq1101, bsq0001, bsq0110, bsq1010, bsq1110,
       bsq0010, bsq0111, bsq1011, bsq1111, bsq0011, bsq1100, bsq1000, bsq0100]
      (by decide) rfl hcard rfl rfl
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [bsq0000, bsq1100, bsq1000, bsq0100, bsq0011, bsq1111, bsq1011, bsq0111,
       bsq0010, bsq1110, bsq1010, bsq0110, bsq0001, bsq1101, bsq1001, bsq0101]
      (by decide) rfl hcard rfl rfl
  · exact exists_fin_equiv_of_cycleList_trans φ hφ hq
      [bsq0000, bsq1101, bsq1001, bsq0101, bsq0001, bsq1110, bsq1010, bsq0110,
       bsq0010, bsq1111, bsq1011, bsq0111, bsq0011, bsq1100, bsq1000, bsq0100]
      (by decide) rfl hcard rfl rfl

end BSQBaseGraph

/-! ### Vertex-transitivity of $SSQ_n$ and $BSQ_n$, and $n = 2$ base cases -/

section ShuffleCubes

/-- Every $n$-dimensional simplified shuffle-cube $SSQ_n$ (`n % 4 = 2`, so `2 ≤ n`) is
vertex-transitive. -/
theorem simplifiedShuffleCube_isVertexTransitive {n : ℕ} (hn : n % 4 = 2) :
    (simplifiedShuffleCube n hn).IsVertexTransitive := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ (simplifiedShuffleCube m hm).IsVertexTransitive) ?_ ?_ n hn
  · exact isVertexTransitive_of_iso simplifiedShuffleCubeTwoIso
      isVertexTransitive_hypercubeGraph_two
  · intro m hm ihm
    exact isVertexTransitive_of_iso (simplifiedShuffleCubeAddFourIso hm)
      (ssqBaseGraph_isVertexTransitive.boxProd ihm)

/-- Every $n$-dimensional balanced shuffle-cube $BSQ_n$ (`n % 4 = 2`, so `2 ≤ n`) is
vertex-transitive. -/
theorem balancedShuffleCube_isVertexTransitive {n : ℕ} (hn : n % 4 = 2) :
    (balancedShuffleCube n hn).IsVertexTransitive := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ (balancedShuffleCube m hm).IsVertexTransitive) ?_ ?_ n hn
  · exact isVertexTransitive_of_iso balancedShuffleCubeTwoIso isVertexTransitive_hypercubeGraph_two
  · intro m hm ihm
    exact isVertexTransitive_of_iso (balancedShuffleCubeAddFourIso hm)
      (bsqBaseGraph_isVertexTransitive.boxProd ihm)

/-- The $2$-dimensional balanced shuffle-cube $BSQ_2$ is vertex-bipancyclic. -/
theorem balancedShuffleCube_two_isVertexBipancyclic (hn : 2 % 4 = 2) :
    (balancedShuffleCube 2 hn).IsVertexBipancyclic :=
  (Iso.isVertexBipancyclic_iff balancedShuffleCubeTwoIso).mpr isVertexBipancyclic_hypercubeGraph_two

/-- Every edge `{u, v}` of the $2$-dimensional balanced shuffle-cube $BSQ_2$ lies on a Hamiltonian
cycle based at `u` whose first step traverses `u` to `v`. -/
theorem balancedShuffleCube_two_every_edge_in_hamiltonianCycle (hn : 2 % 4 = 2)
    {u v : Fin 2 → Bool} (hadj : (balancedShuffleCube 2 hn).Adj u v) :
    ∃ c : (balancedShuffleCube 2 hn).Walk u u, c.IsHamiltonianCycle ∧ c.snd = v := by
  obtain ⟨c, hc, hsnd⟩ := exists_isHamiltonianCycle_hypercubeGraph_two_of_adj
    ((balancedShuffleCube_adj_two hn u v).mp hadj)
  have htr : ∀ e ∈ c.edges, e ∈ (balancedShuffleCube 2 hn).edgeSet := by
    intro e he
    have he' := c.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | h a b => exact (balancedShuffleCube_adj_two hn a b).mpr he'
  refine ⟨c.transfer (balancedShuffleCube 2 hn) htr, hc.transfer htr, ?_⟩
  have hnn : ¬ (c.transfer (balancedShuffleCube 2 hn) htr).Nil := by simpa using hc.not_nil
  rw [Walk.snd_eq_support_getElem_one hnn]
  simp only [Walk.support_transfer, Walk.support_getElem_one]
  exact hsnd

end ShuffleCubes

end Papers.arxiv_2409_14015
