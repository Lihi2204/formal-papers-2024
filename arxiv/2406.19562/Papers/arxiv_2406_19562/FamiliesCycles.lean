module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pinnacle Sets of Complete Graphs, Complete Bipartite Graphs, Stars, and Cycles

This module formalizes Sections 3.1–3.4 of Bozeman, Cheng, Harris, Lasinis, and Walker,
*The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard Lean axioms:

1. **Complete graphs**: `pinnacleSets_top` (`Pin(K_n) = {{n}}`) and `pinn_top` (`pinn(K_n) = 1`).
2. **Complete bipartite graphs**: `isPinnacleSet_completeBipartiteGraph_iff`,
   `pinnacleSets_completeBipartiteGraph`, and `pinn_completeBipartiteGraph` for `1 ≤ n ≤ m`.
3. **Star graphs (with erratum disproof at `n = 1` and repair for `2 ≤ n`)**:
   `starGraph_one_erratum_counterexample`, `completeBipartiteGraph_one_zero_erratum_counterexample`,
   `isPinnacleSet_starGraph_iff`, `pinnacleSets_starGraph`, and `pinn_starGraph`.
4. **The gapping lemma and cycle graphs**: `card_le_half_of_isPinnacleSet_cycleGraph`, `gapCount`,
   `gapping_lemma`, `isPinnacleSet_cycleGraph_iff_gapCount`, and `isPinnacleSet_cycleGraph_iff`.

## Main declarations

- `Papers.arxiv_2406_19562.pinnacleSets_top`, `Papers.arxiv_2406_19562.pinn_top`
- `Papers.arxiv_2406_19562.isPinnacleSet_completeBipartiteGraph_iff`,
  `Papers.arxiv_2406_19562.pinnacleSets_completeBipartiteGraph`,
  `Papers.arxiv_2406_19562.pinn_completeBipartiteGraph`
- `Papers.arxiv_2406_19562.starGraph_one_erratum_counterexample`,
  `Papers.arxiv_2406_19562.pinnacleSets_starGraph`, `Papers.arxiv_2406_19562.pinn_starGraph`
- `Papers.arxiv_2406_19562.gapCount`, `Papers.arxiv_2406_19562.gapping_lemma`
- `Papers.arxiv_2406_19562.isPinnacleSet_cycleGraph_iff_gapCount`,
  `Papers.arxiv_2406_19562.isPinnacleSet_cycleGraph_iff`

## Source correspondence

Corresponds to Sections 3.1–3.4 (, lines 509–695) of
`mainarxiv.tex` (`arXiv:2406.19562v1`):
- Lemma `lem:kn` (lines 520–524): `pinnacleSets_top`, `isPinnacleSet_top_iff`, `pinn_top`.
- Lemma `lem:kmn` (lines 531–550): `isPinnacleSet_completeBipartiteGraph_iff`,
  `pinnacleSets_completeBipartiteGraph`, `pinn_completeBipartiteGraph`.
- Corollary `lem:pinnacles of stars` (lines 554–556): `starGraph_one_erratum_counterexample`,
  `pinnacleSets_starGraph`, `pinn_starGraph`.
- Cycle bound, `gapCount`, Lemma `lemma:gapping`, Theorem `thm:Pinnacles of Cn`, Corollary
  `cor:gaps for cycle` (lines 564–695): `card_le_half_of_isPinnacleSet_cycleGraph`, `gapCount`,
  `gapping_lemma`, `isPinnacleSet_cycleGraph_iff_gapCount`, `isPinnacleSet_cycleGraph_iff`.

## Formalization Notes

- `lem:pinnacles of stars` (line 554 of `mainarxiv.tex`): the source
  asserts for all `n ≥ 1` that `Pin(K_{1, n-1}) = {[k, n] : 2 ≤ k ≤ n}` and
  `pinn(K_{1, n-1}) = n - 1`. At `n = 1`, `K_{1, 0}` is a single vertex, so its unique labeling
  gives `Pin(K_{1, 0}) = {{1}}` and `pinn(K_{1, 0}) = 1`, whereas `{[k, 1] : 2 ≤ k ≤ 1} = ∅`
  and `n - 1 = 0`. Disproved in `starGraph_one_erratum_counterexample` and
  `completeBipartiteGraph_one_zero_erratum_counterexample`, and repaired for `n ≥ 2` in
  `pinnacleSets_starGraph` and `pinn_starGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

/-! ### Complete Graphs -/

section CompleteGraphs

/-- Every vertex labeling of a nonempty complete graph has pinnacle set `{Fintype.card V}`. -/
theorem pinnacleSet_top {V : Type*} [Fintype V] [Nonempty V] (lam : VertexLabeling V) :
    pinnacleSet (⊤ : SimpleGraph V) lam = {Fintype.card V} := by
  ext k
  rw [mem_pinnacleSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨v, rfl, hp⟩
    let z := vertexOfLabel lam Fintype.card_pos le_rfl
    have hvz : v = z := by
      by_contra hne
      have hlt := hp.lt_of_adj ((SimpleGraph.top_adj v z).mpr hne)
      rw [labelVal_vertexOfLabel] at hlt
      have hle := labelVal_le lam v
      omega
    subst hvz
    exact labelVal_vertexOfLabel lam Fintype.card_pos le_rfl
  · rintro rfl
    exact (mem_pinnacleSet_iff).mp (card_mem_pinnacleSet (⊤ : SimpleGraph V) lam)

/-- `S` is a pinnacle set of the nonempty complete graph `⊤` iff `S = {Fintype.card V}`. -/
theorem isPinnacleSet_top_iff {V : Type*} [Fintype V] [Nonempty V] {S : Finset ℕ} :
    IsPinnacleSet (⊤ : SimpleGraph V) S ↔ S = {Fintype.card V} := by
  rw [isPinnacleSet_iff]
  constructor
  · rintro ⟨lam, rfl⟩
    exact pinnacleSet_top lam
  · rintro rfl
    exact ⟨Fintype.equivFin V, pinnacleSet_top (Fintype.equivFin V)⟩

/-- `Pin(K_V) = {{|V|}}` for any nonempty finite vertex type `V`. -/
theorem pinnacleSets_top {V : Type*} [Fintype V] [Nonempty V] :
    pinnacleSets (⊤ : SimpleGraph V) = {{Fintype.card V}} := by
  ext S
  rw [mem_pinnacleSets_iff, isPinnacleSet_top_iff, Finset.mem_singleton]

/-- `pinn(K_V) = 1` for any nonempty finite vertex type `V`. -/
theorem pinn_top {V : Type*} [Fintype V] [Nonempty V] :
    pinn (⊤ : SimpleGraph V) = 1 := by
  rw [pinn_def, pinnacleSets_top, Finset.card_singleton]

/-- `S` is a pinnacle set of `K_n` (`1 ≤ n`) iff `S = {n}`. -/
theorem isPinnacleSet_top_fin_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} :
    IsPinnacleSet (⊤ : SimpleGraph (Fin n)) S ↔ S = {n} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using isPinnacleSet_top_iff (V := Fin n) (S := S)

/-- `Pin(K_n) = {{n}}` for `1 ≤ n`. -/
theorem pinnacleSets_top_fin {n : ℕ} (hn : 1 ≤ n) :
    pinnacleSets (⊤ : SimpleGraph (Fin n)) = {{n}} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using pinnacleSets_top (V := Fin n)

/-- `pinn(K_n) = 1` for `1 ≤ n`. -/
theorem pinn_top_fin {n : ℕ} (hn : 1 ≤ n) :
    pinn (⊤ : SimpleGraph (Fin n)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact pinn_top (V := Fin n)

end CompleteGraphs

/-! ### Complete Bipartite Graphs -/

section CompleteBipartiteGraphs

/-- Swapping the two parts of a complete bipartite graph is a graph isomorphism. -/
def completeBipartiteGraphSwapIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (v₁ | w₁) (v₂ | w₂) <;> simp

private lemma completeBipartiteGraph_isPinnacleSet_of_Icc {m n k : ℕ} (hn : 1 ≤ n)
    (hk1 : n + 1 ≤ k) (hk2 : k ≤ m + n) :
    IsPinnacleSet (completeBipartiteGraph (Fin m) (Fin n)) (Finset.Icc k (m + n)) := by
  let k' := k - n
  have hk'1 : 1 ≤ k' := by omega
  have hk'm : k' ≤ m := by omega
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  let f : Fin m ⊕ Fin n → Fin (Fintype.card (Fin m ⊕ Fin n)) := fun x ↦
    match x with
    | .inl j => if j.1 < k' - 1 then ⟨j.1, by omega⟩ else ⟨n + j.1, by omega⟩
    | .inr w => ⟨k' - 1 + w.1, by omega⟩
  have hf_inj : Function.Injective f := by
    rintro (j₁ | w₁) (j₂ | w₂) h
    · dsimp [f] at h
      split_ifs at h with h1 h2 <;> simp only [Fin.ext_iff] at h
      · exact congrArg Sum.inl (Fin.ext h)
      · omega
      · omega
      · exact congrArg Sum.inl (Fin.ext (by omega))
    · dsimp [f] at h
      split_ifs at h with h1 <;> simp only [Fin.ext_iff] at h <;> omega
    · dsimp [f] at h
      split_ifs at h with h2 <;> simp only [Fin.ext_iff] at h <;> omega
    · dsimp [f] at h
      simp only [Fin.ext_iff] at h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
  let lam : VertexLabeling (Fin m ⊕ Fin n) := Equiv.ofBijective f hf_bij
  have hval_inl_lt : ∀ (j : Fin m), j.1 < k' - 1 → labelVal lam (.inl j) = j.1 + 1 := by
    intro j hj
    change (f (.inl j)).1 + 1 = j.1 + 1
    dsimp [f]
    rw [ite_eq_left (by omega)]
  have hval_inl_ge : ∀ (j : Fin m), ¬ j.1 < k' - 1 → labelVal lam (.inl j) = n + j.1 + 1 := by
    intro j hj
    change (f (.inl j)).1 + 1 = n + j.1 + 1
    dsimp [f]
    rw [ite_eq_right (by omega)]
  have hval_inr : ∀ (w : Fin n), labelVal lam (.inr w) = k' + w.1 := by
    intro w
    change (f (.inr w)).1 + 1 = k' + w.1
    dsimp [f]
    omega
  refine ⟨lam, ?_⟩
  ext s
  rw [mem_pinnacleSet_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨x, rfl, hx⟩
    rcases x with j | w
    · by_cases hj : j.1 < k' - 1
      · exfalso
        have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inl j) (.inr ⟨0, hn⟩) := by
          simp
        have hlt := hx.lt_of_adj hadj
        rw [hval_inl_lt j hj, hval_inr ⟨0, hn⟩] at hlt
        omega
      · rw [hval_inl_ge j hj]
        omega
    · exfalso
      have hm1 : m - 1 < m := by omega
      have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj
          (.inr w) (.inl ⟨m - 1, hm1⟩) := by simp
      have hlt := hx.lt_of_adj hadj
      rw [hval_inr w, hval_inl_ge ⟨m - 1, hm1⟩ (by dsimp; omega)] at hlt
      dsimp only at hlt
      omega
  · rintro ⟨hsk, hsmn⟩
    have hjlt : s - n - 1 < m := by omega
    refine ⟨.inl ⟨s - n - 1, hjlt⟩, ?_, ?_⟩
    · rw [hval_inl_ge ⟨s - n - 1, hjlt⟩ (by dsimp; omega)]
      dsimp
      omega
    · rintro (j | w) hadj
      · simp at hadj
      · rw [hval_inr w, hval_inl_ge ⟨s - n - 1, hjlt⟩ (by dsimp; omega)]
        dsimp
        omega

private lemma completeBipartiteGraph_pinnacleSet_eq_Icc_of_max_inl {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (lam : VertexLabeling (Fin a ⊕ Fin b))
    {v₀ : Fin a}
    (hv₀ : labelVal lam (.inl v₀) = Fintype.card (Fin a ⊕ Fin b)) :
    ∃ s : ℕ, b + 1 ≤ s ∧ s ≤ a + b ∧
      pinnacleSet (completeBipartiteGraph (Fin a) (Fin b)) lam = Finset.Icc s (a + b) := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let S := pinnacleSet G lam
  have hcardV : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  have hnot_inr : ∀ w : Fin b, ¬IsPinnacle G lam (.inr w) := by
    intro w hp
    have hadj : G.Adj (.inr w) (.inl v₀) := by simp [G]
    have hlt := hp.lt_of_adj hadj
    have hle := labelVal_le lam (.inr w)
    rw [hv₀, hcardV] at hlt
    rw [hcardV] at hle
    omega
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  have hne : S.Nonempty := nonempty_pinnacleSet G lam
  let s := S.min' hne
  have hs_mem : s ∈ S := S.min'_mem hne
  obtain ⟨u₀, hu₀_val, hu₀_pin⟩ := mem_pinnacleSet_iff.mp hs_mem
  have hu₀_inl : ∃ j₀ : Fin a, u₀ = .inl j₀ := by
    rcases u₀ with j₀ | w₀
    · exact ⟨j₀, rfl⟩
    · exact False.elim (hnot_inr w₀ hu₀_pin)
  obtain ⟨j₀, rfl⟩ := hu₀_inl
  have hinr_lt : ∀ w : Fin b, labelVal lam (.inr w) < s := by
    intro w
    rw [← hu₀_val]
    exact hu₀_pin.lt_of_adj (by simp [G])
  have hS_eq : S = Finset.Icc s (a + b) := by
    ext t
    rw [Finset.mem_Icc]
    constructor
    · intro ht
      exact ⟨S.min'_le t ht, hcardV ▸ (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam ht)).2⟩
    · rintro ⟨hst, htab⟩
      have ht1 : 1 ≤ t := lt_of_lt_of_le (Nat.zero_lt_of_lt (hinr_lt ⟨0, hb⟩)) hst
      have htc : t ≤ Fintype.card (Fin a ⊕ Fin b) := hcardV ▸ htab
      let x := vertexOfLabel lam ht1 htc
      have hx_val : labelVal lam x = t := labelVal_vertexOfLabel lam ht1 htc
      have hx_inl : ∃ j : Fin a, x = .inl j := by
        rcases x with j | w
        · exact ⟨j, rfl⟩
        · have hlt := hinr_lt w
          rw [hx_val] at hlt
          omega
      obtain ⟨j, hj⟩ := hx_inl
      rw [mem_pinnacleSet_iff]
      refine ⟨x, hx_val, ?_⟩
      rintro (j' | w) hadj
      · exfalso
        rw [hj] at hadj
        simp [G] at hadj
      · rw [hx_val]
        exact lt_of_lt_of_le (hinr_lt w) hst
  have hcardS : S.card ≤ a := by
    let f : preimagePinnacleSet G lam → Fin a :=
      fun x ↦ Sum.elim id (fun _ ↦ ⟨0, ha⟩) x.1
    have hf_inj : Function.Injective f := by
      intro x y hxy
      rcases hx : x.1 with j₁ | w₁
      · rcases hy : y.1 with j₂ | w₂
        · apply Subtype.ext
          rw [hx, hy]
          dsimp [f] at hxy
          rw [hx, hy] at hxy
          exact congrArg Sum.inl hxy
        · exact False.elim (hnot_inr w₂ (hy ▸ (mem_preimagePinnacleSet_iff).mp y.2))
      · exact False.elim (hnot_inr w₁ (hx ▸ (mem_preimagePinnacleSet_iff).mp x.2))
    calc S.card = (preimagePinnacleSet G lam).card := pinnacleSet_card_eq_preimage_card G lam
      _ = Fintype.card (preimagePinnacleSet G lam) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Fin a) := Fintype.card_le_of_injective f hf_inj
      _ = a := Fintype.card_fin a
  rw [hS_eq, Nat.card_Icc] at hcardS
  have hs_le : s ≤ a + b := hcardV ▸ (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam hs_mem)).2
  exact ⟨s, by omega, hs_le, hS_eq⟩

/-- Characterization of pinnacle sets of `K_{m,n}` for `1 ≤ n ≤ m`. -/
theorem isPinnacleSet_completeBipartiteGraph_iff {m n : ℕ} (hm : n ≤ m) (hn : 1 ≤ n)
    {S : Finset ℕ} :
    IsPinnacleSet (completeBipartiteGraph (Fin m) (Fin n)) S ↔
      ∃ k, n + 1 ≤ k ∧ k ≤ m + n ∧ S = Finset.Icc k (m + n) := by
  constructor
  · rintro ⟨lam, rfl⟩
    have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
    have hpos : 1 ≤ Fintype.card (Fin m ⊕ Fin n) := by omega
    let z := vertexOfLabel lam hpos le_rfl
    have hz : labelVal lam z = Fintype.card (Fin m ⊕ Fin n) :=
      labelVal_vertexOfLabel lam hpos le_rfl
    rcases hz_eq : z with v₀ | w₀
    · rw [hz_eq] at hz
      exact completeBipartiteGraph_pinnacleSet_eq_Icc_of_max_inl (by omega) hn lam hz
    · let e := completeBipartiteGraphSwapIso (Fin m) (Fin n)
      let lam' := relabelEquiv e.symm.toEquiv lam
      have hpinn : pinnacleSet (completeBipartiteGraph (Fin m) (Fin n)) lam =
          pinnacleSet (completeBipartiteGraph (Fin n) (Fin m)) lam' := by
        simpa [lam'] using (pinnacleSet_relabelEquiv e.symm lam).symm
      have hw₀ : labelVal lam' (.inl w₀) = Fintype.card (Fin n ⊕ Fin m) := by
        rw [labelVal_relabelEquiv]
        change labelVal lam (e.symm (.inl w₀)) = _
        have hsymm : e.symm (.inl w₀) = .inr w₀ := rfl
        rw [hsymm, ← hz_eq, hz]
        simp [Nat.add_comm]
      obtain ⟨s, hs1, hs2, heq⟩ :=
        completeBipartiteGraph_pinnacleSet_eq_Icc_of_max_inl hn (by omega) lam' hw₀
      refine ⟨s, by omega, by omega, ?_⟩
      rw [hpinn, heq, Nat.add_comm n m]
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact completeBipartiteGraph_isPinnacleSet_of_Icc hn hk1 hk2

/-- `Pin(K_{m,n}) = {[k, m+n] : n + 1 ≤ k ≤ m + n}` for `1 ≤ n ≤ m`. -/
theorem pinnacleSets_completeBipartiteGraph {m n : ℕ} (hm : n ≤ m) (hn : 1 ≤ n) :
    pinnacleSets (completeBipartiteGraph (Fin m) (Fin n)) =
      (Finset.Icc (n + 1) (m + n)).image (fun k ↦ Finset.Icc k (m + n)) := by
  ext S
  rw [mem_pinnacleSets_iff, isPinnacleSet_completeBipartiteGraph_iff hm hn, Finset.mem_image]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact ⟨k, hk1, hk2, rfl⟩

/-- `pinn(K_{m,n}) = m` for `1 ≤ n ≤ m`. -/
theorem pinn_completeBipartiteGraph {m n : ℕ} (hm : n ≤ m) (hn : 1 ≤ n) :
    pinn (completeBipartiteGraph (Fin m) (Fin n)) = m := by
  rw [pinn_def, pinnacleSets_completeBipartiteGraph hm hn, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]
    omega
  · intro a ha b hb hab
    dsimp only at hab
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have h1 : a ∈ Finset.Icc a (m + n) := Finset.mem_Icc.mpr ⟨le_rfl, ha.2⟩
    have h2 : b ∈ Finset.Icc b (m + n) := Finset.mem_Icc.mpr ⟨le_rfl, hb.2⟩
    rw [hab] at h1
    rw [← hab] at h2
    exact le_antisymm (Finset.mem_Icc.mp h2).1 (Finset.mem_Icc.mp h1).1

end CompleteBipartiteGraphs

/-! ### Star Graphs and Erratum Disproof at `n = 1` -/

section StarGraphs

/-- Explicit isomorphism between the `n`-vertex star graph centered at `⟨0, hn⟩` (`1 ≤ n`) and
`K_{1, n-1}`. -/
def starGraphIsoCompleteBipartite {n : ℕ} (hn : 1 ≤ n) :
    SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) ≃g
      completeBipartiteGraph (Fin 1) (Fin (n - 1)) where
  toFun v := if hv : v.1 = 0 then .inl 0 else .inr ⟨v.1 - 1, by omega⟩
  invFun := Sum.elim (fun _ ↦ ⟨0, hn⟩) (fun w ↦ ⟨w.1 + 1, by omega⟩)
  left_inv v := by
    by_cases hv : v.1 = 0 <;> simp [hv, Fin.ext_iff]
    omega
  right_inv := by
    rintro (u | w)
    · simp [Fin.eq_zero u]
    · simp
  map_rel_iff' {a b} := by
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
      simp [ha, hb, SimpleGraph.starGraph_adj, Fin.ext_iff, ne_comm]

/-- Counterexample showing that at `n = 1` the star graph `K_{1,0}` has pinnacle set family
`{{1}}` and count `1`, rather than `∅` or `0`. -/
theorem starGraph_one_erratum_counterexample :
    pinnacleSets (SimpleGraph.starGraph (0 : Fin 1)) = {{1}} ∧
      pinnacleSets (SimpleGraph.starGraph (0 : Fin 1)) ≠
        (Finset.Icc 2 1).image (fun k ↦ Finset.Icc k 1) ∧
      pinn (SimpleGraph.starGraph (0 : Fin 1)) = 1 ∧
      pinn (SimpleGraph.starGraph (0 : Fin 1)) ≠ 1 - 1 := by
  have htop : SimpleGraph.starGraph (0 : Fin 1) = (⊤ : SimpleGraph (Fin 1)) :=
    Subsingleton.elim _ _
  have hsets : pinnacleSets (SimpleGraph.starGraph (0 : Fin 1)) = {{1}} := by
    rw [htop]
    exact pinnacleSets_top_fin le_rfl
  have hpinn : pinn (SimpleGraph.starGraph (0 : Fin 1)) = 1 := by
    rw [htop]
    exact pinn_top_fin le_rfl
  refine ⟨hsets, ?_, hpinn, by simp [hpinn]⟩
  rw [hsets]
  simp

/-- Counterexample showing that at `n = 1`, `completeBipartiteGraph (Fin 1) (Fin 0)` has pinnacle
set family `{{1}}` and count `1`, rather than `∅` or `0`. -/
theorem completeBipartiteGraph_one_zero_erratum_counterexample :
    pinnacleSets (completeBipartiteGraph (Fin 1) (Fin 0)) = {{1}} ∧
      pinnacleSets (completeBipartiteGraph (Fin 1) (Fin 0)) ≠
        (Finset.Icc 2 1).image (fun k ↦ Finset.Icc k 1) ∧
      pinn (completeBipartiteGraph (Fin 1) (Fin 0)) = 1 ∧
      pinn (completeBipartiteGraph (Fin 1) (Fin 0)) ≠ 1 - 1 := by
  have hiso := starGraphIsoCompleteBipartite (n := 1) le_rfl
  have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  have hsets : pinnacleSets (completeBipartiteGraph (Fin 1) (Fin 0)) = {{1}} := by
    ext S
    rw [mem_pinnacleSets_iff, isPinnacleSet_map_iso hiso, h0, ← mem_pinnacleSets_iff,
      starGraph_one_erratum_counterexample.1]
  have hpinn : pinn (completeBipartiteGraph (Fin 1) (Fin 0)) = 1 := by
    rw [← pinn_iso hiso, h0]
    exact starGraph_one_erratum_counterexample.2.2.1
  refine ⟨hsets, ?_, hpinn, by simp [hpinn]⟩
  rw [hsets]
  simp

/-- Repaired characterization of pinnacle sets of the star graph `K_{1, n-1}` for `2 ≤ n`. -/
theorem isPinnacleSet_completeBipartiteGraph_one_iff {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} :
    IsPinnacleSet (completeBipartiteGraph (Fin 1) (Fin (n - 1))) S ↔
      ∃ k, 2 ≤ k ∧ k ≤ n ∧ S = Finset.Icc k n := by
  have hiso := completeBipartiteGraphSwapIso (Fin 1) (Fin (n - 1))
  rw [← isPinnacleSet_map_iso hiso, isPinnacleSet_completeBipartiteGraph_iff (by omega) le_rfl]
  simp only [show n - 1 + 1 = n by omega, show 1 + 1 = 2 by omega]

/-- Repaired `Pin(K_{1, n-1}) = {[k, n] : 2 ≤ k ≤ n}` for `2 ≤ n`. -/
theorem pinnacleSets_completeBipartiteGraph_one {n : ℕ} (hn : 2 ≤ n) :
    pinnacleSets (completeBipartiteGraph (Fin 1) (Fin (n - 1))) =
      (Finset.Icc 2 n).image (fun k ↦ Finset.Icc k n) := by
  ext S
  rw [mem_pinnacleSets_iff, isPinnacleSet_completeBipartiteGraph_one_iff hn, Finset.mem_image]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact ⟨k, hk1, hk2, rfl⟩

/-- Repaired `pinn(K_{1, n-1}) = n - 1` for `2 ≤ n`. -/
theorem pinn_completeBipartiteGraph_one {n : ℕ} (hn : 2 ≤ n) :
    pinn (completeBipartiteGraph (Fin 1) (Fin (n - 1))) = n - 1 := by
  have hiso := completeBipartiteGraphSwapIso (Fin 1) (Fin (n - 1))
  rw [pinn_iso hiso, pinn_completeBipartiteGraph (by omega) le_rfl]

/-- Repaired characterization of pinnacle sets of `SimpleGraph.starGraph ⟨0, _⟩` for `2 ≤ n`. -/
theorem isPinnacleSet_starGraph_iff {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} :
    IsPinnacleSet (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) S ↔
      ∃ k, 2 ≤ k ∧ k ≤ n ∧ S = Finset.Icc k n := by
  rw [← isPinnacleSet_map_iso (starGraphIsoCompleteBipartite (by omega)),
    isPinnacleSet_completeBipartiteGraph_one_iff hn]

/-- Repaired `Pin(starGraph ⟨0, _⟩) = {[k, n] : 2 ≤ k ≤ n}` for `2 ≤ n`. -/
theorem pinnacleSets_starGraph {n : ℕ} (hn : 2 ≤ n) :
    pinnacleSets (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) =
      (Finset.Icc 2 n).image (fun k ↦ Finset.Icc k n) := by
  ext S
  rw [mem_pinnacleSets_iff, isPinnacleSet_starGraph_iff hn, Finset.mem_image]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    exact ⟨k, hk1, hk2, rfl⟩

/-- Repaired `pinn(starGraph ⟨0, _⟩) = n - 1` for `2 ≤ n`. -/
theorem pinn_starGraph {n : ℕ} (hn : 2 ≤ n) :
    pinn (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) = n - 1 := by
  rw [pinn_iso (starGraphIsoCompleteBipartite (by omega)),
    pinn_completeBipartiteGraph_one hn]

end StarGraphs

/-! ### Cycle Bound, Gap Counts, and Gapping Lemma -/

section Gapping

/-- Any pinnacle set of the cycle graph `C_n` (`2 ≤ n`) has cardinality at most `n / 2`. -/
theorem card_le_half_of_isPinnacleSet_cycleGraph {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hS : IsPinnacleSet (SimpleGraph.cycleGraph n) S) :
    S.card ≤ n / 2 := by
  obtain ⟨lam, rfl⟩ := hS
  let I := preimagePinnacleSet (SimpleGraph.cycleGraph n) lam
  rw [pinnacleSet_card_eq_preimage_card]
  change I.card ≤ n / 2
  have : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ v : Fin n, (SimpleGraph.cycleGraph n).Adj v (v + 1) := by
    intro v
    rw [SimpleGraph.cycleGraph_adj']
    right
    simpa [add_sub_cancel_left] using h1val
  have hdisj : Disjoint I (I.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw2 with ⟨v, hv, rfl⟩
    have hind := isIndepSet_preimagePinnacleSet (SimpleGraph.cycleGraph n) lam
    exact hind (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw1) (hadj_succ v).ne (hadj_succ v)
  have hcard_img : (I.image (· + 1)).card = I.card :=
    Finset.card_image_of_injective I (add_left_injective 1)
  have hle : (I ∪ I.image (· + 1)).card ≤ n := by
    calc (I ∪ I.image (· + 1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle
  omega

/-- The gap count `ℓ(s) = |{x ∈ {1, ..., n} \ S : x < s}|` of non-pinnacle labels strictly
smaller than `s`. -/
def gapCount (n : ℕ) (S : Finset ℕ) (s : ℕ) : ℕ :=
  ((Finset.Icc 1 n \ S).filter (· < s)).card

theorem gapCount_def (n : ℕ) (S : Finset ℕ) (s : ℕ) :
    gapCount n S s = ((Finset.Icc 1 n \ S).filter (· < s)).card := rfl

@[simp, grind =]
theorem gapCount_zero_right (n : ℕ) (S : Finset ℕ) : gapCount n S 0 = 0 := by
  simp [gapCount_def]

@[simp, grind =]
theorem gapCount_zero_left (S : Finset ℕ) (s : ℕ) : gapCount 0 S s = 0 := by
  simp [gapCount_def]

theorem gapCount_mono {n : ℕ} {S : Finset ℕ} {a b : ℕ} (hab : a ≤ b) :
    gapCount n S a ≤ gapCount n S b := by
  rw [gapCount_def, gapCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩

/-- Exact identity relating the gap count at the `i`-th element of `S ⊆ {1, ..., n}` to its
value and index. -/
theorem gapCount_orderEmbOfFin {n k : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n)
    (hcard : S.card = k) (i : Fin k) :
    gapCount n S (S.orderEmbOfFin hcard i) = S.orderEmbOfFin hcard i - (i.1 + 1) := by
  let e := S.orderEmbOfFin hcard
  let s := e i
  have hs_mem : s ∈ Finset.Icc 1 n := hsub (Finset.orderEmbOfFin_mem S hcard i)
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
  have hsn : s ≤ n := (Finset.mem_Icc.mp hs_mem).2
  have hunion : Finset.Ico 1 s = (Finset.Icc 1 n \ S).filter (· < s) ∪ S.filter (· < s) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hx1, hxs⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxs⟩
      · exact Or.inl ⟨⟨⟨hx1, by omega⟩, hxS⟩, hxs⟩
    · rintro (⟨⟨⟨hx1, _⟩, _⟩, hxs⟩ | ⟨hxS, hxs⟩)
      · exact ⟨hx1, hxs⟩
      · exact ⟨(Finset.mem_Icc.mp (hsub hxS)).1, hxs⟩
  have hdisj : Disjoint ((Finset.Icc 1 n \ S).filter (· < s)) (S.filter (· < s)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1
  have hSfilt : S.filter (· < s) = (Finset.univ.filter (fun j : Fin k ↦ j < i)).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxS, hxs⟩
      have hx_img : x ∈ Finset.univ.image e :=
        (Finset.image_orderEmbOfFin_univ S hcard).symm ▸ hxS
      rcases Finset.mem_image.mp hx_img with ⟨j, _, rfl⟩
      exact ⟨j, e.lt_iff_lt.mp hxs, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hcard j, e.strictMono hji⟩
  have hcard_lt : (Finset.univ.filter (fun j : Fin k ↦ j < i)).card = i.1 := by
    have hval : (Finset.univ.filter (fun j : Fin k ↦ j < i)).image Fin.val = Finset.range i.1 := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro ha
        exact ⟨⟨a, lt_trans ha i.isLt⟩, ha, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]
  have hcard_eq := congrArg Finset.card hunion
  rw [Nat.card_Ico, Finset.card_union_of_disjoint hdisj, ← gapCount_def, hSfilt,
    Finset.card_image_of_injective _ e.injective, hcard_lt] at hcard_eq
  change gapCount n S s = s - (i.1 + 1)
  omega

/-- Number of vertices with label at most the `i`-th pinnacle equals `gapCount` plus `i + 1`. -/
theorem card_sub_le_pinnacle_threshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) {k : ℕ} (hcard : (pinnacleSet G lam).card = k) (i : Fin k) :
    Nat.card {v : V | labelVal lam v ≤ (pinnacleSet G lam).orderEmbOfFin hcard i} =
      gapCount (Fintype.card V) (pinnacleSet G lam)
        ((pinnacleSet G lam).orderEmbOfFin hcard i) + (i.1 + 1) := by
  classical
  let S := pinnacleSet G lam
  let e := S.orderEmbOfFin hcard
  let s := e i
  have hs_mem : s ∈ Finset.Icc 1 (Fintype.card V) :=
    pinnacleSet_subset_Icc G lam (Finset.orderEmbOfFin_mem S hcard i)
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
  have hsn : s ≤ Fintype.card V := (Finset.mem_Icc.mp hs_mem).2
  have hcardW : Nat.card {v : V | labelVal lam v ≤ s} =
      (Finset.univ.filter (fun v : V ↦ labelVal lam v ≤ s)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  have himg : (Finset.univ.filter (fun v : V ↦ labelVal lam v ≤ s)).image (labelVal lam) =
      Finset.Icc 1 s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨labelVal_pos lam v, hv⟩
    · rintro ⟨hx1, hxs⟩
      exact ⟨vertexOfLabel lam hx1 (le_trans hxs hsn),
        by rw [labelVal_vertexOfLabel]; exact hxs, labelVal_vertexOfLabel _ _ _⟩
  rw [hcardW, ← Finset.card_image_of_injective _ (labelVal_injective lam), himg, Nat.card_Icc]
  have hgap := gapCount_orderEmbOfFin (pinnacleSet_subset_Icc G lam) hcard i
  change gapCount (Fintype.card V) S s = s - (i.1 + 1) at hgap
  have his : i.1 + 1 ≤ s := by
    have hfilt_sub : (Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).image e ⊆ Finset.Icc 1 s := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hj_le : e j ≤ s := e.monotone (Finset.mem_filter.mp hj).2
      have hj1 : 1 ≤ e j :=
        (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam (Finset.orderEmbOfFin_mem S hcard j))).1
      exact Finset.mem_Icc.mpr ⟨hj1, hj_le⟩
    have hle := Finset.card_le_card hfilt_sub
    have hval : (Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).image Fin.val =
        Finset.range (i.1 + 1) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact Nat.lt_succ_of_le hj
      · intro ha
        exact ⟨⟨a, by omega⟩, by change a ≤ i.1; omega, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective,
      ← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range,
      Nat.card_Icc] at hle
    omega
  dsimp only [S, e, s] at *
  omega

/-- Sum of degrees of the first `i + 1` pinnacles is at most the edge count of the induced
subgraph on labels at most the `i`-th pinnacle. -/
theorem sum_degree_pinnacle_prefix_le_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (lam : VertexLabeling V) {k : ℕ}
    (hcard : (pinnacleSet G lam).card = k) (i : Fin k) :
    ∑ j : Fin (i.1 + 1),
        G.degree (vertexOfLabel lam
          (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam
            (Finset.orderEmbOfFin_mem _ hcard ⟨j.1, by omega⟩))).1
          (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam
            (Finset.orderEmbOfFin_mem _ hcard ⟨j.1, by omega⟩))).2) ≤
      (G.induce {v : V | labelVal lam v ≤
        (pinnacleSet G lam).orderEmbOfFin hcard i}).edgeSet.ncard := by
  classical
  let S := pinnacleSet G lam
  let e := S.orderEmbOfFin hcard
  let s := e i
  let W : Set V := {v : V | labelVal lam v ≤ s}
  let G_i := G.induce W
  let hmem : ∀ j : Fin (i.1 + 1), e ⟨j.1, by omega⟩ ∈ Finset.Icc 1 (Fintype.card V) := fun j ↦
    pinnacleSet_subset_Icc G lam (Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩)
  let v_of : Fin (i.1 + 1) → V := fun j ↦
    vertexOfLabel lam (Finset.mem_Icc.mp (hmem j)).1 (Finset.mem_Icc.mp (hmem j)).2
  have hv_val : ∀ j : Fin (i.1 + 1), labelVal lam (v_of j) = e ⟨j.1, by omega⟩ := fun j ↦
    labelVal_vertexOfLabel lam _ _
  have hv_pin : ∀ j : Fin (i.1 + 1), IsPinnacle G lam (v_of j) := by
    intro j
    rw [← labelVal_mem_pinnacleSet_iff, hv_val j]
    exact Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩
  have hv_memW : ∀ j : Fin (i.1 + 1), v_of j ∈ W := by
    intro j
    change labelVal lam (v_of j) ≤ s
    rw [hv_val j]
    exact e.monotone (by change j.1 ≤ i.1; omega)
  let w_of : Fin (i.1 + 1) → W := fun j ↦ ⟨v_of j, hv_memW j⟩
  have hw_inj : Function.Injective w_of := by
    intro a b hab
    have hval := congrArg (fun x : W ↦ labelVal lam x.1) hab
    change labelVal lam (v_of a) = labelVal lam (v_of b) at hval
    rw [hv_val a, hv_val b] at hval
    have heq : (⟨a.1, by omega⟩ : Fin k) = ⟨b.1, by omega⟩ := e.injective hval
    exact Fin.ext (Fin.mk.inj heq)
  have hdeg_eq : ∀ j : Fin (i.1 + 1), G_i.degree (w_of j) = G.degree (v_of j) := by
    intro j
    convert SimpleGraph.degree_induce_of_neighborSet_subset (v := w_of j) ?_
    intro u hu
    rw [SimpleGraph.mem_neighborSet] at hu
    have hlt : labelVal lam u < labelVal lam (v_of j) := (hv_pin j).lt_of_adj hu
    exact le_trans (le_of_lt hlt) (hv_memW j)
  let V_i : Finset W := Finset.univ.image w_of
  have hind : ∀ x ∈ V_i, ∀ y ∈ V_i, x ≠ y →
      Disjoint (G_i.incidenceFinset x) (G_i.incidenceFinset y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro ed hed1 hed2
    rw [SimpleGraph.mem_incidenceFinset] at hed1 hed2
    have hadj : G_i.Adj x y := G_i.adj_of_mem_incidenceSet hxy hed1 hed2
    have hx_pin : IsPinnacle G lam x.1 := by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hv_pin j
    have hy_pin : IsPinnacle G lam y.1 := by
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hv_pin j
    have hadjG : G.Adj x.1 y.1 := hadj
    have h1 := hx_pin.lt_of_adj hadjG
    have h2 := hy_pin.lt_of_adj hadjG.symm
    omega
  have hsub_edges : (V_i.biUnion fun x ↦ G_i.incidenceFinset x) ⊆ G_i.edgeFinset := by
    intro ed hed
    rcases Finset.mem_biUnion.mp hed with ⟨x, _, hx_ed⟩
    exact SimpleGraph.incidenceFinset_subset G_i x hx_ed
  have hsum_le : ∑ x ∈ V_i, G_i.degree x ≤ G_i.edgeSet.ncard := by
    calc ∑ x ∈ V_i, G_i.degree x
        = ∑ x ∈ V_i, (G_i.incidenceFinset x).card := by
          refine Finset.sum_congr rfl fun x _ ↦ (G_i.card_incidenceFinset_eq_degree x).symm
      _ = (V_i.biUnion fun x ↦ G_i.incidenceFinset x).card :=
          (Finset.card_biUnion hind).symm
      _ ≤ G_i.edgeFinset.card := Finset.card_le_card hsub_edges
      _ = G_i.edgeSet.ncard := by rw [← G_i.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum_eq : ∑ j : Fin (i.1 + 1), G.degree (v_of j) = ∑ x ∈ V_i, G_i.degree x := by
    dsimp only [V_i]
    rw [Finset.sum_image (f := fun x ↦ G_i.degree x) (g := w_of)
      (fun a _ b _ hab ↦ hw_inj hab)]
    exact Finset.sum_congr rfl fun j _ ↦ (hdeg_eq j).symm
  rwa [hsum_eq]

/-- Gapping lemma: if `gapCount n S (e i) ≤ i + 1` and every pinnacle `v_j` (`j ≤ i`) has degree
at least `2`, then the subgraph induced by vertices with labels at most `e i` contains a cycle. -/
theorem gapping_lemma {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (lam : VertexLabeling V) {k : ℕ} (hcard : (pinnacleSet G lam).card = k) (i : Fin k)
    (hgap : gapCount (Fintype.card V) (pinnacleSet G lam)
      ((pinnacleSet G lam).orderEmbOfFin hcard i) ≤ i.1 + 1)
    (hdeg : ∀ j : Fin k, j ≤ i →
      ∀ v : V, labelVal lam v = (pinnacleSet G lam).orderEmbOfFin hcard j →
        2 ≤ G.degree v) :
    ¬ (G.induce
      {v : V | labelVal lam v ≤ (pinnacleSet G lam).orderEmbOfFin hcard i}).IsAcyclic := by
  let S := pinnacleSet G lam
  let e := S.orderEmbOfFin hcard
  let s := e i
  let W : Set V := {v : V | labelVal lam v ≤ s}
  let G_i := G.induce W
  have hcardW := card_sub_le_pinnacle_threshold G lam hcard i
  have hsum_ge : 2 * (i.1 + 1) ≤
      ∑ j : Fin (i.1 + 1),
        G.degree (vertexOfLabel lam
          (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam
            (Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩))).1
          (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam
            (Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩))).2) := by
    have hterm : ∀ j : Fin (i.1 + 1), 2 ≤ G.degree (vertexOfLabel lam
        (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam
          (Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩))).1
        (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam
          (Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩))).2) := by
      intro j
      refine hdeg ⟨j.1, by omega⟩ (by change j.1 ≤ i.1; omega) _ (labelVal_vertexOfLabel _ _ _)
    calc 2 * (i.1 + 1) = ∑ _j : Fin (i.1 + 1), 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hterm j
  have hle_edges : Nat.card W ≤ G_i.edgeSet.ncard := by
    calc Nat.card W = gapCount (Fintype.card V) (pinnacleSet G lam)
            ((pinnacleSet G lam).orderEmbOfFin hcard i) + (i.1 + 1) := hcardW
      _ ≤ 2 * (i.1 + 1) := by omega
      _ ≤ _ := hsum_ge
      _ ≤ G_i.edgeSet.ncard := sum_degree_pinnacle_prefix_le_ncard_edgeSet G lam hcard i
  have hmem_s : s ∈ Finset.Icc 1 (Fintype.card V) :=
    pinnacleSet_subset_Icc G lam (Finset.orderEmbOfFin_mem S hcard i)
  have hne : Nonempty W :=
    ⟨⟨vertexOfLabel lam (Finset.mem_Icc.mp hmem_s).1 (Finset.mem_Icc.mp hmem_s).2,
      by change labelVal lam _ ≤ s; rw [labelVal_vertexOfLabel]⟩⟩
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hle_edges
  exact fun hacyc ↦ hacyc c hc

end Gapping

/-! ### Cycle Graphs -/

section CycleGraphs

private lemma isPinnacleSet_cycleGraph_of_gapCount {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k)
    (hgap : ∀ i : Fin k, i.1 + 1 < k → i.1 + 2 ≤ gapCount n S (S.orderEmbOfFin hcard i))
    (hlast : S.orderEmbOfFin hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) S := by
  have h2k : 2 * k ≤ n := by omega
  let e := S.orderEmbOfFin hcard
  let R := Finset.Icc 1 n \ S
  have hrem : R.card = n - k := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, hcard]
    omega
  let y := R.orderEmbOfFin hrem
  have hy_lt_e : ∀ (j : ℕ) (hj : j + 1 < k),
      y ⟨j + 1, by omega⟩ < e ⟨j, by omega⟩ := by
    intro j hj
    have hgap_j : j + 2 ≤ gapCount n S (e ⟨j, by omega⟩) := hgap ⟨j, by omega⟩ hj
    by_contra hnot
    have hle : e ⟨j, by omega⟩ ≤ y ⟨j + 1, by omega⟩ := not_lt.mp hnot
    have hfilt_sub : R.filter (· < e ⟨j, by omega⟩) ⊆
        (Finset.univ.filter (fun m : Fin (n - k) ↦ m.1 < j + 1)).image y := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hr_lt⟩
      have hr_img : r ∈ Finset.univ.image y := (Finset.image_orderEmbOfFin_univ R hrem).symm ▸ hrR
      rcases Finset.mem_image.mp hr_img with ⟨m, _, rfl⟩
      have hm_lt : m.1 < j + 1 :=
        Fin.mk_lt_mk.mp (y.lt_iff_lt.mp (lt_of_lt_of_le hr_lt hle))
      exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    have hval : (Finset.univ.filter (fun m : Fin (n - k) ↦ m.1 < j + 1)).image Fin.val =
        Finset.range (j + 1) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ hm, fun ha ↦ ⟨⟨a, by omega⟩, ha, rfl⟩⟩
    rw [Finset.card_image_of_injective _ y.injective,
      ← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range] at hcard_le
    rw [gapCount_def] at hgap_j
    dsimp only [R] at hcard_le
    omega
  have hy_lt_n : ∀ m : Fin (n - k), y m < n := by
    intro m
    have hmR : y m ∈ R := Finset.orderEmbOfFin_mem R hrem m
    have hm_le : y m ≤ n := (Finset.mem_Icc.mp (Finset.sdiff_subset hmR)).2
    have hm_ne : y m ≠ n := by
      intro heq
      have hnS : n ∈ S := by
        rw [← hlast]
        exact Finset.orderEmbOfFin_mem S hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩
      rw [← heq] at hnS
      exact (Finset.mem_sdiff.mp hmR).2 hnS
    omega
  let tag : Fin n → Fin k ⊕ Fin (n - k) := fun v ↦
    if hv : v.1 = n - 1 then .inl ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩
    else if hlt : v.1 < 2 * (k - 1) then
      if hodd : v.1 % 2 = 1 then .inl ⟨v.1 / 2, by omega⟩
      else .inr ⟨v.1 / 2, by omega⟩
    else .inr ⟨v.1 - (k - 1), by omega⟩
  have htag_inl : ∀ {v : Fin n} {a : Fin k}, tag v = .inl a →
      (v.1 = n - 1 ∧ a.1 = k - 1) ∨
        (v.1 < 2 * (k - 1) ∧ v.1 % 2 = 1 ∧ a.1 = v.1 / 2 ∧ a.1 < k - 1) := by
    intro v a h
    by_cases hv : v.1 = n - 1
    · simp only [tag, dite_eq_left hv, Sum.inl.injEq] at h
      have ha : a.1 = k - 1 := by simpa using congrArg Fin.val h.symm
      exact Or.inl ⟨hv, ha⟩
    · by_cases hlt : v.1 < 2 * (k - 1)
      · by_cases hodd : v.1 % 2 = 1
        · simp only [tag, dite_eq_right hv, dite_eq_left hlt, dite_eq_left hodd,
            Sum.inl.injEq] at h
          have ha : a.1 = v.1 / 2 := by simpa using congrArg Fin.val h.symm
          exact Or.inr ⟨hlt, hodd, ha, by omega⟩
        · simp [tag, hv, hlt, hodd] at h
      · simp [tag, hv, hlt] at h
  have htag_inr : ∀ {v : Fin n} {b : Fin (n - k)}, tag v = .inr b →
      (v.1 < 2 * (k - 1) ∧ v.1 % 2 = 0 ∧ b.1 = v.1 / 2 ∧ b.1 < k - 1) ∨
        (2 * (k - 1) ≤ v.1 ∧ v.1 < n - 1 ∧ b.1 = v.1 - (k - 1) ∧ k - 1 ≤ b.1) := by
    intro v b h
    by_cases hv : v.1 = n - 1
    · simp [tag, hv] at h
    · by_cases hlt : v.1 < 2 * (k - 1)
      · by_cases hodd : v.1 % 2 = 1
        · simp [tag, hv, hlt, hodd] at h
        · simp only [tag, dite_eq_right hv, dite_eq_left hlt, dite_eq_right hodd,
            Sum.inr.injEq] at h
          have hb : b.1 = v.1 / 2 := by simpa using congrArg Fin.val h.symm
          exact Or.inl ⟨hlt, by omega, hb, by omega⟩
      · simp only [tag, dite_eq_right hv, dite_eq_right hlt, Sum.inr.injEq] at h
        have hb : b.1 = v.1 - (k - 1) := by simpa using congrArg Fin.val h.symm
        exact Or.inr ⟨by omega, by omega, hb, by omega⟩
  have htag_inj : Function.Injective tag := by
    intro u v huv
    rcases htu : tag u with a | b
    · have hu := htag_inl htu
      have hv := htag_inl (huv.symm.trans htu)
      rcases hu with ⟨hu1, ha1⟩ | ⟨_, hu2, ha2, ha_lt⟩ <;>
        rcases hv with ⟨hv1, ha1'⟩ | ⟨_, hv2, ha2', ha_lt'⟩ <;>
        exact Fin.ext (by omega)
    · have hu := htag_inr htu
      have hv := htag_inr (huv.symm.trans htu)
      rcases hu with ⟨_, hu2, hb1, hb_lt⟩ | ⟨hu1, _, hb2, hb_ge⟩ <;>
        rcases hv with ⟨_, hv2, hb1', hb_lt'⟩ | ⟨hv1, _, hb2', hb_ge'⟩ <;>
        exact Fin.ext (by omega)
  let valFun : Fin n → ℕ := fun v ↦ Sum.elim e y (tag v)
  have hval_bounds : ∀ v : Fin n, 1 ≤ valFun v ∧ valFun v ≤ n := by
    intro v
    dsimp only [valFun]
    rcases tag v with a | b
    · exact Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem S hcard a))
    · exact Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem R hrem b))
  have hdisj_e_y : ∀ (a : Fin k) (b : Fin (n - k)), e a ≠ y b := by
    intro a b heq
    have ha : e a ∈ S := Finset.orderEmbOfFin_mem S hcard a
    have hb : y b ∈ R := Finset.orderEmbOfFin_mem R hrem b
    exact (Finset.mem_sdiff.mp hb).2 (heq ▸ ha)
  have hsum_elim_inj : Function.Injective (Sum.elim e y) := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (hdisj_e_y a₁ b₂ h)
    · exact False.elim (hdisj_e_y a₂ b₁ h.symm)
    · exact congrArg Sum.inr (y.injective h)
  have hval_inj : Function.Injective valFun := hsum_elim_inj.comp htag_inj
  have hf_inj : Function.Injective (fun v : Fin n ↦
      (⟨valFun v - 1, by
        have := (hval_bounds v).2
        rw [Fintype.card_fin]
        omega⟩ : Fin (Fintype.card (Fin n)))) := by
    intro u v h
    apply hval_inj
    have h1 := congrArg Fin.val h
    dsimp at h1
    have hu := (hval_bounds u).1
    have hv := (hval_bounds v).1
    omega
  let lam : VertexLabeling (Fin n) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj, by simp⟩)
  have hlab : ∀ v : Fin n, labelVal lam v = valFun v := by
    intro v
    change (⟨valFun v - 1, _⟩ : Fin (Fintype.card (Fin n))).1 + 1 = valFun v
    dsimp
    have := (hval_bounds v).1
    omega
  have : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv_add_one : ∀ v : Fin n, v.1 + 1 < n → (v + 1).1 = v.1 + 1 := by
    intro v hv
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hv]
  have hadj_succ : ∀ v : Fin n, (SimpleGraph.cycleGraph n).Adj v (v + 1) :=
    fun v ↦ TauCeti.cycleGraph_adj_add_one hn v
  have htag_last : tag ⟨n - 1, by omega⟩ = .inl ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := by
    dsimp only [tag]
    rw [dite_eq_left rfl]
  have htag_odd : ∀ (v : Fin n) (h1 : v.1 ≠ n - 1) (h2 : v.1 < 2 * (k - 1))
      (h3 : v.1 % 2 = 1), tag v = .inl ⟨v.1 / 2, by omega⟩ := by
    intro v h1 h2 h3
    dsimp only [tag]
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h3]
  have htag_even : ∀ (v : Fin n) (h1 : v.1 ≠ n - 1) (h2 : v.1 < 2 * (k - 1))
      (h3 : v.1 % 2 ≠ 1),
      tag v = .inr ⟨v.1 / 2, by
        have hkn' : k ≤ n - k := by omega
        omega⟩ := by
    intro v h1 h2 h3
    dsimp only [tag]
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3]
  have htag_tail : ∀ (v : Fin n) (h1 : v.1 ≠ n - 1) (h2 : ¬ v.1 < 2 * (k - 1)),
      tag v = .inr ⟨v.1 - (k - 1), by
        have hv_lt : v.1 < n - 1 := by omega
        omega⟩ := by
    intro v h1 h2
    dsimp only [tag]
    rw [dite_eq_right h1, dite_eq_right h2]
  refine ⟨lam, ?_⟩
  ext x
  rw [mem_pinnacleSet_iff]
  constructor
  · rintro ⟨v, rfl, hp⟩
    rw [hlab v]
    rcases htu : tag v with a | b
    · change Sum.elim e y (tag v) ∈ S
      rw [htu, Sum.elim_inl]
      exact Finset.orderEmbOfFin_mem S hcard a
    · exfalso
      have hlt := hp.lt_of_adj (hadj_succ v)
      rw [hlab v, hlab (v + 1)] at hlt
      change valFun (v + 1) < Sum.elim e y (tag v) at hlt
      rw [htu, Sum.elim_inr] at hlt
      rcases htag_inr htu with ⟨hv_lt, hv_even, hb_eq, hb_lt⟩ | ⟨hv_ge, hv_lt, hb_eq, hb_ge⟩
      · have hv1_val : (v + 1).1 = v.1 + 1 := hv_add_one v (by omega)
        have htag1 : tag (v + 1) = .inl ⟨(v + 1).1 / 2, by omega⟩ :=
          htag_odd (v + 1) (by omega) (by omega) (by omega)
        have hval1 : valFun (v + 1) = e ⟨v.1 / 2, by omega⟩ := by
          change Sum.elim e y (tag (v + 1)) = _
          rw [htag1, Sum.elim_inl]
          exact congrArg e (Fin.ext (by dsimp; omega))
        rw [hval1] at hlt
        have hb_lt' : y b < y ⟨v.1 / 2 + 1, by omega⟩ := by
          apply y.strictMono
          change b.1 < v.1 / 2 + 1
          omega
        have hye := hy_lt_e (v.1 / 2) (by omega)
        omega
      · have hv1_val : (v + 1).1 = v.1 + 1 := hv_add_one v (by omega)
        by_cases hnext : (v + 1).1 = n - 1
        · have htag1 : tag (v + 1) = .inl ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := by
            have hv1_eq : v + 1 = ⟨n - 1, by omega⟩ := Fin.ext hnext
            rw [hv1_eq, htag_last]
          have hval1 : valFun (v + 1) = n := by
            change Sum.elim e y (tag (v + 1)) = n
            rw [htag1, Sum.elim_inl, hlast]
          rw [hval1] at hlt
          have := hy_lt_n b
          omega
        · have htag1 : tag (v + 1) = .inr ⟨(v + 1).1 - (k - 1), by omega⟩ :=
            htag_tail (v + 1) hnext (by omega)
          have hval1 : valFun (v + 1) = y ⟨(v + 1).1 - (k - 1), by omega⟩ := by
            change Sum.elim e y (tag (v + 1)) = _
            rw [htag1, Sum.elim_inr]
          rw [hval1] at hlt
          have hmono : y b < y ⟨(v + 1).1 - (k - 1), by omega⟩ := by
            apply y.strictMono
            change b.1 < (v + 1).1 - (k - 1)
            omega
          omega
  · intro hx
    have hx_img : x ∈ Finset.univ.image e := (Finset.image_orderEmbOfFin_univ S hcard).symm ▸ hx
    rcases Finset.mem_image.mp hx_img with ⟨j, _, rfl⟩
    by_cases hj : j.1 = k - 1
    · have hj_eq : j = ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := Fin.ext hj
      subst hj_eq
      refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · rw [hlab]
        change Sum.elim e y (tag ⟨n - 1, by omega⟩) = _
        rw [htag_last, Sum.elim_inl]
      · intro w hadj
        rw [hlab, hlab]
        change Sum.elim e y (tag w) < Sum.elim e y (tag ⟨n - 1, by omega⟩)
        rw [htag_last, Sum.elim_inl, hlast]
        have hne : w ≠ ⟨n - 1, by omega⟩ := hadj.ne.symm
        have hw1 : w.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        rcases htw : tag w with a | b
        · rw [Sum.elim_inl]
          rcases htag_inl htw with ⟨hw_last, _⟩ | ⟨_, _, _, ha_lt⟩
          · exact False.elim (hw1 hw_last)
          · have halt : a < ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := Fin.mk_lt_mk.mpr ha_lt
            exact (e.strictMono halt).trans_eq hlast
        · rw [Sum.elim_inr]
          exact hy_lt_n b
    · have hj_lt : j.1 + 1 < k := by omega
      let v : Fin n := ⟨2 * j.1 + 1, by omega⟩
      refine ⟨v, ?_, ?_⟩
      · rw [hlab]
        change Sum.elim e y (tag v) = e j
        rw [htag_odd v (by dsimp [v]; omega) (by dsimp [v]; omega) (by dsimp [v]; omega),
          Sum.elim_inl]
        exact congrArg e (Fin.ext (by dsimp [v]; omega))
      · intro w hadj
        have hv_val : labelVal lam v = e j := by
          rw [hlab]
          change Sum.elim e y (tag v) = e j
          rw [htag_odd v (by dsimp [v]; omega) (by dsimp [v]; omega) (by dsimp [v]; omega),
            Sum.elim_inl]
          exact congrArg e (Fin.ext (by dsimp [v]; omega))
        rw [hv_val]
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hw
        · have hv1_val : (v + 1).1 = 2 * j.1 + 2 := by
            rw [hv_add_one v (by dsimp [v]; omega)]
          have hw_val : labelVal lam (v + 1) = y ⟨j.1 + 1, by omega⟩ := by
            rw [hlab]
            change Sum.elim e y (tag (v + 1)) = _
            by_cases h2 : (v + 1).1 < 2 * (k - 1)
            · rw [htag_even (v + 1) (by omega) h2 (by omega), Sum.elim_inr]
              exact congrArg y (Fin.ext (by dsimp; omega))
            · rw [htag_tail (v + 1) (by omega) h2, Sum.elim_inr]
              exact congrArg y (Fin.ext (by dsimp; omega))
          rw [hw_val]
          exact hy_lt_e j.1 hj_lt
        · have hv_eq : w = ⟨2 * j.1, by omega⟩ := by
            ext
            dsimp
            have h1 := congrArg Fin.val hw
            by_cases hw_lt : w.1 + 1 < n
            · rw [hv_add_one w hw_lt] at h1
              dsimp [v] at h1; omega
            · have hwn : w.1 + 1 = n := by omega
              have hval_add : (w + 1).1 = 0 := by
                rw [Fin.val_add, h1val, hwn, Nat.mod_self]
              rw [hval_add] at h1
              dsimp [v] at h1
              omega
          rw [hv_eq]
          have hw_val : labelVal lam ⟨2 * j.1, by omega⟩ = y ⟨j.1, by omega⟩ := by
            rw [hlab]
            change Sum.elim e y (tag ⟨2 * j.1, by omega⟩) = _
            rw [htag_even ⟨2 * j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega), Sum.elim_inr]
            exact congrArg y (Fin.ext (by dsimp; omega))
          rw [hw_val]
          have hym : y ⟨j.1, by omega⟩ < y ⟨j.1 + 1, by omega⟩ :=
            y.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
          exact lt_trans hym (hy_lt_e j.1 hj_lt)

/-- Gap-count characterization of pinnacle sets of the cycle graph `C_n` (`3 ≤ n`). -/
theorem isPinnacleSet_cycleGraph_iff_gapCount {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) S ↔
      (∀ i : Fin k, i.1 + 1 < k →
        i.1 + 2 ≤ gapCount n S (S.orderEmbOfFin hcard i)) ∧
      S.orderEmbOfFin hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n := by
  constructor
  · rintro ⟨lam, rfl⟩
    let S := pinnacleSet (SimpleGraph.cycleGraph n) lam
    let e := S.orderEmbOfFin hcard
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hlast_mem : n ∈ S := by
      rw [← Fintype.card_fin n]
      exact card_mem_pinnacleSet (SimpleGraph.cycleGraph n) lam
    have hlast_eq : e ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n := by
      rw [Finset.orderEmbOfFin_last hcard hk1]
      apply le_antisymm
      · exact (Finset.mem_Icc.mp (hsub (S.max'_mem _))).2
      · exact S.le_max' n hlast_mem
    refine ⟨fun i hi ↦ ?_, hlast_eq⟩
    by_contra hnot
    have hgap_le : gapCount (Fintype.card (Fin n)) S (e i) ≤ i.1 + 1 := by
      rw [Fintype.card_fin]
      dsimp only [S, e]
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hnot_acyc := gapping_lemma (SimpleGraph.cycleGraph (m + 3)) lam hcard i hgap_le
      (fun j _ v _ ↦ le_of_eq (SimpleGraph.cycleGraph_degree_three_le (v := v)).symm)
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot_acyc
    rcases hnot_acyc with ⟨u, c, hc⟩
    have hlen_le : ∀ x ∈ (c.map (SimpleGraph.Embedding.induce _).toHom).support,
        x + 1 ∈ (c.map (SimpleGraph.Embedding.induce _).toHom).support := by
      let c' := c.map (SimpleGraph.Embedding.induce _).toHom
      have hc' : c'.IsCycle :=
        hc.map (SimpleGraph.Embedding.induce (G := SimpleGraph.cycleGraph (m + 3)) _).injective
      intro x hx
      let cx := c'.rotate x hx
      have hcx : cx.IsCycle := hc'.rotate hx
      have hadj1 : (SimpleGraph.cycleGraph (m + 3)).Adj x (x + 1) :=
        TauCeti.cycleGraph_adj_add_one hn x
      have hadj2 : (SimpleGraph.cycleGraph (m + 3)).Adj x cx.snd :=
        cx.adj_snd hcx.not_nil
      have hadj3 : (SimpleGraph.cycleGraph (m + 3)).Adj x cx.penultimate :=
        (cx.adj_penultimate hcx.not_nil).symm
      have htri := TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hadj1 hadj2 hadj3
      have hne : cx.snd ≠ cx.penultimate := hcx.snd_ne_penultimate
      have hsnd_mem : cx.snd ∈ c'.support :=
        (c'.mem_support_rotate_iff x hx).mp (cx.getVert_mem_support 1)
      have hpen_mem : cx.penultimate ∈ c'.support :=
        (c'.mem_support_rotate_iff x hx).mp (cx.getVert_mem_support (cx.length - 1))
      rcases htri with h | h | h
      · exact h ▸ hsnd_mem
      · exact False.elim (hne h)
      · exact h.symm ▸ hpen_mem
    let c' := c.map (SimpleGraph.Embedding.induce _).toHom
    have hstep : ∀ t : ℕ, u.1 + ⟨t % (m + 3), Nat.mod_lt _ (by omega)⟩ ∈ c'.support := by
      intro t
      induction t with
      | zero => simpa using c'.start_mem_support
      | succ t ih =>
        have h := hlen_le _ ih
        have hadd : (⟨(t + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            ⟨t % (m + 3), Nat.mod_lt _ (by omega)⟩ + 1 := by
          ext
          simp [Fin.val_add, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
        rw [hadd, ← add_assoc]
        exact h
    let z := vertexOfLabel lam (by omega : 1 ≤ m + 3) (by rw [Fintype.card_fin])
    have hz_mem : z ∈ c'.support := by
      have h := hstep (z - u.1).1
      have hcast : (⟨(z - u.1).1 % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
          z - u.1 := Fin.ext (Nat.mod_eq_of_lt (z - u.1).isLt)
      rwa [hcast, add_sub_cancel] at h
    rw [SimpleGraph.Walk.support_map] at hz_mem
    rcases List.mem_map.mp hz_mem with ⟨w, _, hw_eq⟩
    have hw_le : labelVal lam w.1 ≤ e i := w.2
    change w.1 = z at hw_eq
    rw [hw_eq, labelVal_vertexOfLabel] at hw_le
    have hilt : i < ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := Fin.mk_lt_mk.mpr (by omega)
    have hlt := e.strictMono hilt
    rw [hlast_eq] at hlt
    omega
  · rintro ⟨hgap, hlast⟩
    exact isPinnacleSet_cycleGraph_of_gapCount hn hk1 hkn hsub hcard hgap hlast

/-- Value characterization of pinnacle sets of the cycle graph `C_n` (`3 ≤ n`):
`S` is a pinnacle set iff `s_i ≥ 2 * (i + 1) + 1` for all `i + 1 < k` and `s_{k-1} = n`. -/
theorem isPinnacleSet_cycleGraph_iff {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) S ↔
      (∀ i : Fin k, i.1 + 1 < k → 2 * (i.1 + 1) + 1 ≤ S.orderEmbOfFin hcard i) ∧
      S.orderEmbOfFin hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n := by
  rw [isPinnacleSet_cycleGraph_iff_gapCount hn hk1 hkn hsub hcard]
  refine and_congr_left fun _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [gapCount_orderEmbOfFin hsub hcard i]
  constructor <;> omega

end CycleGraphs

end Papers.arxiv_2406_19562

