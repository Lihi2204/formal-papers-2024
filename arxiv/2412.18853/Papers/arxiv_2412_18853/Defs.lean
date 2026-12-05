module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Arithmetic Lemmas for Generalized Turán Problems

Foundational definitions (`IsCycleMatchingFree`, `cliqueCount`, `genTuranNum`, `IsExtremalGraph`,
`cliqueNbrs`, `cliqueDeg`, `switchVertex`, `tau`, `hConst`, `gVal`, `T1`, `T2`, and
`StarBlockData`) and arithmetic/binomial lemmas for Xiamiao Zhao and Mei Lu, *Generalized Turán
problems for a matching and long cycles* (`arXiv:2412.18853`). All results in this module are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset


/-- `G` is `{C_{≥ a}, M_{s+1}}`-free if it has no cycle of length `≥ a` and `ν(G) ≤ s`. -/
def IsCycleMatchingFree {V : Type*} (G : SimpleGraph V) (a s : ℕ) : Prop :=
  G.IsLongCycleFree a ∧ G.matchingNumber ≤ s

/-- Definitional expansion of `IsCycleMatchingFree`. -/
theorem isCycleMatchingFree_def {V : Type*} (G : SimpleGraph V) (a s : ℕ) :
    IsCycleMatchingFree G a s ↔ G.IsLongCycleFree a ∧ G.matchingNumber ≤ s := by rfl

/-- Characterization of `IsCycleMatchingFree`. -/
@[simp] theorem isCycleMatchingFree_iff {V : Type*} {G : SimpleGraph V} {a s : ℕ} :
    IsCycleMatchingFree G a s ↔ G.IsLongCycleFree a ∧ G.matchingNumber ≤ s := by rfl

/-- The empty graph is `{C_{≥ a}, M_{s+1}}`-free for all `a` and `s`. -/
theorem isCycleMatchingFree_bot (V : Type*) (a s : ℕ) :
    IsCycleMatchingFree (⊥ : SimpleGraph V) a s :=
  ⟨SimpleGraph.isLongCycleFree_bot a, by rw [SimpleGraph.matchingNumber_bot]; exact Nat.zero_le s⟩

/-- Monotonicity of `IsCycleMatchingFree` with respect to graph inclusion. -/
theorem IsCycleMatchingFree.of_le {V : Type*} [Finite V] {G H : SimpleGraph V} {a s : ℕ}
    (hGH : G ≤ H) (hH : IsCycleMatchingFree H a s) : IsCycleMatchingFree G a s :=
  ⟨hH.1.of_le hGH, le_trans (SimpleGraph.matchingNumber_mono hGH) hH.2⟩

/-- Monotonicity of `IsCycleMatchingFree` in the parameters `a` and `s`. -/
theorem IsCycleMatchingFree.mono {V : Type*} {G : SimpleGraph V} {a a' s s' : ℕ}
    (ha : a ≤ a') (hs : s ≤ s') (hG : IsCycleMatchingFree G a s) :
    IsCycleMatchingFree G a' s' := ⟨hG.1.mono ha, le_trans hG.2 hs⟩

private theorem iso_isLongCycleFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {a : ℕ} : G.IsLongCycleFree a ↔ H.IsLongCycleFree a := by
  rw [SimpleGraph.isLongCycleFree_def, SimpleGraph.isLongCycleFree_def]
  exact ⟨fun hG _ c hc ↦ by
      simpa [SimpleGraph.Walk.length_map] using hG (c.map e.symm.toHom) (hc.map e.symm.injective),
    fun hH _ c hc ↦ by
      simpa [SimpleGraph.Walk.length_map] using hH (c.map e.toHom) (hc.map e.injective)⟩

/-- Graph isomorphisms preserve `IsCycleMatchingFree`. -/
theorem Iso.isCycleMatchingFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {a s : ℕ} : IsCycleMatchingFree G a s ↔ IsCycleMatchingFree H a s := by
  rw [isCycleMatchingFree_def, isCycleMatchingFree_def, iso_isLongCycleFree_iff e,
    e.matchingNumber_eq]

/-- The number of `r`-cliques in a finite graph `G`. -/
def cliqueCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : ℕ := (G.cliqueFinset r).card

/-- Definitional expansion of `cliqueCount`. -/
theorem cliqueCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : cliqueCount G r = (G.cliqueFinset r).card := by rfl

/-- Simplification of `cliqueCount` to `(G.cliqueFinset r).card`. -/
@[simp] theorem cliqueCount_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : cliqueCount G r = (G.cliqueFinset r).card := by rfl

private lemma iso_map_isNClique {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ ≃g G₂) {r : ℕ} {t : Finset A} (ht : G₁.IsNClique r t) :
    G₂.IsNClique r (t.map f.toEquiv.toEmbedding) :=
  ⟨fun _ hx _ hy hxy ↦ by
    obtain ⟨_, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨_, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact f.map_adj_iff.mpr (ht.1 hu hv fun h ↦ hxy (by simp [h])), by simp [ht.2]⟩

/-- Graph isomorphisms preserve the number of `r`-cliques. -/
theorem Iso.card_cliqueFinset_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (r : ℕ) :
    (G.cliqueFinset r).card = (H.cliqueFinset r).card :=
  Finset.card_bij (fun t _ ↦ t.map e.toEquiv.toEmbedding)
    (fun _ ht ↦ SimpleGraph.mem_cliqueFinset_iff.mpr
      (iso_map_isNClique e (SimpleGraph.mem_cliqueFinset_iff.mp ht)))
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h)
    (fun t ht ↦ ⟨t.map e.symm.toEquiv.toEmbedding,
      SimpleGraph.mem_cliqueFinset_iff.mpr
        (iso_map_isNClique e.symm (SimpleGraph.mem_cliqueFinset_iff.mp ht)),
      by ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
         exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by simpa [← h] using ha,
           fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, by simp⟩⟩⟩)

private def turanSet (n r a s : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    IsCycleMatchingFree G a s ∧ (G.cliqueFinset r).card = m}

private lemma turanSet_nonempty (n r a s : ℕ) : (turanSet n r a s).Nonempty :=
  ⟨((⊥ : SimpleGraph (Fin n)).cliqueFinset r).card,
    ⊥, inferInstance, isCycleMatchingFree_bot (Fin n) a s, rfl⟩

private lemma turanSet_bddAbove (n r a s : ℕ) : BddAbove (turanSet n r a s) := by
  refine ⟨n.choose r, ?_⟩; rintro _ ⟨G, _, _, rfl⟩
  rw [← SimpleGraph.card_cliqueFinsetOn_univ G r]
  simpa using SimpleGraph.card_cliqueFinsetOn_le G (Finset.univ : Finset (Fin n)) r

/-- The generalized Turán number $\mathrm{ex}(n, K_r, \{C_{\ge a}, M_{s+1}\})$. -/
noncomputable def genTuranNum (n r a s : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    IsCycleMatchingFree G a s ∧ (G.cliqueFinset r).card = m}

/-- Definitional expansion of `genTuranNum`. -/
theorem genTuranNum_def (n r a s : ℕ) :
    genTuranNum n r a s =
      sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        IsCycleMatchingFree G a s ∧ (G.cliqueFinset r).card = m} := by rfl

/-- Characterization of upper bounds on `genTuranNum`. -/
theorem genTuranNum_le_iff {n r a s M : ℕ} :
    genTuranNum n r a s ≤ M ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsCycleMatchingFree G a s → (G.cliqueFinset r).card ≤ M := by
  rw [genTuranNum_def]; change sSup (turanSet n r a s) ≤ M ↔ _
  rw [csSup_le_iff (turanSet_bddAbove n r a s) (turanSet_nonempty n r a s)]
  exact ⟨fun h G _ hG ↦ h _ ⟨G, inferInstance, hG, rfl⟩, fun h _ ⟨G, _, hG, hm⟩ ↦ hm ▸ h G hG⟩

/-- Every `{C_{≥ a}, M_{s+1}}`-free graph on any finite vertex type has at most
`genTuranNum (Fintype.card V) r a s` cliques of size `r`. -/
theorem card_cliqueFinset_le_genTuranNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r a s : ℕ} (hG : IsCycleMatchingFree G a s) :
    (G.cliqueFinset r).card ≤ genTuranNum (Fintype.card V) r a s := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  have instG' : DecidableRel G'.Adj := fun x y ↦
    decidable_of_iff (G.Adj (e.symm x) (e.symm y)) Iff.rfl
  let iso : G' ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have hG' : IsCycleMatchingFree G' a s := (Iso.isCycleMatchingFree_iff iso).mpr hG
  rw [← @Iso.card_cliqueFinset_eq _ _ _ _ _ _ G' G instG' _ iso r, genTuranNum_def]
  exact le_csSup (turanSet_bddAbove (Fintype.card V) r a s) ⟨G', instG', hG', rfl⟩

/-- `G` is extremal if it is `{C_{≥ a}, M_{s+1}}`-free and attains `genTuranNum`. -/
def IsExtremalGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r a s : ℕ) : Prop :=
  IsCycleMatchingFree G a s ∧ (G.cliqueFinset r).card = genTuranNum (Fintype.card V) r a s

/-- Definitional expansion of `IsExtremalGraph`. -/
theorem isExtremalGraph_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r a s : ℕ) :
    IsExtremalGraph G r a s ↔
      IsCycleMatchingFree G a s ∧ (G.cliqueFinset r).card = genTuranNum (Fintype.card V) r a s :=
  by rfl

/-- Characterization of `IsExtremalGraph`. -/
@[simp] theorem isExtremalGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a s : ℕ} :
    IsExtremalGraph G r a s ↔
      IsCycleMatchingFree G a s ∧ (G.cliqueFinset r).card = genTuranNum (Fintype.card V) r a s :=
  by rfl

/-- For every `n, r, a, s`, there exists an extremal graph on `Fin n`. -/
theorem exists_isExtremalGraph (n r a s : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsExtremalGraph G r a s := by
  obtain ⟨G, inst, hG, hcard⟩ :=
    genTuranNum_def n r a s ▸ Nat.sSup_mem (turanSet_nonempty n r a s) (turanSet_bddAbove n r a s)
  exact ⟨G, inst, hG, by simpa [Fintype.card_fin] using hcard⟩

/-- Graph isomorphisms preserve `IsExtremalGraph`. -/
theorem Iso.isExtremalGraph_iff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) {r a s : ℕ} :
    IsExtremalGraph G r a s ↔ IsExtremalGraph H r a s := by
  rw [isExtremalGraph_def, isExtremalGraph_def, Iso.isCycleMatchingFree_iff e,
    Iso.card_cliqueFinset_eq e r, Fintype.card_congr e.toEquiv]

/-! ### Section 2: Clique-Degree and Clique-Neighborhood -/

/-- The family $N_X^r(v)$ of $(r-1)$-cliques in $X$ whose vertices are all adjacent to $v$. -/
def cliqueNbrs {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r : ℕ) (v : V) : Finset (Finset V) :=
  (X.powersetCard (r - 1)).filter fun U : Finset V ↦
    (∀ u ∈ U, G.Adj v u) ∧ G.IsClique (U : Set V)

/-- Definitional expansion of `cliqueNbrs`. -/
theorem cliqueNbrs_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r : ℕ) (v : V) :
    cliqueNbrs G X r v =
      (X.powersetCard (r - 1)).filter fun U : Finset V ↦
        (∀ u ∈ U, G.Adj v u) ∧ G.IsClique (U : Set V) := by rfl

/-- Membership characterization for `cliqueNbrs`. -/
@[simp] theorem mem_cliqueNbrs_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X U : Finset V} {r : ℕ} {v : V} :
    U ∈ cliqueNbrs G X r v ↔
      U ⊆ X ∧ U.card = r - 1 ∧ (∀ u ∈ U, G.Adj v u) ∧ G.IsClique (U : Set V) := by
  simp only [cliqueNbrs_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- The $r$-clique degree $d_X^r(v) = |N_X^r(v)|$. -/
def cliqueDeg {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r : ℕ) (v : V) : ℕ := (cliqueNbrs G X r v).card

/-- Definitional expansion of `cliqueDeg`. -/
theorem cliqueDeg_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r : ℕ) (v : V) : cliqueDeg G X r v = (cliqueNbrs G X r v).card := by rfl

/-- For `r ≥ 1`, `cliqueDeg G X r v` equals the number of `r`-cliques in `insert v X`
containing `v`. -/
theorem cliqueDeg_eq_card_cliqueFinsetOn_filter {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X : Finset V} {r : ℕ} {v : V} (hr : 1 ≤ r) :
    cliqueDeg G X r v = ((G.cliqueFinsetOn (insert v X) r).filter fun T ↦ v ∈ T).card := by
  rw [cliqueDeg_def]
  refine Finset.card_bij (fun U _ ↦ insert v U) (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_)
    (fun T hT ↦ ?_)
  · obtain ⟨hUX, hcard, hadj, hclq⟩ := mem_cliqueNbrs_iff.mp hU
    have hvU : v ∉ U := fun hv ↦ G.loopless.irrefl v (hadj v hv)
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinsetOn_iff]
    refine ⟨⟨Finset.insert_subset_insert v hUX, fun x hx y hy hxy ↦ ?_,
      by rw [Finset.card_insert_of_notMem hvU, hcard]; omega⟩, Finset.mem_insert_self v U⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hadj y hy
    · exact (hadj x hx).symm
    · exact hclq hx hy hxy
  · have hv₁ : v ∉ U₁ := fun hv ↦ G.loopless.irrefl v ((mem_cliqueNbrs_iff.mp hU₁).2.2.1 v hv)
    have hv₂ : v ∉ U₂ := fun hv ↦ G.loopless.irrefl v ((mem_cliqueNbrs_iff.mp hU₂).2.2.1 v hv)
    rw [← Finset.erase_insert hv₁, ← Finset.erase_insert hv₂, heq]
  · rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinsetOn_iff] at hT
    obtain ⟨⟨hTsub, hTclq, hTcard⟩, hvT⟩ := hT
    refine ⟨T.erase v, mem_cliqueNbrs_iff.mpr ⟨fun u hu ↦
      (Finset.mem_insert.mp (hTsub (Finset.mem_erase.mp hu).2)).elim
        (fun h ↦ ((Finset.mem_erase.mp hu).1 h).elim) id,
      by rw [Finset.card_erase_of_mem hvT, hTcard],
      fun u hu ↦ hTclq hvT (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1.symm,
      hTclq.subset (Finset.coe_subset.mpr (Finset.erase_subset v T))⟩, Finset.insert_erase hvT⟩

/-- For `r ≥ 1`, `cliqueDeg G Finset.univ r v` equals the number of `r`-cliques containing `v`. -/
theorem cliqueDeg_univ_eq_card_cliqueFinset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {v : V} (hr : 1 ≤ r) :
    cliqueDeg G Finset.univ r v = ((G.cliqueFinset r).filter fun T ↦ v ∈ T).card := by
  rw [cliqueDeg_eq_card_cliqueFinsetOn_filter G hr, Finset.insert_eq_of_mem (Finset.mem_univ v),
    SimpleGraph.cliqueFinsetOn_univ]

private lemma cliqueNbrs_eq_filter_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (r : ℕ) (v : V) :
    cliqueNbrs G X r v =
      ((G.neighborFinset v ∩ X).powersetCard (r - 1)).filter fun U : Finset V ↦
        G.IsClique (U : Set V) := by
  ext U; simp only [mem_cliqueNbrs_iff, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨hUX, hc, ha, hq⟩ ↦ ⟨⟨fun u hu ↦ ⟨ha u hu, hUX hu⟩, hc⟩, hq⟩,
    fun ⟨⟨hs, hc⟩, hq⟩ ↦ ⟨fun u hu ↦ (hs hu).2, hc, fun u hu ↦ (hs hu).1, hq⟩⟩

/-- Upper bound on the `r`-clique degree in terms of the number of neighbors in `X`. -/
theorem cliqueDeg_le_choose {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (r : ℕ) (v : V) :
    cliqueDeg G X r v ≤ (G.neighborFinset v ∩ X).card.choose (r - 1) := by
  rw [cliqueDeg_def, cliqueNbrs_eq_filter_neighborFinset]
  exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_powersetCard])

/-- If `d^r(v) > a₀.choose (r - 1)`, then `G.degree v ≥ a₀ + 1`. -/
theorem add_one_le_degree_of_choose_lt_cliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r a₀ : ℕ} {v : V}
    (h : a₀.choose (r - 1) < cliqueDeg G Finset.univ r v) : a₀ + 1 ≤ G.degree v := by
  by_contra hlt; have h1 := cliqueDeg_le_choose G Finset.univ r v
  rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := Nat.choose_le_choose (r - 1) (show G.degree v ≤ a₀ by omega); omega

private lemma choose_lt_choose_of_lt {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hmn : m < n) :
    m.choose k < n.choose k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 := Nat.choose_le_choose (k' + 1) (show m ≤ n' by omega)
  have h2 : 0 < n'.choose k' := Nat.choose_pos (by omega)
  rw [Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one]; omega

/-- Equality characterization for `cliqueDeg_le_choose`: for `r ≥ 3`, `r - 1 ≤ a₀`, and
`|(N(v) ∩ X)| ≤ a₀`, `d_X^r(v) = a₀.choose (r - 1)` iff `|N(v) ∩ X| = a₀` and `N(v) ∩ X` is a
clique. -/
theorem cliqueDeg_eq_choose_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X : Finset V} {r a₀ : ℕ} {v : V} (hr : 3 ≤ r) (ha : r - 1 ≤ a₀)
    (hdeg : (G.neighborFinset v ∩ X).card ≤ a₀) :
    cliqueDeg G X r v = a₀.choose (r - 1) ↔
      (G.neighborFinset v ∩ X).card = a₀ ∧
        G.IsClique ((G.neighborFinset v ∩ X : Finset V) : Set V) := by
  rw [cliqueDeg_def, cliqueNbrs_eq_filter_neighborFinset]
  set S : Finset V := G.neighborFinset v ∩ X
  refine ⟨fun heq ↦ ?_, fun ⟨hcard, hclq⟩ ↦ by
    rw [Finset.filter_eq_self.mpr fun U hU ↦
      hclq.subset (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hU).1),
      Finset.card_powersetCard, hcard]⟩
  have hle1 : ((S.powersetCard (r - 1)).filter fun U : Finset V ↦
      G.IsClique (U : Set V)).card ≤ S.card.choose (r - 1) :=
    le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_powersetCard])
  have hcard : S.card = a₀ := by
    by_contra hne
    have := choose_lt_choose_of_lt (k := r - 1) (by omega) ha (lt_of_le_of_ne hdeg hne); omega
  refine ⟨hcard, fun x hx y hy hxy ↦ ?_⟩
  have hfilt_eq : (S.powersetCard (r - 1)).filter (fun U : Finset V ↦ G.IsClique (U : Set V)) =
      S.powersetCard (r - 1) := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [Finset.card_powersetCard, hcard, heq])
  simp only [Finset.mem_coe] at hx hy
  have hsub : ({x, y} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff, hx, hy]
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq (s := S \ {x, y}) (n := r - 3) (by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy, hcard]; omega)
  have hxW : x ∉ W := fun h ↦ by have := hWsub h; simp at this
  have hyW : y ∉ W := fun h ↦ by have := hWsub h; simp at this
  have hUmem : insert x (insert y W) ∈ S.powersetCard (r - 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx (Finset.insert_subset hy
      (fun z hz ↦ (Finset.mem_sdiff.mp (hWsub hz)).1)),
      by rw [Finset.card_insert_of_notMem (by simp [hxy, hxW]),
          Finset.card_insert_of_notMem hyW, hWcard]; omega⟩
  rw [← hfilt_eq, Finset.mem_filter] at hUmem; exact hUmem.2 (by simp) (by simp) hxy

/-- For `r = 2`, the clique degree `d_X^2(v)` equals `|N(v) ∩ X|`. -/
@[simp] theorem cliqueDeg_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (v : V) :
    cliqueDeg G X 2 v = (G.neighborFinset v ∩ X).card := by
  rw [cliqueDeg_def, cliqueNbrs_eq_filter_neighborFinset, show 2 - 1 = 1 from rfl,
    Finset.filter_eq_self.mpr fun U hU ↦ by
      obtain ⟨_, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hU).2; simp,
    Finset.card_powersetCard, Nat.choose_one_right]

/-- Decomposition of the number of `r`-cliques when `I` is an independent set whose neighbors all
lie in `X`. -/
theorem card_cliqueFinset_eq_add_sum_cliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X I : Finset V} {r : ℕ} (hr : 1 ≤ r)
    (hI : G.IsIndepSet (I : Set V)) (hN : ∀ y ∈ I, ∀ u, G.Adj y u → u ∈ X) :
    (G.cliqueFinset r).card =
      (G.cliqueFinsetOn (Finset.univ \ I) r).card + ∑ y ∈ I, cliqueDeg G X r y := by
  rw [← Finset.card_filter_add_card_filter_not (s := G.cliqueFinset r) (p := fun T ↦ Disjoint T I)]
  congr 1
  · congr 1; ext T; simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.mem_cliqueFinsetOn_iff, Finset.subset_sdiff, Finset.subset_univ, true_and]
    exact and_comm
  · have hbi : ((G.cliqueFinset r).filter fun T ↦ ¬ Disjoint T I) =
        I.biUnion fun y ↦ (G.cliqueFinset r).filter fun T ↦ y ∈ T := by
      ext T; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.not_disjoint_iff]
      exact ⟨fun ⟨hT, y, hyT, hyI⟩ ↦ ⟨y, hyI, hT, hyT⟩, fun ⟨y, hyI, hT, hyT⟩ ↦ ⟨hT, y, hyT, hyI⟩⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [cliqueDeg_eq_card_cliqueFinsetOn_filter G hr]; congr 1; ext T
      simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
        SimpleGraph.mem_cliqueFinsetOn_iff]
      refine ⟨fun ⟨hT, hyT⟩ ↦ ⟨⟨fun u hu ↦ ?_, hT⟩, hyT⟩, fun ⟨⟨_, hT⟩, hyT⟩ ↦ ⟨hT, hyT⟩⟩
      exact if huy : u = y then huy ▸ Finset.mem_insert_self y X
        else Finset.mem_insert_of_mem (hN y hy u (hT.1 hyT hu (Ne.symm huy)))
    · intro y₁ hy₁ y₂ hy₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro T hT₁ hT₂; rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hT₁ hT₂
      exact hI hy₁ hy₂ hne (hT₁.1.1 hT₁.2 hT₂.2 hne)

/-! ### Section 3: Vertex Switching -/

/-- Vertex switching $G[v \to A]$: replace all edges incident to `v` with edges between `v` and
`A \ {v}`, leaving all other edges unchanged. -/
def switchVertex {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) (A : Finset V) :
    SimpleGraph V where
  Adj x y := if x = v then y ∈ A ∧ y ≠ v else if y = v then x ∈ A ∧ x ≠ v else G.Adj x y
  symm := ⟨fun x y h ↦ by
    by_cases hx : x = v
    · subst hx; simp only [ite_true] at h; simp [h.2, h.1]
    · by_cases hy : y = v
      · subst hy; simp only [hx, ite_false, ite_true] at h; simp [h.1, h.2]
      · simp only [hx, hy, ite_false] at h ⊢; exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    by_cases hx : x = v; · subst hx; simp at h
    · simp only [hx, ite_false] at h; exact G.loopless.irrefl x h⟩

/-- Definitional expansion of adjacency in `switchVertex`. -/
theorem switchVertex_adj_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    (A : Finset V) (x y : V) :
    (switchVertex G v A).Adj x y ↔
      if x = v then y ∈ A ∧ y ≠ v else if y = v then x ∈ A ∧ x ≠ v else G.Adj x y := by rfl

/-- Decidability of adjacency in `switchVertex G v A`. -/
instance instDecidableRelSwitchVertexAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (A : Finset V) : DecidableRel (switchVertex G v A).Adj :=
  fun x y ↦ decidable_of_iff _ (switchVertex_adj_def G v A x y).symm

/-- Adjacency to `v` on the left in `switchVertex G v A`. -/
@[simp] theorem switchVertex_adj_left {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {A : Finset V} {x : V} : (switchVertex G v A).Adj v x ↔ x ∈ A ∧ x ≠ v := by
  simp [switchVertex_adj_def]

/-- Adjacency to `v` on the right in `switchVertex G v A`. -/
@[simp] theorem switchVertex_adj_right {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {A : Finset V} {x : V} : (switchVertex G v A).Adj x v ↔ x ∈ A ∧ x ≠ v := by
  rw [SimpleGraph.adj_comm, switchVertex_adj_left]

/-- Adjacency between two vertices distinct from `v` is unchanged by `switchVertex G v A`. -/
theorem switchVertex_adj_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {A : Finset V} {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (switchVertex G v A).Adj x y ↔ G.Adj x y := by simp [switchVertex_adj_def, hx, hy]

/-- Exact `r`-clique count formula under vertex switching onto a clique `A` not containing `v`. -/
theorem card_cliqueFinset_switchVertex_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {A : Finset V} {r : ℕ}
    (hv : v ∉ A) (hA : G.IsClique (A : Set V)) (hr : 1 ≤ r) :
    ((switchVertex G v A).cliqueFinset r).card + cliqueDeg G Finset.univ r v =
      (G.cliqueFinset r).card + A.card.choose (r - 1) := by
  let H := switchVertex G v A
  have hsplitG :=
    Finset.card_filter_add_card_filter_not (s := G.cliqueFinset r) (p := fun T ↦ v ∈ T)
  have hsplitH :=
    Finset.card_filter_add_card_filter_not (s := H.cliqueFinset r) (p := fun T ↦ v ∈ T)
  have hnot : (H.cliqueFinset r).filter (fun T ↦ v ∉ T) =
      (G.cliqueFinset r).filter (fun T ↦ v ∉ T) := by
    ext T
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    constructor <;> rintro ⟨⟨hclq, hcard⟩, hvT⟩ <;> refine ⟨⟨fun x hx y hy hxy ↦ ?_, hcard⟩, hvT⟩
    · exact (switchVertex_adj_of_ne (fun h ↦ hvT (by rwa [← h]))
        (fun h ↦ hvT (by rwa [← h]))).mp (hclq hx hy hxy)
    · exact (switchVertex_adj_of_ne (fun h ↦ hvT (by rwa [← h]))
        (fun h ↦ hvT (by rwa [← h]))).mpr (hclq hx hy hxy)
  have hdegG := (cliqueDeg_univ_eq_card_cliqueFinset_filter G (v := v) hr).symm
  have hdegH : ((H.cliqueFinset r).filter fun T ↦ v ∈ T).card = A.card.choose (r - 1) := by
    rw [← cliqueDeg_univ_eq_card_cliqueFinset_filter H hr, cliqueDeg_def,
      cliqueNbrs_eq_filter_neighborFinset]
    have hnbr : H.neighborFinset v ∩ Finset.univ = A := by
      ext u; simp only [Finset.inter_univ, SimpleGraph.mem_neighborFinset, H, switchVertex_adj_left]
      exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, fun h ↦ hv (h ▸ hu)⟩⟩
    have hfilt : (A.powersetCard (r - 1)).filter (fun U : Finset V ↦ H.IsClique (U : Set V)) =
        A.powersetCard (r - 1) := Finset.filter_eq_self.mpr fun U hU x hx y hy hxy ↦ by
      have hxA : x ∈ A := (Finset.mem_powersetCard.mp hU).1 hx
      have hyA : y ∈ A := (Finset.mem_powersetCard.mp hU).1 hy
      exact (switchVertex_adj_of_ne (fun h ↦ hv (by rwa [← h]))
        (fun h ↦ hv (by rwa [← h]))).mpr (hA hxA hyA hxy)
    rw [hnbr, hfilt, Finset.card_powersetCard]
  have hnot_card := congrArg Finset.card hnot; dsimp only [H] at hsplitH hdegH hnot_card; omega

/-! ### Section 4: Arithmetic Definitions and Lemmas -/

private lemma le_choose_of_pos_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) : n ≤ n.choose m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases hm1 : m = 1; · subst hm1; simp
    · by_cases hmn' : m = n; · subst hmn'; simp [Nat.choose_succ_self_right]
      · have hpos : 1 ≤ n.choose (m - 1) := Nat.choose_pos (by omega)
        have hih := ih hm (by omega); obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hpos ⊢
        omega

private lemma exists_lt_choose_succ {k r : ℕ} (hr : 2 ≤ r) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ * k.choose (r - 1) < (k₀ + 1).choose r := by
  let C := k.choose (r - 1); let k₀ := max r (r * C + 1); refine ⟨k₀, by omega, ?_⟩
  have h2 : k₀ ≤ k₀.choose (r - 1) := le_choose_of_pos_of_lt (by omega) (by omega)
  have hident : (k₀ + 1) * k₀.choose (r - 1) = (k₀ + 1).choose r * r := by
    have h := Nat.add_one_mul_choose_eq k₀ (r - 1); rwa [show r - 1 + 1 = r by omega] at h
  have h3 : r * C + 1 ≤ k₀ := le_max_right _ _
  exact lt_of_mul_lt_mul_right (show k₀ * C * r < (k₀ + 1).choose r * r by rw [← hident]; nlinarith)
    (Nat.zero_le r)

/-- The threshold $\tau_{k,r} = \min\{k_0 \ge 1 \mid k_0 \binom{k}{r-1} < \binom{k_0+1}{r}\}$. -/
noncomputable def tau (k r : ℕ) : ℕ :=
  sInf {k₀ : ℕ | 1 ≤ k₀ ∧ k₀ * k.choose (r - 1) < (k₀ + 1).choose r}

/-- Definitional expansion of `tau`. -/
theorem tau_def (k r : ℕ) :
    tau k r = sInf {k₀ : ℕ | 1 ≤ k₀ ∧ k₀ * k.choose (r - 1) < (k₀ + 1).choose r} := by rfl

/-- Defining property of `tau k r` for `r ≥ 2`. -/
theorem tau_spec {k r : ℕ} (hr : 2 ≤ r) :
    1 ≤ tau k r ∧ tau k r * k.choose (r - 1) < (tau k r + 1).choose r := by
  rw [tau_def]; obtain ⟨k₀, hk₀⟩ := exists_lt_choose_succ (k := k) hr
  exact Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ n * k.choose (r - 1) < (n + 1).choose r}) ⟨k₀, hk₀⟩

/-- Minimality of `tau k r`: for `1 ≤ k₀ < tau k r`,
`(k₀ + 1).choose r ≤ k₀ * k.choose (r - 1)`. -/
theorem choose_le_mul_of_lt_tau {k r k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hlt : k₀ < tau k r) :
    (k₀ + 1).choose r ≤ k₀ * k.choose (r - 1) := by
  rw [tau_def] at hlt; by_contra hgt
  have := Nat.sInf_le (s := {n : ℕ | 1 ≤ n ∧ n * k.choose (r - 1) < (n + 1).choose r})
    ⟨hk₀, by omega⟩; omega

/-- For every `k` and `r ≥ 2`, `k < tau k r`. -/
theorem tau_gt_k {k r : ℕ} (hr : 2 ≤ r) : k < tau k r := by
  by_contra hle; obtain ⟨hpos, hlt⟩ := tau_spec (k := k) hr
  have hident : (tau k r + 1) * (tau k r).choose (r - 1) = (tau k r + 1).choose r * r := by
    have h := Nat.add_one_mul_choose_eq (tau k r) (r - 1); rwa [show r - 1 + 1 = r by omega] at h
  have hch := Nat.choose_le_choose (r - 1) (show tau k r ≤ k by omega)
  have hmul : (tau k r + 1).choose r * r ≤ tau k r * k.choose (r - 1) * r := by
    rw [← hident]; calc (tau k r + 1) * (tau k r).choose (r - 1)
        ≤ (r * tau k r) * k.choose (r - 1) := Nat.mul_le_mul (by nlinarith) hch
      _ = tau k r * k.choose (r - 1) * r := by ring
  have := le_of_mul_le_mul_right hmul (by omega); omega

/-- For `k ≥ 1`, `tau k 2 = 2 * k`. -/
theorem tau_two {k : ℕ} (hk : 1 ≤ k) : tau k 2 = 2 * k := by
  have hge : 2 * k ≤ tau k 2 := by
    obtain ⟨hpos, hlt⟩ := tau_spec (k := k) (r := 2) (by omega)
    rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right, Nat.choose_two_right] at hlt
    have := Nat.div_mul_le_self ((tau k 2 + 1) * tau k 2) 2
    simp only [Nat.add_sub_cancel] at hlt; nlinarith
  have hle : tau k 2 ≤ 2 * k := by
    rw [tau_def]; refine Nat.sInf_le ⟨by omega, ?_⟩
    rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right, Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    rw [show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring, Nat.mul_div_right _ (by omega)]
    nlinarith
  omega

/-- Pascal-type lower bound: `(a + 1).choose r + b * a.choose (r - 1) ≤ (a + b + 1).choose r`. -/
theorem choose_add_mul_le_choose_add (a b r : ℕ) (hr : 1 ≤ r) :
    (a + 1).choose r + b * a.choose (r - 1) ≤ (a + b + 1).choose r := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ (a + b + 1) r']
    simp only [Nat.succ_eq_add_one]
    have hch := Nat.choose_le_choose r' (show a ≤ a + b + 1 by omega)
    have hmul : (b + 1) * a.choose r' = b * a.choose r' + a.choose r' := by ring
    omega

/-- For every `k' ≥ tau k r`, `k' * k.choose (r - 1) < (k' + 1).choose r`. -/
theorem lt_choose_of_tau_le {k r k' : ℕ} (hr : 2 ≤ r) (hk' : tau k r ≤ k') :
    k' * k.choose (r - 1) < (k' + 1).choose r := by
  obtain ⟨b, rfl⟩ : ∃ b, k' = tau k r + b := ⟨k' - tau k r, by omega⟩
  have hspec := (tau_spec (k := k) hr).2; have hgt : k < tau k r := tau_gt_k hr
  have hbm := Nat.mul_le_mul_left b (Nat.choose_le_choose (r - 1) (show k ≤ tau k r by omega))
  have hpas := choose_add_mul_le_choose_add (tau k r) b r (by omega)
  have hmul : (tau k r + b) * k.choose (r - 1) =
      tau k r * k.choose (r - 1) + b * k.choose (r - 1) := by ring
  omega

/-- Monotonicity of $x \mapsto \binom{x+1}{r} - x \binom{k}{r-1}$ for $x \ge \tau_{k,r}$. -/
theorem choose_sub_mul_mono_of_tau_le {k r k' b : ℕ} (hr : 2 ≤ r) (hk' : tau k r ≤ k') :
    ((k' + 1).choose r : ℤ) - (k' : ℤ) * (k.choose (r - 1) : ℤ) ≤
      ((k' + b + 1).choose r : ℤ) - ((k' + b : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) := by
  have hgt : k < tau k r := tau_gt_k hr
  have hbm := Nat.mul_le_mul_left b (Nat.choose_le_choose (r - 1) (show k ≤ k' by omega))
  have hpas := choose_add_mul_le_choose_add k' b r (by omega)
  have hint : ((k' + 1).choose r : ℤ) + (b : ℤ) * (k.choose (r - 1) : ℤ) ≤
      ((k' + b + 1).choose r : ℤ) := by
    exact_mod_cast (show (k' + 1).choose r + b * k.choose (r - 1) ≤ (k' + b + 1).choose r by omega)
  push_cast; linarith

/-- The constant term $h(r, k, s)$ in the odd-cycle generalized Turán theorem. -/
noncomputable def hConst (r k s : ℕ) : ℤ :=
  let q := (s - k) / (k - 1); let t := (s - k) % (k - 1)
  if 2 * k ≤ tau k r then
    ((k + 1).choose r : ℤ) - ((k + 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ)
  else if 2 * t + 1 < tau k r then
    (q : ℤ) * ((2 * k).choose r : ℤ) + ((k + 1).choose r : ℤ) -
      ((k + 1 + q * (2 * k - 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ)
  else
    (q : ℤ) * ((2 * k).choose r : ℤ) + ((2 * t + 2).choose r : ℤ) + ((k + 1).choose r : ℤ) -
      ((k + 1 + q * (2 * k - 1) + (2 * t + 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ)

/-- Definitional expansion of `hConst`. -/
theorem hConst_def (r k s : ℕ) :
    hConst r k s =
      let q := (s - k) / (k - 1); let t := (s - k) % (k - 1)
      if 2 * k ≤ tau k r then
        ((k + 1).choose r : ℤ) - ((k + 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ)
      else if 2 * t + 1 < tau k r then
        (q : ℤ) * ((2 * k).choose r : ℤ) + ((k + 1).choose r : ℤ) -
          ((k + 1 + q * (2 * k - 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ)
      else
        (q : ℤ) * ((2 * k).choose r : ℤ) + ((2 * t + 2).choose r : ℤ) + ((k + 1).choose r : ℤ) -
          ((k + 1 + q * (2 * k - 1) + (2 * t + 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) := by rfl

/-- Lower bound `h(r, k, s) ≥ (k + 1).choose r - (k + 1) * k.choose (r - 1)` for `r ≥ 2, k ≥ 2`. -/
theorem hConst_ge_base {r k s : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    ((k + 1).choose r : ℤ) - ((k + 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) ≤ hConst r k s := by
  rw [hConst_def]; dsimp only
  set q := (s - k) / (k - 1); set t := (s - k) % (k - 1)
  have hq : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hstep : ∀ m, tau k r ≤ m → (m : ℤ) * (k.choose (r - 1) : ℤ) ≤ ((m + 1).choose r : ℤ) :=
    fun m hm ↦ by exact_mod_cast le_of_lt (lt_choose_of_tau_le (k := k) hr hm)
  split_ifs with h1 h2
  · exact le_rfl
  · have h1z := hstep (2 * k - 1) (by omega); rw [show 2 * k - 1 + 1 = 2 * k by omega] at h1z
    push_cast; nlinarith
  · have h1z := hstep (2 * k - 1) (by omega); rw [show 2 * k - 1 + 1 = 2 * k by omega] at h1z
    have h2z := hstep (2 * t + 1) (by omega); rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega] at h2z
    push_cast at h2z ⊢; nlinarith

/-- The function $g(x, y, z)$ from the even-cycle generalized Turán theorem. -/
def gVal (k r x y z : ℕ) : ℤ :=
  (x : ℤ) * ((2 * k - 1).choose r : ℤ) + (y : ℤ) * ((2 * k - 2).choose r : ℤ) +
    (z.choose r : ℤ) + ((k + 1).choose r : ℤ) -
    ((k + 1 + x * (2 * k - 2) + y * (2 * k - 3) + (z - 1) : ℕ) : ℤ) *
      ((k - 1).choose (r - 1) : ℤ)

/-- Definitional expansion of `gVal`. -/
theorem gVal_def (k r x y z : ℕ) :
    gVal k r x y z =
      (x : ℤ) * ((2 * k - 1).choose r : ℤ) + (y : ℤ) * ((2 * k - 2).choose r : ℤ) +
        (z.choose r : ℤ) + ((k + 1).choose r : ℤ) -
        ((k + 1 + x * (2 * k - 2) + y * (2 * k - 3) + (z - 1) : ℕ) : ℤ) *
          ((k - 1).choose (r - 1) : ℤ) := by rfl

/-- The finite index set $\mathscr{T}_1$ for the even-cycle theorem. -/
def T1 (k s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (s + 1)) ×ˢ ((Finset.range (s + 1)) ×ˢ (Finset.Icc 1 (2 * k - 1)))).filter
    fun p ↦ (k - 1) * p.1 + (k - 2) * p.2.1 + (p.2.2 - 1) / 2 + k ≤ s

/-- The finite index set $\mathscr{T}_2$ for the even-cycle theorem. -/
def T2 (k s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (s + 1)) ×ˢ ((Finset.range (s + 1)) ×ˢ (Finset.Icc 1 (2 * k - 1)))).filter
    fun p ↦ (k - 1) * p.1 + (k - 2) * p.2.1 + (p.2.2 - 1) / 2 + (k - 1) ≤ s

/-- Definitional expansion of `T1`. -/
theorem T1_def (k s : ℕ) :
    T1 k s =
      ((Finset.range (s + 1)) ×ˢ ((Finset.range (s + 1)) ×ˢ (Finset.Icc 1 (2 * k - 1)))).filter
        fun p ↦ (k - 1) * p.1 + (k - 2) * p.2.1 + (p.2.2 - 1) / 2 + k ≤ s := by rfl

/-- Definitional expansion of `T2`. -/
theorem T2_def (k s : ℕ) :
    T2 k s =
      ((Finset.range (s + 1)) ×ˢ ((Finset.range (s + 1)) ×ˢ (Finset.Icc 1 (2 * k - 1)))).filter
        fun p ↦ (k - 1) * p.1 + (k - 2) * p.2.1 + (p.2.2 - 1) / 2 + (k - 1) ≤ s := by rfl

private lemma mem_T_aux {k s x y z c : ℕ} (hk : 3 ≤ k) :
    (x, y, z) ∈
      ((Finset.range (s + 1)) ×ˢ ((Finset.range (s + 1)) ×ˢ (Finset.Icc 1 (2 * k - 1)))).filter
        (fun p ↦ (k - 1) * p.1 + (k - 2) * p.2.1 + (p.2.2 - 1) / 2 + c ≤ s) ↔
      1 ≤ z ∧ z ≤ 2 * k - 1 ∧ (k - 1) * x + (k - 2) * y + (z - 1) / 2 + c ≤ s := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_, _, h1, h2⟩, hle⟩ ↦ ⟨h1, h2, hle⟩, fun ⟨h1, h2, hle⟩ ↦ ?_⟩
  have hx := Nat.le_mul_of_pos_left x (show 0 < k - 1 by omega)
  have hy := Nat.le_mul_of_pos_left y (show 0 < k - 2 by omega)
  exact ⟨⟨by omega, by omega, h1, h2⟩, hle⟩

/-- Membership characterization for `T1` when `k ≥ 3`. -/
theorem mem_T1_iff {k s x y z : ℕ} (hk : 3 ≤ k) :
    (x, y, z) ∈ T1 k s ↔
      1 ≤ z ∧ z ≤ 2 * k - 1 ∧ (k - 1) * x + (k - 2) * y + (z - 1) / 2 + k ≤ s := mem_T_aux hk

/-- Membership characterization for `T2` when `k ≥ 3`. -/
theorem mem_T2_iff {k s x y z : ℕ} (hk : 3 ≤ k) :
    (x, y, z) ∈ T2 k s ↔
      1 ≤ z ∧ z ≤ 2 * k - 1 ∧ (k - 1) * x + (k - 2) * y + (z - 1) / 2 + (k - 1) ≤ s := mem_T_aux hk

/-- `T1 k s` is nonempty whenever `k ≥ 3` and `s ≥ k`. -/
theorem T1_nonempty {k s : ℕ} (hk : 3 ≤ k) (hs : k ≤ s) : (T1 k s).Nonempty :=
  ⟨(0, 0, 1), (mem_T1_iff hk).mpr (by omega)⟩

/-- `T2 k s` is nonempty whenever `k ≥ 2` and `s ≥ k - 1`. -/
theorem T2_nonempty {k s : ℕ} (hk : 2 ≤ k) (hs : k - 1 ≤ s) : (T2 k s).Nonempty :=
  ⟨(0, 0, 1), by
    simp only [T2_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega, le_rfl, by omega⟩, by simpa using hs⟩⟩


/-! ### Section 5: Star-Block Decomposition Interface -/

/-- A star-block decomposition of a graph `G` centered at hub vertex `s₁`. -/
structure StarBlockData {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s₁ : V) where
  /-- Number of blocks in the star decomposition. -/
  h : ℕ
  /-- At least one block is present. -/
  h_pos : 1 ≤ h
  /-- The block vertex sets, with `blocks ⟨0, h_pos⟩` as the distinguished main block `B₁`. -/
  blocks : Fin h → Finset V
  /-- Every block contains the hub vertex `s₁`. -/
  s₁_mem : ∀ i, s₁ ∈ blocks i
  /-- Every block has at least two vertices. -/
  card_ge_two : ∀ i, 2 ≤ (blocks i).card
  /-- Any two distinct blocks intersect in `{s₁}`. -/
  pairwise_inter : ∀ i j, i ≠ j → blocks i ∩ blocks j = {s₁}
  /-- Every vertex lies in at least one block. -/
  cover : ∀ v : V, ∃ i, v ∈ blocks i
  /-- Every edge of `G` has both endpoints in a common block. -/
  adj_iff : ∀ u v : V, G.Adj u v → ∃ i, u ∈ blocks i ∧ v ∈ blocks i
  /-- Each `blocks i` is a genuine block of `G`. -/
  isBlock : ∀ i, G.IsBlock (blocks i : Set V)

end Papers.arxiv_2412_18853
