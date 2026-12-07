module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14528.MatroidsTutte
public import Papers.arxiv_2409_14528.MultipathBasics

/-!
# Standard Digraph Families and Section 3.2 / Section 4 Examples

This module defines the standard digraph families used throughout the paper (`linearGraph`,
`cycleGraph`, `sinkGraph`, `sourceGraph`, `bouquetGraph`, `alternatingGraph`) and formalizes:
- Example `ex:Pn` (`P(I_n)` and `P(C_n)` path posets);
- Examples `ex:linear`, `ex:cycle`, `ex:sink`, `ex:loop` (explicit uniform multipath matroids);
- The remark after Definition `defn:multipathmatroid` (`M(S_n)` and `M(I_n)` are non-isomorphic
  for `n > 1`);
- Example `ex:NonMatroid` (`A_{2m+1}`, in particular `A_3`, does not admit a multipath matroid).

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid
open scoped Graph Matroid

namespace MPDigraph

/-- The coherently oriented linear graph `I_n` on `n + 1` vertices and `n` edges (Figure 2). -/
def linearGraph (n : ℕ) : MPDigraph (Fin (n + 1)) (Fin n) where
  toMultigraph := { src := Fin.castSucc, tgt := Fin.succ }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop _ _ hs _ _ := Fin.castSucc_injective n hs

@[simp] theorem linearGraph_vertexSet (n : ℕ) : (linearGraph n).vertexSet = Set.univ := by rfl
@[simp] theorem linearGraph_edgeSet (n : ℕ) : (linearGraph n).edgeSet = Set.univ := by rfl
@[simp] theorem linearGraph_src (n : ℕ) (e : Fin n) : (linearGraph n).src e = e.castSucc := by rfl
@[simp] theorem linearGraph_tgt (n : ℕ) (e : Fin n) : (linearGraph n).tgt e = e.succ := by rfl

/-- The coherently oriented cycle graph `C_n` on `n` vertices and `n` edges (`n ≥ 1`, Figure 3). -/
def cycleGraph (n : ℕ) (hn : 1 ≤ n) : MPDigraph (Fin n) (Fin n) where
  toMultigraph :=
    { src := id
      tgt := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop _ _ hs _ _ := hs

@[simp] theorem cycleGraph_vertexSet (n : ℕ) (hn : 1 ≤ n) :
    (cycleGraph n hn).vertexSet = Set.univ := by rfl
@[simp] theorem cycleGraph_edgeSet (n : ℕ) (hn : 1 ≤ n) :
    (cycleGraph n hn).edgeSet = Set.univ := by rfl
@[simp] theorem cycleGraph_src (n : ℕ) (hn : 1 ≤ n) (e : Fin n) :
    (cycleGraph n hn).src e = e := by rfl
@[simp] theorem cycleGraph_tgt (n : ℕ) (hn : 1 ≤ n) (e : Fin n) :
    (cycleGraph n hn).tgt e = ⟨(e.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by rfl

/-- The sink graph `S_n` on `n + 1` vertices and `n` edges (`v_{i+1} → v_0`, Example 4.3). -/
def sinkGraph (n : ℕ) : MPDigraph (Fin (n + 1)) (Fin n) where
  toMultigraph := { src := Fin.succ, tgt := fun _ ↦ 0 }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop _ _ hs _ _ := Fin.succ_injective n hs

@[simp] theorem sinkGraph_vertexSet (n : ℕ) : (sinkGraph n).vertexSet = Set.univ := by rfl
@[simp] theorem sinkGraph_edgeSet (n : ℕ) : (sinkGraph n).edgeSet = Set.univ := by rfl
@[simp] theorem sinkGraph_src (n : ℕ) (e : Fin n) : (sinkGraph n).src e = e.succ := by rfl
@[simp] theorem sinkGraph_tgt (n : ℕ) (e : Fin n) : (sinkGraph n).tgt e = 0 := by rfl

/-- The source graph `S_n^{op}` on `n + 1` vertices and `n` edges (`v_0 → v_{i+1}`). -/
def sourceGraph (n : ℕ) : MPDigraph (Fin (n + 1)) (Fin n) :=
  (sinkGraph n).reverse

/-- The bouquet of `n` loops on a single vertex (Example 4.4). -/
def bouquetGraph (n : ℕ) : MPDigraph Unit (Fin n) where
  toMultigraph := { src := fun _ ↦ (), tgt := fun _ ↦ () }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop _ _ _ _ hne := absurd rfl hne

@[simp] theorem bouquetGraph_vertexSet (n : ℕ) : (bouquetGraph n).vertexSet = Set.univ := by rfl
@[simp] theorem bouquetGraph_edgeSet (n : ℕ) : (bouquetGraph n).edgeSet = Set.univ := by rfl
@[simp] theorem bouquetGraph_src (n : ℕ) (e : Fin n) : (bouquetGraph n).src e = () := by rfl
@[simp] theorem bouquetGraph_tgt (n : ℕ) (e : Fin n) : (bouquetGraph n).tgt e = () := by rfl

/-- The alternating linear graph `A_n` on `n + 1` vertices and `n` edges (`ex:NonMatroid`). -/
def alternatingGraph (n : ℕ) : MPDigraph (Fin (n + 1)) (Fin n) where
  toMultigraph :=
    { src := fun i ↦ if i.1 % 2 = 0 then i.castSucc else i.succ
      tgt := fun i ↦ if i.1 % 2 = 0 then i.succ else i.castSucc }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by
    intro i j _ _ hs ht _
    dsimp only at hs ht
    split_ifs at hs ht with hi hj hj
    · exact Fin.castSucc_injective n hs
    · have h1 := congrArg Fin.val hs
      have h2 := congrArg Fin.val ht
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · have h1 := congrArg Fin.val hs
      have h2 := congrArg Fin.val ht
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · exact Fin.succ_injective n hs

@[simp] theorem alternatingGraph_vertexSet (n : ℕ) :
    (alternatingGraph n).vertexSet = Set.univ := by rfl
@[simp] theorem alternatingGraph_edgeSet (n : ℕ) :
    (alternatingGraph n).edgeSet = Set.univ := by rfl
@[simp] theorem alternatingGraph_src (n : ℕ) (i : Fin n) :
    (alternatingGraph n).src i = if i.1 % 2 = 0 then i.castSucc else i.succ := by rfl
@[simp] theorem alternatingGraph_tgt (n : ℕ) (i : Fin n) :
    (alternatingGraph n).tgt i = if i.1 % 2 = 0 then i.succ else i.castSucc := by rfl

/-- Every subset of edges of `linearGraph n` is a multipath (`ex:Pn`, `ex:linear`). -/
theorem linearGraph_isMultipathSet (n : ℕ) (I : Set (Fin n)) :
    (linearGraph n).IsMultipathSet I := by
  classical
  refine ⟨subset_univ I, ?_, ?_, ?_⟩
  · intro e _ hst
    rw [restrictEdges_src, restrictEdges_tgt, linearGraph_src, linearGraph_tgt] at hst
    have h1 := congrArg Fin.val hst
    simp only [Fin.val_castSucc, Fin.val_succ] at h1
    omega
  · intro v _
    constructor
    · rw [outdeg_le_one_iff]; intro e₁ _ e₂ _ hs₁ hs₂
      rw [restrictEdges_src, linearGraph_src] at hs₁ hs₂
      exact Fin.castSucc_injective n (hs₁.trans hs₂.symm)
    · rw [indeg_le_one_iff]; intro e₁ _ e₂ _ ht₁ ht₂
      rw [restrictEdges_tgt, linearGraph_tgt] at ht₁ ht₂
      exact Fin.succ_injective n (ht₁.trans ht₂.symm)
  · intro C hC hCcyc
    have hex : ∃ k, ∃ v ∈ C.vertexSet, v.1 = k := by
      obtain ⟨v, hv⟩ := hCcyc.1; exact ⟨v.1, v, hv, rfl⟩
    let kmin := Nat.find hex
    obtain ⟨v, hv, hvk⟩ := Nat.find_spec hex
    have hin : 0 < C.indeg v := by rw [(hCcyc.2.2 v hv).2]; exact Nat.zero_lt_one
    obtain ⟨e, he, hte⟩ := (C.indeg_pos_iff v).mp hin
    have hs_lt : (C.src e).1 < kmin := by
      have ⟨hs, ht⟩ := hC.2.2 e he
      rw [restrictEdges_src, linearGraph_src] at hs
      rw [restrictEdges_tgt, linearGraph_tgt] at ht
      have h1 : (C.src e).1 = e.1 := congrArg Fin.val hs
      have h2 : (C.tgt e).1 = e.1 + 1 := congrArg Fin.val ht
      change (C.src e).1 < Nat.find hex
      rw [← hvk, ← hte]; omega
    exact Nat.find_min hex hs_lt ⟨C.src e, C.src_mem he, rfl⟩

/-- Example `ex:Pn` (linear part): the path poset `P(I_n)` is order-isomorphic to the Boolean
poset `Set (Fin n)`. -/
def exPnLinear (n : ℕ) : (linearGraph n).PathPoset ≃o Set (Fin n) where
  toFun := Subtype.val
  invFun := fun I ↦ ⟨I, linearGraph_isMultipathSet n I⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Example `ex:linear`: `(E(I_n), Mult(I_n))` is the uniform matroid `unif n n`. -/
theorem ex_linear_matroid (n : ℕ) :
    (unif n n).E = (linearGraph n).edgeSet ∧
      ∀ I : Set (Fin n), (unif n n).Indep I ↔ (linearGraph n).IsMultipathSet I := by
  refine ⟨by simp, fun I ↦ ?_⟩
  rw [ex_uniformMatroid_indep]
  refine ⟨fun _ ↦ linearGraph_isMultipathSet n I, fun _ ↦ ?_⟩
  have hle := Set.ncard_le_ncard (subset_univ I) Set.finite_univ
  simpa using hle

/-- In `cycleGraph n hn`, a subset `I ⊆ Fin n` is a multipath iff `I ≠ Set.univ`. -/
theorem cycleGraph_isMultipathSet_iff (n : ℕ) (hn : 1 ≤ n) (I : Set (Fin n)) :
    (cycleGraph n hn).IsMultipathSet I ↔ I ≠ Set.univ := by
  have hcyc_all : (cycleGraph n hn).IsCoherentCycleGraph := by
    refine ⟨⟨⟨0, by omega⟩, mem_univ _⟩, ?_, ?_⟩
    · rw [connected_iff_forall_reachable]
      refine ⟨⟨⟨0, by omega⟩, mem_univ _⟩, fun x y _ _ ↦ ?_⟩
      have hreach0 : ∀ k : ℕ, (hk : k < n) →
          (cycleGraph n hn).toGraph.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          exact Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact mem_univ _)
        | succ k ih =>
          intro hk
          have hstep : (cycleGraph n hn).toGraph.IsLink
              ⟨k, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
            rw [toGraph_isLink]
            refine ⟨mem_univ _, Or.inl ⟨rfl, Fin.ext ?_⟩⟩
            rw [cycleGraph_tgt]; exact Nat.mod_eq_of_lt hk
          exact (ih (by omega)).trans hstep.reachable
      exact (hreach0 x.1 x.2).symm.trans (hreach0 y.1 y.2)
    · intro v _
      constructor
      · rw [outdeg_def]
        have : (cycleGraph n hn).outEdges v = {v} := by
          ext e; simp only [mem_outEdges, cycleGraph_edgeSet, cycleGraph_src, mem_univ, true_and,
            mem_singleton_iff]
        rw [this, Set.ncard_singleton]
      · rw [indeg_def]
        let vprev : Fin n := ⟨(v.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        have hvprev : (cycleGraph n hn).tgt vprev = v := by
          ext; rw [cycleGraph_tgt]
          dsimp only [vprev]
          rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
            Nat.mod_eq_of_lt v.2]
        have : (cycleGraph n hn).inEdges v = {vprev} := by
          ext e; simp only [mem_inEdges, mem_singleton_iff]
          constructor
          · rintro ⟨_, ht⟩
            have h1 := congrArg Fin.val ht
            rw [cycleGraph_tgt] at h1
            dsimp only at h1
            apply Fin.ext
            dsimp only [vprev]
            have he := e.2; have hv := v.2
            by_cases h1e : e.1 + 1 < n
            · rw [Nat.mod_eq_of_lt h1e] at h1
              rw [← h1, show e.1 + 1 + n - 1 = e.1 + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt he]
            · have he_eq : e.1 = n - 1 := by omega
              rw [he_eq, Nat.sub_add_cancel hn, Nat.mod_self] at h1
              rw [he_eq, ← h1, zero_add, Nat.mod_eq_of_lt (by omega)]
          · rintro rfl; exact ⟨mem_univ _, hvprev⟩
        rw [this, Set.ncard_singleton]
  have hcirc : (cycleGraph n hn).IsMultipathCircuitSet Set.univ := by
    refine ⟨Subset.rfl, Or.inr (Or.inr ?_)⟩
    have hEq : (cycleGraph n hn).edgeSpan Set.univ = cycleGraph n hn := by
      apply MPDigraph.ext
      · cases hm : ((cycleGraph n hn).edgeSpan Set.univ).toMultigraph with
        | mk s t =>
          have hs : s = (cycleGraph n hn).src := funext fun e ↦
            (congrArg (fun m ↦ m.src e) hm.symm).trans (edgeSpan_src (cycleGraph n hn) Set.univ e)
          have ht : t = (cycleGraph n hn).tgt := funext fun e ↦
            (congrArg (fun m ↦ m.tgt e) hm.symm).trans (edgeSpan_tgt (cycleGraph n hn) Set.univ e)
          rw [hs, ht]
      · ext v; rw [edgeSpan_vertexSet, cycleGraph_edgeSet, inter_univ]
        simp only [cycleGraph_vertexSet, mem_univ, true_and, iff_true, mem_ofPred_eq]
        exact ⟨v, Or.inl rfl⟩
      · rw [edgeSpan_edgeSet, cycleGraph_edgeSet, inter_univ]
    rwa [hEq]
  constructor
  · intro hmp hU; subst hU
    exact not_isMultipathSet_of_circuit hcirc hmp
  · intro hne
    exact proper_subset_isMultipathSet_of_circuit hcirc
      ⟨subset_univ I, fun h ↦ hne (Subset.antisymm (subset_univ I) h)⟩

/-- Example `ex:Pn` (cycle part): the path poset `P(C_n)` is order-isomorphic to the Boolean poset
`Set (Fin n)` minus its maximum `Set.univ`. -/
def exPnCycle (n : ℕ) (hn : 1 ≤ n) :
    (cycleGraph n hn).PathPoset ≃o {I : Set (Fin n) // I ≠ Set.univ} where
  toFun := fun ⟨I, hI⟩ ↦ ⟨I, (cycleGraph_isMultipathSet_iff n hn I).mp hI⟩
  invFun := fun ⟨I, hI⟩ ↦ ⟨I, (cycleGraph_isMultipathSet_iff n hn I).mpr hI⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Example `ex:cycle`: `(E(C_n), Mult(C_n))` is the uniform matroid `unif (n - 1) n`. -/
theorem ex_cycle_matroid (n : ℕ) (hn : 1 ≤ n) :
    (unif (n - 1) n).E = (cycleGraph n hn).edgeSet ∧
      ∀ I : Set (Fin n), (unif (n - 1) n).Indep I ↔ (cycleGraph n hn).IsMultipathSet I := by
  refine ⟨by simp, fun I ↦ ?_⟩
  rw [ex_uniformMatroid_indep, cycleGraph_isMultipathSet_iff]
  constructor
  · intro hle hU; subst hU; simp at hle; omega
  · intro hne
    have hlt : I.ncard < (Set.univ : Set (Fin n)).ncard :=
      Set.ncard_lt_ncard ⟨subset_univ I, fun h ↦ hne (Subset.antisymm (subset_univ I) h)⟩
        Set.finite_univ
    simp at hlt; omega

/-- Example `ex:sink`: `(E(S_n), Mult(S_n))` is the uniform matroid `unif 1 n`. -/
theorem ex_sink_matroid (n : ℕ) :
    (unif 1 n).E = (sinkGraph n).edgeSet ∧
      ∀ I : Set (Fin n), (unif 1 n).Indep I ↔ (sinkGraph n).IsMultipathSet I := by
  refine ⟨by simp, fun I ↦ ?_⟩
  rw [ex_uniformMatroid_indep]
  constructor
  · intro hle
    rcases Set.eq_empty_or_nonempty I with rfl | ⟨e, he⟩
    · exact (sinkGraph n).isMultipathSet_empty
    · have hIeq : I = {e} := by
        ext x; simp only [mem_singleton_iff]
        exact ⟨fun hx ↦ (Set.ncard_le_one_iff (Set.toFinite I)).mp hle hx he, fun h ↦ h ▸ he⟩
      rw [hIeq, isMultipathSet_singleton_iff]
      exact ⟨mem_univ _, Fin.succ_ne_zero e⟩
  · intro ⟨_, hmp⟩
    have hin : ((sinkGraph n).restrictEdges I).inEdges 0 = I := by
      ext e
      rw [mem_inEdges, restrictEdges_edgeSet, restrictEdges_tgt, sinkGraph_edgeSet, sinkGraph_tgt]
      simp
    have hle := (hmp.2.1 0 (by rw [restrictEdges_vertexSet]; exact mem_univ _)).2
    rwa [indeg_def, hin] at hle

/-- Example `ex:loop`: `(E(bouquetGraph n), Mult(bouquetGraph n))` is the uniform matroid
`unif 0 n`. -/
theorem ex_loop_matroid (n : ℕ) :
    (unif 0 n).E = (bouquetGraph n).edgeSet ∧
      ∀ I : Set (Fin n), (unif 0 n).Indep I ↔ (bouquetGraph n).IsMultipathSet I := by
  refine ⟨by simp, fun I ↦ ?_⟩
  rw [ex_uniformMatroid_indep, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite I)]
  constructor
  · rintro rfl; exact (bouquetGraph n).isMultipathSet_empty
  · intro ⟨_, hmp⟩
    by_contra hne
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have heR : e ∈ ((bouquetGraph n).restrictEdges I).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, he⟩
    exact hmp.1 e heR (by rw [restrictEdges_src, restrictEdges_tgt])

/-- Remark after Definition `defn:multipathmatroid` (L634–636): for `n > 1`, `S_n` and `I_n` are
two digraphs on `n + 1` vertices whose multipath matroids (`unif 1 n` and `unif n n`) are not
isomorphic. -/
theorem ex_sink_linear_not_iso {n : ℕ} (hn : 1 < n) :
    ¬ (unif 1 n).IsIso (unif n n) := by
  rintro ⟨e⟩
  have hr := congrArg ENat.toNat e.eRank_eq
  rw [← Matroid.rank_def, ← Matroid.rank_def,
    ex_uniformMatroid_rank (by omega), ex_uniformMatroid_rank le_rfl] at hr
  omega

/-- Example `ex:NonMatroid`: for every `m ≥ 1`, the alternating linear graph `A_{2m+1}` (on an
even number `2m + 2 ≥ 4` of vertices, including `A_3` for `m = 1`) does not yield a multipath
matroid, because it admits maximal multipaths of cardinalities `m + 1` and `m`. -/
theorem ex_nonMatroid_alternating_odd {m : ℕ} (hm : 1 ≤ m) :
    ¬ (alternatingGraph (2 * m + 1)).IsMultipathMatroid := by
  rintro ⟨M, hME, hMI⟩
  let Ieven : Set (Fin (2 * m + 1)) := {i | i.1 % 2 = 0}
  let Iodd : Set (Fin (2 * m + 1)) := {i | i.1 % 2 = 1}
  have hmp_even : (alternatingGraph (2 * m + 1)).IsMultipathSet Ieven := by
    refine ⟨subset_univ _, ?_, ?_, ?_⟩
    · intro i _ hst
      rw [restrictEdges_src, restrictEdges_tgt] at hst
      have h1 := congrArg Fin.val hst
      simp only [alternatingGraph_src, alternatingGraph_tgt] at h1
      split_ifs at h1 <;> simp at h1
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro i hi j hj hsi hsj
        rw [restrictEdges_edgeSet] at hi hj
        rw [restrictEdges_src, alternatingGraph_src] at hsi hsj
        have hie : i.1 % 2 = 0 := hi.2
        have hje : j.1 % 2 = 0 := hj.2
        simp only [hie, hje, ↓reduceIte] at hsi hsj
        exact Fin.castSucc_injective _ (hsi.trans hsj.symm)
      · rw [indeg_le_one_iff]; intro i hi j hj hti htj
        rw [restrictEdges_edgeSet] at hi hj
        rw [restrictEdges_tgt, alternatingGraph_tgt] at hti htj
        have hie : i.1 % 2 = 0 := hi.2
        have hje : j.1 % 2 = 0 := hj.2
        simp only [hie, hje, ↓reduceIte] at hti htj
        exact Fin.succ_injective _ (hti.trans htj.symm)
    · intro C hC hCcyc
      obtain ⟨e, he⟩ := hCcyc.edgeSet_nonempty
      have hout : 0 < C.outdeg (C.tgt e) := by
        rw [(hCcyc.2.2 _ (C.tgt_mem he)).1]; exact Nat.zero_lt_one
      obtain ⟨f, hf, hsf⟩ := (C.outdeg_pos_iff _).mp hout
      have he_ev : e.1 % 2 = 0 := by
        have h1 := hC.2.1 he; rw [restrictEdges_edgeSet] at h1; exact h1.2
      have hf_ev : f.1 % 2 = 0 := by
        have h1 := hC.2.1 hf; rw [restrictEdges_edgeSet] at h1; exact h1.2
      have h1 := congrArg Fin.val ((hC.2.2 f hf).1.symm.trans (hsf.trans (hC.2.2 e he).2))
      rw [restrictEdges_src, restrictEdges_tgt, alternatingGraph_src, alternatingGraph_tgt] at h1
      simp only [hf_ev, he_ev, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] at h1
      omega
  have hmp_odd : (alternatingGraph (2 * m + 1)).IsMultipathSet Iodd := by
    refine ⟨subset_univ _, ?_, ?_, ?_⟩
    · intro i _ hst
      rw [restrictEdges_src, restrictEdges_tgt] at hst
      have h1 := congrArg Fin.val hst
      simp only [alternatingGraph_src, alternatingGraph_tgt] at h1
      split_ifs at h1 <;> simp at h1
    · intro v _
      constructor
      · rw [outdeg_le_one_iff]; intro i hi j hj hsi hsj
        rw [restrictEdges_edgeSet] at hi hj
        rw [restrictEdges_src, alternatingGraph_src] at hsi hsj
        have hio : i.1 % 2 ≠ 0 := by have : i.1 % 2 = 1 := hi.2; omega
        have hjo : j.1 % 2 ≠ 0 := by have : j.1 % 2 = 1 := hj.2; omega
        simp only [hio, hjo, ↓reduceIte] at hsi hsj
        exact Fin.succ_injective _ (hsi.trans hsj.symm)
      · rw [indeg_le_one_iff]; intro i hi j hj hti htj
        rw [restrictEdges_edgeSet] at hi hj
        rw [restrictEdges_tgt, alternatingGraph_tgt] at hti htj
        have hio : i.1 % 2 ≠ 0 := by have : i.1 % 2 = 1 := hi.2; omega
        have hjo : j.1 % 2 ≠ 0 := by have : j.1 % 2 = 1 := hj.2; omega
        simp only [hio, hjo, ↓reduceIte] at hti htj
        exact Fin.castSucc_injective _ (hti.trans htj.symm)
    · intro C hC hCcyc
      obtain ⟨e, he⟩ := hCcyc.edgeSet_nonempty
      have hout : 0 < C.outdeg (C.tgt e) := by
        rw [(hCcyc.2.2 _ (C.tgt_mem he)).1]; exact Nat.zero_lt_one
      obtain ⟨f, hf, hsf⟩ := (C.outdeg_pos_iff _).mp hout
      have he_od : e.1 % 2 ≠ 0 := by
        have h1 := hC.2.1 he; rw [restrictEdges_edgeSet] at h1
        have : e.1 % 2 = 1 := h1.2; omega
      have hf_od : f.1 % 2 ≠ 0 := by
        have h1 := hC.2.1 hf; rw [restrictEdges_edgeSet] at h1
        have : f.1 % 2 = 1 := h1.2; omega
      have h1 := congrArg Fin.val ((hC.2.2 f hf).1.symm.trans (hsf.trans (hC.2.2 e he).2))
      rw [restrictEdges_src, restrictEdges_tgt, alternatingGraph_src, alternatingGraph_tgt] at h1
      simp only [hf_od, he_od, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] at h1
      omega
  have hodd_max : ∀ e ∈ Ieven,
      ¬ (alternatingGraph (2 * m + 1)).IsMultipathSet (insert e Iodd) := by
    intro e he ⟨_, hmp⟩
    have he_mod : e.1 % 2 = 0 := he
    have he_lt : e.1 < 2 * m + 1 := e.2
    by_cases he0 : e.1 = 0
    · let f : Fin (2 * m + 1) := ⟨1, by omega⟩
      have hf : f ∈ Iodd := by dsimp [Iodd, f]
      have hne : e ≠ f := fun h ↦ by have := congrArg Fin.val h; dsimp [f] at this; omega
      have ht : ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).tgt e =
          ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).tgt f := by
        rw [restrictEdges_tgt, restrictEdges_tgt, alternatingGraph_tgt, alternatingGraph_tgt]
        ext; simp [f, he0]
      have hle := (hmp.2.1 ((alternatingGraph (2 * m + 1)).tgt e)
        (by rw [restrictEdges_vertexSet]; exact mem_univ _)).2
      have heR : e ∈ ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, Or.inl rfl⟩
      have hfR : f ∈ ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, Or.inr hf⟩
      exact hne ((indeg_le_one_iff _ _).mp hle e heR f hfR (restrictEdges_tgt _ _ _)
        (ht.symm.trans (restrictEdges_tgt _ _ _)))
    · let f : Fin (2 * m + 1) := ⟨e.1 - 1, by omega⟩
      have hf : f ∈ Iodd := by dsimp [Iodd, f]; omega
      have hne : e ≠ f := fun h ↦ by have := congrArg Fin.val h; dsimp [f] at this; omega
      have hs : ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).src e =
          ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).src f := by
        rw [restrictEdges_src, restrictEdges_src, alternatingGraph_src, alternatingGraph_src]
        have hf_ne : f.1 % 2 ≠ 0 := by dsimp [f]; omega
        ext; simp only [he_mod, hf_ne, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, f]; omega
      have hle := (hmp.2.1 ((alternatingGraph (2 * m + 1)).src e)
        (by rw [restrictEdges_vertexSet]; exact mem_univ _)).1
      have heR : e ∈ ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, Or.inl rfl⟩
      have hfR : f ∈ ((alternatingGraph (2 * m + 1)).restrictEdges (insert e Iodd)).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨mem_univ _, Or.inr hf⟩
      exact hne ((outdeg_le_one_iff _ _).mp hle e heR f hfR (restrictEdges_src _ _ _)
        (hs.symm.trans (restrictEdges_src _ _ _)))
  have hcard_even : Ieven.ncard = m + 1 := by
    let φ : Fin (m + 1) → Fin (2 * m + 1) := fun k ↦ ⟨2 * k.1, by omega⟩
    have hφ : Function.Injective φ := fun a b h ↦
      Fin.ext (by have h1 := congrArg Fin.val h; dsimp [φ] at h1; omega)
    have hrange : Set.range φ = Ieven := by
      ext i; simp only [Set.mem_range, Ieven, mem_ofPred_eq]
      constructor
      · rintro ⟨k, rfl⟩; simp [φ]
      · intro hi; exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp [φ]; omega)⟩
    rw [← hrange, Set.ncard_range_of_injective hφ, Nat.card_fin]
  have hcard_odd : Iodd.ncard = m := by
    let φ : Fin m → Fin (2 * m + 1) := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
    have hφ : Function.Injective φ := fun a b h ↦
      Fin.ext (by have h1 := congrArg Fin.val h; dsimp [φ] at h1; omega)
    have hrange : Set.range φ = Iodd := by
      ext i; simp only [Set.mem_range, Iodd, mem_ofPred_eq]
      constructor
      · rintro ⟨k, rfl⟩; simp [φ]
      · intro hi; exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp [φ]; omega)⟩
    rw [← hrange, Set.ncard_range_of_injective hφ, Nat.card_fin]
  have hlt : Iodd.encard < Ieven.encard := by
    rw [← (Set.toFinite Iodd).cast_ncard_eq, ← (Set.toFinite Ieven).cast_ncard_eq,
      Nat.cast_lt, hcard_odd, hcard_even]
    omega
  obtain ⟨e, he, hins⟩ := ((hMI Iodd).mpr hmp_odd).augment ((hMI Ieven).mpr hmp_even) hlt
  exact hodd_max e he.1 ((hMI _).mp hins)

/-- Example `ex:NonMatroid` specialized to `A_3`: `(E(A_3), Mult(A_3))` is not a matroid. -/
theorem ex_nonMatroid_A3 : ¬ (alternatingGraph 3).IsMultipathMatroid :=
  ex_nonMatroid_alternating_odd (m := 1) le_rfl

end MPDigraph

end Papers.arxiv_2409_14528
