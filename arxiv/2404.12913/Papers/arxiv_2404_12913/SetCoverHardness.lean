module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Billboard Slot Selection under Zonal Influence Constraint", arXiv:2404.12913,
   https://arxiv.org/abs/2404.12913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# NP-Hardness of Set Cover via Vertex Cover

Proves `Cslib.Complexity.NPHard Cslib.Complexity.encSetCover Cslib.Complexity.SetCover` via a
lightweight polynomial-time reduction from `Cslib.Complexity.VertexCover` (reusing
`Cslib.Complexity.VertexCover_npHard` from `CslibFrontier`), serving as the complexity-theoretic
starting point for Theorem 1 (`\label{Theorem1}`, `main.tex:92-94`) of `arXiv:2404.12913`.
-/

public section

namespace Papers.arxiv_2404_12913

open Finset Cslib.Complexity Turing.MultiTapeTM

private def vertexCoverToSetCover (x : VertexCoverInstance) : SetSystem × ℕ :=
  let V := x.graph.distinctVertices
  let E := (VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)
  let Ez := E.zipIdx
  if decide (x.k ≤ V.length) then
    (⟨Ez.map Prod.snd,
      V.map fun v ↦
        (Ez.filter fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd⟩,
     x.k)
  else
    (⟨[0], []⟩, 0)

private theorem computableInPolyTime_vertexCoverToSetCover :
    ComputableInPolyTime vertexCoverToSetCover encVertexCoverInstance encSetCover := by
  have hG : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by
    fun_prop
  have hk : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat := by
    fun_prop
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) := by
    fun_prop
  have hVlen : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.length_list_binary' hV
  have hle : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_le' hk hVlen
  have hE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2))
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.filter
      (ComputableInPolyTime.decide_ne (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.snd encNat encNat))).comp
      (VertexCover.computableInPolyTime_declaredEdges.comp hG)
  have hEz : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        ((VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)).zipIdx)
      encVertexCoverInstance (encList (encPair (encPair encNat encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hE
  have hsndBin : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ p.2) (encPair (encPair encNat encNat) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
  have hground : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (((VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)).zipIdx).map
          Prod.snd)
      encVertexCoverInstance (encList encNat) :=
    (ComputableInPolyTime.map hsndBin).comp hEz
  let encEdgeIdx := encPair (encPair encNat encNat) encUnary
  have hincTest : ComputableInPolyTime
      (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ decide (q.2.1.1 = q.1) || decide (q.2.1.2 = q.1))
      (encPair encNat encEdgeIdx) encBool := by
    have hv : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ q.1)
        (encPair encNat encEdgeIdx) encNat := ComputableInPolyTime.fst _ _
    have he : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ q.2.1)
        (encPair encNat encEdgeIdx) (encPair encNat encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have he1 : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1)
        (encPair encNat encEdgeIdx) encNat :=
      (ComputableInPolyTime.fst _ _).comp he
    have he2 : ComputableInPolyTime (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ q.2.1.2)
        (encPair encNat encEdgeIdx) encNat :=
      (ComputableInPolyTime.snd _ _).comp he
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' he1 hv)
      (ComputableInPolyTime.decide_eq' he2 hv)
  have hfiltV : ComputableInPolyTime
      (fun q : List ((ℕ × ℕ) × ℕ) × ℕ ↦
        (q.1.filter fun p ↦ decide (p.1.1 = q.2) || decide (p.1.2 = q.2)).map Prod.snd)
      (encPair (encList encEdgeIdx) encNat) (encList encNat) :=
    (ComputableInPolyTime.map hsndBin).comp
      (ComputableInPolyTime.filterWith hincTest (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _))
  have hsets : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        x.graph.distinctVertices.map fun v ↦
          ((((VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)).zipIdx).filter
            fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd)
      encVertexCoverInstance encNatSetList :=
    ComputableInPolyTime.mapWith hfiltV hEz hV
  have hsys : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (SetSystem.mk
          ((((VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)).zipIdx).map
            Prod.snd)
          (x.graph.distinctVertices.map fun v ↦
            ((((VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)).zipIdx).filter
              fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd),
         x.k))
      encVertexCoverInstance encSetCover :=
    (computableInPolyTime_setSystemMk hground hsets).prod hk
  exact ComputableInPolyTime.ite' hle hsys
    (ComputableInPolyTime.const ((SetSystem.mk [0] [], (0 : ℕ)) : SetSystem × ℕ))

private theorem vertexCoverToSetCover_mem_iff (x : VertexCoverInstance) :
    vertexCoverToSetCover x ∈ SetCover ↔ x ∈ VertexCover := by
  classical
  rw [mem_VertexCover_iff_exists_card_le]
  unfold vertexCoverToSetCover
  dsimp only
  set V := x.graph.distinctVertices
  set E := (VertexCover.declaredEdges x.graph).filter fun e ↦ decide (e.1 ≠ e.2)
  set Ez := E.zipIdx
  have hVlen : V.length = x.graph.vertices.toFinset.card := Graph.length_distinctVertices x.graph
  have hVnodup : V.Nodup := Graph.nodup_distinctVertices x.graph
  have hVmem : ∀ v : ℕ, v ∈ V ↔ v ∈ x.graph.vertices := fun _ ↦ Graph.mem_distinctVertices
  by_cases hkle : x.k ≤ V.length
  · rw [decide_eq_true hkle, ite_eq_left rfl, mem_SetCover_iff]
    constructor
    · rintro ⟨C, hCcov, hCcard⟩
      refine ⟨hVlen ▸ hkle, C.image fun i : Fin (V.map _).length ↦
        V[i.1]'(by simpa using i.2), ?_, ?_, ?_⟩
      · intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨i, -, rfl⟩ := hv
        exact (hVmem _).1 (List.getElem_mem _)
      · intro u hu v hv hadj
        have hne : u ≠ v := hadj.ne
        have hedges : (u, v) ∈ x.graph.edges ∨ (v, u) ∈ x.graph.edges := hadj.2
        have hcover_edge : ∀ e : ℕ × ℕ, e ∈ E →
            e.1 ∈ (C.image fun i : Fin (V.map _).length ↦ V[i.1]'(by simpa using i.2)) ∨
            e.2 ∈ (C.image fun i : Fin (V.map _).length ↦ V[i.1]'(by simpa using i.2)) := by
          intro e heE
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 heE
          have hpair_mem : (E[j]'hj, j) ∈ Ez := by
            have hlenEz : Ez.length = E.length := List.length_zipIdx
            have hjEz : j < Ez.length := by omega
            have hget : Ez[j]'hjEz = (E[j]'hj, j) := by simp [Ez]
            rw [← hget]
            exact List.getElem_mem hjEz
          have hj_mem : j ∈ Ez.map Prod.snd := List.mem_map.2 ⟨(E[j]'hj, j), hpair_mem, rfl⟩
          obtain ⟨i, hiC, himem⟩ := hCcov j hj_mem
          have himem' : j ∈ (V.map fun v ↦
              (Ez.filter fun p ↦
                decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd)[i.1]'i.2 := himem
          rw [List.getElem_map, List.mem_map] at himem'
          obtain ⟨p, hp_filt, hp_snd⟩ := himem'
          rw [List.mem_filter] at hp_filt
          have hp_eq : p = (E[j]'hj, j) := by
            have hmemEz := hp_filt.1
            rw [List.mem_iff_getElem] at hmemEz
            obtain ⟨r, hr, hpr⟩ := hmemEz
            have hlenEz : Ez.length = E.length := List.length_zipIdx
            have hrE : r < E.length := by omega
            have hget : Ez[r]'hr = (E[r]'hrE, r) := by simp [Ez]
            rw [hget] at hpr
            have hrj : r = j := by
              have := congrArg Prod.snd hpr
              dsimp only at this
              omega
            subst hrj
            exact hpr.symm
          rw [hp_eq] at hp_filt
          have hor : E[j].1 = V[i.1]'(by simpa using i.2) ∨
              E[j].2 = V[i.1]'(by simpa using i.2) := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hp_filt.2
          rcases hor with h1 | h2
          · left; exact Finset.mem_image.2 ⟨i, hiC, h1.symm⟩
          · right; exact Finset.mem_image.2 ⟨i, hiC, h2.symm⟩
        rcases hedges with huv | hvu
        · have he : (u, v) ∈ E := List.mem_filter.2
            ⟨VertexCover.mem_declaredEdges.2 ⟨huv, hu, hv⟩, decide_eq_true hne⟩
          exact hcover_edge (u, v) he
        · have he : (v, u) ∈ E := List.mem_filter.2
            ⟨VertexCover.mem_declaredEdges.2 ⟨hvu, hv, hu⟩, decide_eq_true hne.symm⟩
          exact (hcover_edge (v, u) he).symm
      · exact Finset.card_image_le.trans hCcard
    · rintro ⟨-, S, hSV, hScov, hScard⟩
      let f : Fin (V.map fun v ↦
          (Ez.filter fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd).length → ℕ :=
        fun i ↦ V[i.1]'(by simpa using i.2)
      let C : Finset (Fin (V.map _).length) := Finset.univ.filter fun i ↦ f i ∈ S
      refine ⟨C, ?_, ?_⟩
      · intro j hj
        rw [List.mem_map] at hj
        obtain ⟨p, hpEz, rfl⟩ := hj
        have hpE : p.1 ∈ E := by
          rw [List.mem_iff_getElem] at hpEz
          obtain ⟨r, hr, hpr⟩ := hpEz
          have hlenEz : Ez.length = E.length := List.length_zipIdx
          have hrE : r < E.length := by omega
          have hget : Ez[r]'hr = (E[r]'hrE, r) := by simp [Ez]
          rw [hget] at hpr
          rw [← hpr]
          exact List.getElem_mem hrE
        rw [List.mem_filter] at hpE
        obtain ⟨hdecl, hne⟩ := hpE
        rw [VertexCover.mem_declaredEdges] at hdecl
        have hadj : x.graph.toSimpleGraph.Adj p.1.1 p.1.2 :=
          ⟨of_decide_eq_true hne, Or.inl hdecl.1⟩
        have hcov := hScov p.1.1 hdecl.2.1 p.1.2 hdecl.2.2 hadj
        have hex : ∃ v ∈ S, v ∈ V ∧ (p.1.1 = v ∨ p.1.2 = v) := by
          rcases hcov with h1 | h2
          · exact ⟨p.1.1, h1, (hVmem _).2 hdecl.2.1, Or.inl rfl⟩
          · exact ⟨p.1.2, h2, (hVmem _).2 hdecl.2.2, Or.inr rfl⟩
        obtain ⟨v, hvS, hvV, hor⟩ := hex
        obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.1 hvV
        refine ⟨⟨idx, by simpa using hidx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          change V[idx]'hidx ∈ S; rwa [hv_eq]⟩, ?_⟩
        change p.2 ∈ (V.map fun v ↦
          (Ez.filter fun p ↦
            decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd)[idx]'(by simpa using hidx)
        rw [List.getElem_map, List.mem_map]
        refine ⟨p, List.mem_filter.2 ⟨hpEz, ?_⟩, rfl⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rwa [hv_eq]
      · have hinj : Set.InjOn f (C : Set _) := by
          intro a _ b _ hab
          have := (List.Nodup.getElem_inj_iff hVnodup).1 hab
          exact Fin.ext this
        have hsub : C.image f ⊆ S := by
          intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨i, hiC, rfl⟩ := hv
          exact (Finset.mem_filter.1 hiC).2
        have hcard_le : C.card ≤ S.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        exact hcard_le.trans hScard
  · rw [decide_eq_false hkle, ite_eq_right (by decide : ¬ false = true)]
    constructor
    · intro hmem
      rw [mem_SetCover_iff] at hmem
      obtain ⟨C, hCcov, -⟩ := hmem
      obtain ⟨i, -, -⟩ := hCcov 0 (by simp)
      exact Fin.elim0 i
    · rintro ⟨hk', -⟩
      exact (hkle (hVlen ▸ hk')).elim

/-- **`SetCover` is `NP`-hard**, proved via polynomial-time reduction from
`Cslib.Complexity.VertexCover_npHard`. -/
theorem setCover_npHard : NPHard encSetCover SetCover :=
  VertexCover_npHard.trans
    ⟨vertexCoverToSetCover, computableInPolyTime_vertexCoverToSetCover,
      fun x ↦ (vertexCoverToSetCover_mem_iff x).symm⟩

end Papers.arxiv_2404_12913
