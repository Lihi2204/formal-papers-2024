module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.EFHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# NP-Hardness of Utilitarian-Maximizing EFX Graphical Allocations (`UM+EFX` and `UM/EFX`)

This module formalizes **Theorem 11 (`thm:utilhard`, `main.tex:428-430`)** and **Corollary 12
(`main.tex:468-470`)** of Neeldhara Misra and Aditi Sethia,
*"Envy-Free and Efficient Allocations for Graphical Valuations"* (`arXiv:2410.14272`).

## Main definitions

* `Papers.arxiv_2410_14272.maxUtilSum`
* `Papers.arxiv_2410_14272.umEFXReduce`
* `Papers.arxiv_2410_14272.efxUtilAtLeastReduce`

## Main results

* `Papers.arxiv_2410_14272.umEFXGraphical_npHard`
* `Papers.arxiv_2410_14272.efxUtilAtLeast_npHard`
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Exact maximum utilitarian welfare characterization -/

/-- Exact maximum utilitarian welfare of an encoded graphical instance, attained by assigning each
edge to an endpoint of maximum valuation. -/
def maxUtilSum (I : EncodedGraphicalInstance) : ℕ :=
  (I.edges.map fun e => max e.valU e.valV).sum

private theorem utilitarianWelfare_le_maxUtilSum {I : EncodedGraphicalInstance}
    (hwf : I.WellFormed) (φ : I.toGraphicalInstance.Allocation) :
    I.toGraphicalInstance.utilitarianWelfare φ ≤ maxUtilSum I := by
  classical
  rw [I.toGraphicalInstance.utilitarianWelfare_eq_sum_edges]
  have hnd_e : I.edges.Nodup := List.Nodup.of_map _ hwf.2
  have hsum_eq : maxUtilSum I = ∑ e ∈ I.edges.toFinset, max e.valU e.valV := by
    unfold maxUtilSum
    rw [List.sum_toFinset _ hnd_e]
  rw [hsum_eq]
  have hinj : ∀ e : I.toGraphicalInstance.graph.edgeSet,
      ∃ ed : WeightedEdge, ∃ hed : ed ∈ I.edges,
        e.1 = s(⟨ed.u, (hwf.1 ed hed).1⟩, ⟨ed.v, (hwf.1 ed hed).2.1⟩) ∧
        I.toGraphicalInstance.val (φ e) e.1 ≤ max ed.valU ed.valV := by
    rintro ⟨p, hp⟩
    refine Sym2.ind (fun a b hab => ?_) p hp
    obtain ⟨_, ed, hed, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
    have hve := I.toGraphicalInstance_val_edge hwf hed
    have hpair : s(a, b) = s(⟨ed.u, (hwf.1 ed hed).1⟩, ⟨ed.v, (hwf.1 ed hed).2.1⟩) :=
      sym2_fin_eq_of_map hsym
    refine ⟨ed, hed, hpair, ?_⟩
    set c := φ ⟨s(a, b), hab⟩
    change I.toGraphicalInstance.val c s(a, b) ≤ max ed.valU ed.valV
    rw [hpair]
    by_cases hmem : c ∈ s(⟨ed.u, (hwf.1 ed hed).1⟩, ⟨ed.v, (hwf.1 ed hed).2.1⟩)
    · rcases Sym2.mem_iff.1 hmem with hu | hv
      · rw [hu, hve.2.1]; exact le_max_left _ _
      · rw [hv, hve.2.2]; exact le_max_right _ _
    · rw [I.toGraphicalInstance.val_eq_zero_of_notMem _ _ hmem]; exact Nat.zero_le _
  choose f hf_mem hf_eq hf_le using hinj
  have hf_inj : Function.Injective f := fun e₁ e₂ hEq => by
    have hmap : e₁.1.map Fin.val = e₂.1.map Fin.val := by
      have h1 : e₁.1.map Fin.val = s((f e₁).u, (f e₁).v) := by rw [hf_eq e₁]; rfl
      have h2 : e₂.1.map Fin.val = s((f e₂).u, (f e₂).v) := by rw [hf_eq e₂]; rfl
      rw [h1, h2, hEq]
    exact Subtype.ext (Sym2.map.injective Fin.val_injective hmap)
  calc ∑ e : I.toGraphicalInstance.graph.edgeSet, I.toGraphicalInstance.val (φ e) e.1
      ≤ ∑ e : I.toGraphicalInstance.graph.edgeSet, max (f e).valU (f e).valV :=
        Finset.sum_le_sum fun e _ => hf_le e
    _ = ∑ ed ∈ Finset.univ.image f, max ed.valU ed.valV := by
        symm
        exact Finset.sum_image fun e₁ _ e₂ _ hEq => hf_inj hEq
    _ ≤ ∑ ed ∈ I.edges.toFinset, max ed.valU ed.valV :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ed hed => by
            obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hed
            exact List.mem_toFinset.2 (hf_mem e))
          fun _ _ _ => Nat.zero_le _

private theorem exists_utilitarianWelfare_eq_maxUtilSum {I : EncodedGraphicalInstance}
    (hwf : I.WellFormed) :
    ∃ φ : I.toGraphicalInstance.Allocation,
      I.toGraphicalInstance.utilitarianWelfare φ = maxUtilSum I := by
  classical
  rcases Nat.eq_zero_or_pos I.numAgents with h0 | hpos
  · have hnil : I.edges = [] := by
      cases he : I.edges with
      | nil => rfl
      | cons e es => have := (hwf.1 e (by simp [he])).1; omega
    refine ⟨fun e => False.elim (Sym2.ind (fun a _ => by have := a.isLt; omega) e.1), ?_⟩
    rw [I.toGraphicalInstance.utilitarianWelfare_eq_sum_edges]
    have hempty : (Finset.univ : Finset I.toGraphicalInstance.graph.edgeSet) = ∅ := by
      ext ⟨p, hp⟩; simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      exact Sym2.ind (fun a _ _ => by have := a.isLt; omega) p hp
    rw [hempty, Finset.sum_empty, maxUtilSum, hnil]; rfl
  · let owners : List ℕ := I.edges.map fun e => if e.valU ≤ e.valV then e.v else e.u
    let φ := I.decodeAllocation owners hpos
    have hlen : owners.length = I.edges.length := List.length_map _
    have hbound : ∀ w ∈ owners, w < I.numAgents := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      split_ifs
      · exact (hwf.1 e he).2.1
      · exact (hwf.1 e he).1
    refine ⟨φ, ?_⟩
    rw [I.toGraphicalInstance.utilitarianWelfare_eq_sum_edges]
    have hnd_e : I.edges.Nodup := List.Nodup.of_map _ hwf.2
    have hsum_eq : maxUtilSum I = ∑ e ∈ I.edges.toFinset, max e.valU e.valV := by
      unfold maxUtilSum; rw [List.sum_toFinset _ hnd_e]
    rw [hsum_eq]
    symm
    refine Finset.sum_bij
      (fun (ed : WeightedEdge) (hed : ed ∈ I.edges.toFinset) =>
        let hmem := List.mem_toFinset.1 hed
        (⟨s(⟨ed.u, (hwf.1 ed hmem).1⟩, ⟨ed.v, (hwf.1 ed hmem).2.1⟩),
          (I.toGraphicalInstance_val_edge hwf hmem).1⟩ : I.toGraphicalInstance.graph.edgeSet))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ hEq
      have hsym : s(e₁.u, e₁.v) = s(e₂.u, e₂.v) :=
        congrArg (fun x : I.toGraphicalInstance.graph.edgeSet => x.1.map Fin.val) hEq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 he₁)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 he₂)
      have hnd := List.nodup_iff_injective_getElem.1 hwf.2
      have hfin : (⟨i, by simpa using hi⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
          ⟨j, by simpa using hj⟩ := hnd (by simpa using hsym)
      have hij : i = j := by simpa using congrArg Fin.val hfin
      subst hij; rfl
    · intro ⟨p, hp⟩ _
      refine Sym2.ind (fun a b hab => ?_) p hp
      obtain ⟨_, ed, hed, hsym⟩ := (I.toSimpleGraph_adj_iff a b).1 hab
      exact ⟨ed, List.mem_toFinset.2 hed, Subtype.ext (sym2_fin_eq_of_map hsym).symm⟩
    · intro ed hed
      have hmem := List.mem_toFinset.1 hed
      obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmem
      have hve := I.toGraphicalInstance_val_edge hwf hmem
      have hdec := I.decodeAllocation_edge hwf hlen hbound hpos ⟨idx, hlt⟩
      dsimp only at hdec
      have hown : owners[idx]'(by omega) = if ed.valU ≤ ed.valV then ed.v else ed.u := by
        simp [owners, hget]
      have hφ_val : (φ ⟨s(⟨ed.u, (hwf.1 ed hmem).1⟩, ⟨ed.v, (hwf.1 ed hmem).2.1⟩), hve.1⟩).val =
          if ed.valU ≤ ed.valV then ed.v else ed.u := by
        have hsub : (⟨s(⟨I.edges[idx].u, (hwf.1 _ (List.getElem_mem hlt)).1⟩,
              ⟨I.edges[idx].v, (hwf.1 _ (List.getElem_mem hlt)).2.1⟩),
              (I.toGraphicalInstance_val_edge hwf (List.getElem_mem hlt)).1⟩ :
              I.toGraphicalInstance.graph.edgeSet) =
            ⟨s(⟨ed.u, (hwf.1 ed hmem).1⟩, ⟨ed.v, (hwf.1 ed hmem).2.1⟩), hve.1⟩ := by
          apply Subtype.ext; simp [hget]
        rw [← hsub]; exact hdec.trans hown
      by_cases hle : ed.valU ≤ ed.valV
      · have hφv : φ ⟨s(⟨ed.u, (hwf.1 ed hmem).1⟩, ⟨ed.v, (hwf.1 ed hmem).2.1⟩), hve.1⟩ =
            ⟨ed.v, (hwf.1 ed hmem).2.1⟩ := Fin.ext (by simpa [hle] using hφ_val)
        rw [max_eq_right hle, hφv]; exact hve.2.2.symm
      · have hφu : φ ⟨s(⟨ed.u, (hwf.1 ed hmem).1⟩, ⟨ed.v, (hwf.1 ed hmem).2.1⟩), hve.1⟩ =
            ⟨ed.u, (hwf.1 ed hmem).1⟩ := Fin.ext (by simpa [hle] using hφ_val)
        rw [max_eq_left (Nat.le_of_not_le hle), hφu]; exact hve.2.1.symm

private theorem isUtilitarianMax_iff_eq_maxUtilSum {I : EncodedGraphicalInstance}
    (hwf : I.WellFormed) (φ : I.toGraphicalInstance.Allocation) :
    I.toGraphicalInstance.IsUtilitarianMax φ ↔
      I.toGraphicalInstance.utilitarianWelfare φ = maxUtilSum I := by
  constructor
  · intro hum
    obtain ⟨φ₀, hφ₀⟩ := exists_utilitarianWelfare_eq_maxUtilSum hwf
    exact le_antisymm (utilitarianWelfare_le_maxUtilSum hwf φ)
      (hφ₀ ▸ (I.toGraphicalInstance.isUtilitarianMax_iff.1 hum) φ₀)
  · intro heq
    rw [I.toGraphicalInstance.isUtilitarianMax_iff]
    intro ψ
    rw [heq]; exact utilitarianWelfare_le_maxUtilSum hwf ψ

private theorem val_eq_max_of_isUtilitarianMax {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {φ : I.toGraphicalInstance.Allocation} (hum : I.toGraphicalInstance.IsUtilitarianMax φ)
    {ed : WeightedEdge} (hed : ed ∈ I.edges) :
    let u : Fin I.numAgents := ⟨ed.u, (hwf.1 ed hed).1⟩
    let v : Fin I.numAgents := ⟨ed.v, (hwf.1 ed hed).2.1⟩
    let e : I.toGraphicalInstance.graph.edgeSet :=
      ⟨s(u, v), (I.toGraphicalInstance_val_edge hwf hed).1⟩
    I.toGraphicalInstance.val (φ e) e.1 = max ed.valU ed.valV := by
  classical
  intro u v e
  have hve := I.toGraphicalInstance_val_edge hwf hed
  have hle_max : I.toGraphicalInstance.val (φ e) e.1 ≤ max ed.valU ed.valV := by
    by_cases hmem : φ e ∈ s(u, v)
    · rcases Sym2.mem_iff.1 hmem with h1 | h2
      · rw [h1, hve.2.1]; exact le_max_left _ _
      · rw [h2, hve.2.2]; exact le_max_right _ _
    · rw [I.toGraphicalInstance.val_eq_zero_of_notMem _ _ hmem]; exact Nat.zero_le _
  by_contra hne
  have hlt : I.toGraphicalInstance.val (φ e) e.1 < max ed.valU ed.valV :=
    lt_of_le_of_ne hle_max hne
  let best : Fin I.numAgents := if ed.valU ≤ ed.valV then v else u
  have hbest : I.toGraphicalInstance.val best e.1 = max ed.valU ed.valV := by
    dsimp only [best]
    split_ifs with h
    · rw [max_eq_right h]; exact hve.2.2
    · rw [max_eq_left (Nat.le_of_not_le h)]; exact hve.2.1
  let φ' : I.toGraphicalInstance.Allocation := Function.update φ e best
  have hstrict : I.toGraphicalInstance.utilitarianWelfare φ <
      I.toGraphicalInstance.utilitarianWelfare φ' := by
    rw [I.toGraphicalInstance.utilitarianWelfare_eq_sum_edges,
      I.toGraphicalInstance.utilitarianWelfare_eq_sum_edges]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have herase : ∑ f ∈ Finset.univ.erase e, I.toGraphicalInstance.val (φ' f) f.1 =
        ∑ f ∈ Finset.univ.erase e, I.toGraphicalInstance.val (φ f) f.1 := by
      refine Finset.sum_congr rfl fun f hf => ?_
      dsimp only [φ']
      rw [Function.update_of_ne (Finset.mem_erase.1 hf).1]
    rw [herase]
    dsimp only [φ']
    rw [Function.update_self, hbest]
    omega
  have := (I.toGraphicalInstance.isUtilitarianMax_iff.1 hum) φ'
  omega

/-! ### Theorem 11 (`thm:utilhard`, `UM+EFX`) -/

/-- Fixed NO-instance for `UMEFXGraphical`: the 2-leaf star on 3 agents with edge weights
`(2, 1)`. -/
def umEFXNo : EncodedGraphicalInstance :=
  ⟨3, [⟨0, 1, 2, 1⟩, ⟨0, 2, 2, 1⟩]⟩

private theorem umEFXNo_wellFormed : umEFXNo.WellFormed := by
  refine ⟨?_, by simp [umEFXNo]⟩
  intro e he
  rw [show umEFXNo.edges = [⟨0, 1, 2, 1⟩, ⟨0, 2, 2, 1⟩] from rfl] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

private theorem umEFXNo_not_mem : umEFXNo ∉ UMEFXGraphical := by
  rw [mem_UMEFXGraphical_iff]
  rintro ⟨_, φ, hEFX, hum⟩
  have h1 := umEFXNo.toGraphicalInstance_val_edge umEFXNo_wellFormed
    (e := ⟨0, 1, 2, 1⟩) (by simp [umEFXNo])
  have h2 := umEFXNo.toGraphicalInstance_val_edge umEFXNo_wellFormed
    (e := ⟨0, 2, 2, 1⟩) (by simp [umEFXNo])
  let v0 : Fin umEFXNo.numAgents := ⟨0, by simp [umEFXNo]⟩
  let v1 : Fin umEFXNo.numAgents := ⟨1, by simp [umEFXNo]⟩
  let v2 : Fin umEFXNo.numAgents := ⟨2, by simp [umEFXNo]⟩
  let e1 : umEFXNo.toGraphicalInstance.graph.edgeSet := ⟨s(v0, v1), h1.1⟩
  let e2 : umEFXNo.toGraphicalInstance.graph.edgeSet := ⟨s(v0, v2), h2.1⟩
  have hmax1 : umEFXNo.toGraphicalInstance.val (φ e1) e1.1 = 2 :=
    val_eq_max_of_isUtilitarianMax umEFXNo_wellFormed hum (ed := ⟨0, 1, 2, 1⟩) (by simp [umEFXNo])
  have hmax2 : umEFXNo.toGraphicalInstance.val (φ e2) e2.1 = 2 :=
    val_eq_max_of_isUtilitarianMax umEFXNo_wellFormed hum (ed := ⟨0, 2, 2, 1⟩) (by simp [umEFXNo])
  have hφ1 : φ e1 = v0 := by
    by_contra hne
    have hle : umEFXNo.toGraphicalInstance.val (φ e1) e1.1 ≤ 1 := by
      by_cases hm : φ e1 ∈ s(v0, v1)
      · rcases Sym2.mem_iff.1 hm with h0 | h1'
        · exact absurd h0 hne
        · rw [h1']; exact le_of_eq h1.2.2
      · change umEFXNo.toGraphicalInstance.val (φ e1) s(v0, v1) ≤ 1
        rw [umEFXNo.toGraphicalInstance.val_eq_zero_of_notMem _ _ hm]; exact Nat.zero_le 1
    omega
  have hφ2 : φ e2 = v0 := by
    by_contra hne
    have hle : umEFXNo.toGraphicalInstance.val (φ e2) e2.1 ≤ 1 := by
      by_cases hm : φ e2 ∈ s(v0, v2)
      · rcases Sym2.mem_iff.1 hm with h0 | h2'
        · exact absurd h0 hne
        · rw [h2']; exact le_of_eq h2.2.2
      · change umEFXNo.toGraphicalInstance.val (φ e2) s(v0, v2) ≤ 1
        rw [umEFXNo.toGraphicalInstance.val_eq_zero_of_notMem _ _ hm]; exact Nat.zero_le 1
    omega
  have hene : e1 ≠ e2 := fun h => by
    have := congrArg (fun x : umEFXNo.toGraphicalInstance.graph.edgeSet => x.1.map Fin.val) h
    simp [e1, e2, v0, v1, v2] at this
  have hutil1 : umEFXNo.toGraphicalInstance.agentUtil φ v1 = 0 := by
    rw [umEFXNo.toGraphicalInstance.agentUtil_eq, umEFXNo.toGraphicalInstance.bundleUtil_eq_sum]
    refine Finset.sum_eq_zero fun ⟨p, hp⟩ hmem => ?_
    have hφp : φ ⟨p, hp⟩ = v1 := umEFXNo.toGraphicalInstance.mem_bundle.1 hmem
    exfalso
    refine Sym2.ind (fun a b hab hφ' => ?_) p hp hφp
    obtain ⟨_, ed, hed, hsym⟩ := (umEFXNo.toSimpleGraph_adj_iff a b).1 hab
    rw [show umEFXNo.edges = [⟨0, 1, 2, 1⟩, ⟨0, 2, 2, 1⟩] from rfl] at hed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl
    · have heq : (⟨s(a, b), hab⟩ : umEFXNo.toGraphicalInstance.graph.edgeSet) = e1 :=
        Subtype.ext (sym2_fin_eq_of_map hsym)
      rw [heq, hφ1] at hφ'
      have := congrArg Fin.val hφ'; dsimp [v0, v1] at this; omega
    · have heq : (⟨s(a, b), hab⟩ : umEFXNo.toGraphicalInstance.graph.edgeSet) = e2 :=
        Subtype.ext (sym2_fin_eq_of_map hsym)
      rw [heq, hφ2] at hφ'
      have := congrArg Fin.val hφ'; dsimp [v0, v1] at this; omega
  have hefx := (umEFXNo.toGraphicalInstance.isEFX_iff.1 hEFX)
    v1 v0 e2 (umEFXNo.toGraphicalInstance.mem_bundle.2 hφ2)
  have he1_in : e1 ∈ umEFXNo.toGraphicalInstance.bundle φ v0 \ {e2} :=
    Finset.mem_sdiff.2 ⟨umEFXNo.toGraphicalInstance.mem_bundle.2 hφ1,
      Finset.notMem_singleton.2 hene⟩
  have hge1 : 1 ≤ umEFXNo.toGraphicalInstance.bundleUtil v1
      (umEFXNo.toGraphicalInstance.bundle φ v0 \ {e2}) := by
    calc 1 = umEFXNo.toGraphicalInstance.val v1 e1.1 := h1.2.2.symm
      _ ≤ _ := umEFXNo.toGraphicalInstance.val_le_bundleUtil he1_in
  omega

/-- Reduced graphical instance for **Theorem 11 (`thm:utilhard`, `UM+EFX`)** using the
`(d, d + 1) = (8, 9)` gadget edge weight repair on `(w_i^2, w_i^3)`. -/
def umEFXBuild (M : MCISInstance) : EncodedGraphicalInstance where
  numAgents := M.numVerts + 4 * M.classes.length
  edges :=
    (M.edges.map fun e => ⟨e.1, e.2, 1, 1⟩) ++
    ((List.range M.classes.length).flatMap fun i =>
      (M.classes.getD i []).map fun v => ⟨M.numVerts + 4 * i + 1, v, 8, 8⟩) ++
    ((List.range M.classes.length).flatMap fun i =>
      [⟨M.numVerts + 4 * i, M.numVerts + 4 * i + 1, 0, 1⟩,
       ⟨M.numVerts + 4 * i + 1, M.numVerts + 4 * i + 2, 8, 9⟩,
       ⟨M.numVerts + 4 * i + 2, M.numVerts + 4 * i + 3, 8, 0⟩])

/-- Polynomial-time reduction from `RegularMCIS 8` to `UMEFXGraphical`. -/
def umEFXReduce (M : MCISInstance) : EncodedGraphicalInstance :=
  if mcisValid8Bool M then umEFXBuild M else umEFXNo

private theorem umEFXBuild_mem_edges_iff (M : MCISInstance) (e : WeightedEdge) :
    e ∈ (umEFXBuild M).edges ↔
      (∃ p ∈ M.edges, e = ⟨p.1, p.2, 1, 1⟩) ∨
      (∃ (i : ℕ) (hi : i < M.classes.length), ∃ v ∈ M.classes[i],
        e = ⟨M.numVerts + 4 * i + 1, v, 8, 8⟩) ∨
      (∃ i < M.classes.length,
        e = ⟨M.numVerts + 4 * i, M.numVerts + 4 * i + 1, 0, 1⟩ ∨
        e = ⟨M.numVerts + 4 * i + 1, M.numVerts + 4 * i + 2, 8, 9⟩ ∨
        e = ⟨M.numVerts + 4 * i + 2, M.numVerts + 4 * i + 3, 8, 0⟩) := by
  simp only [umEFXBuild, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨p, hp, rfl⟩ | ⟨i, hi, v, hv, rfl⟩) | ⟨i, hi, h3⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · rw [List.getD_eq_getElem _ _ hi] at hv
      exact Or.inr (Or.inl ⟨i, hi, v, hv, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, h3⟩)
  · rintro (⟨p, hp, rfl⟩ | ⟨i, hi, v, hv, rfl⟩ | ⟨i, hi, h3⟩)
    · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, v, by rwa [List.getD_eq_getElem _ _ hi], rfl⟩)
    · exact Or.inr ⟨i, hi, h3⟩

private theorem umEFXBuild_wellFormed {M : MCISInstance} (hwf : M.WellFormed) :
    (umEFXBuild M).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases (umEFXBuild_mem_edges_iff M e).1 he with
      ⟨p, hp, rfl⟩ | ⟨i, hi, v, hv, rfl⟩ | ⟨i, hi, rfl | rfl | rfl⟩
    · have hpv := hwf.edges_valid p hp
      exact ⟨by dsimp [umEFXBuild]; omega, by dsimp [umEFXBuild]; omega, hpv.2.2⟩
    · have hvv := hwf.classes_valid _ (List.getElem_mem hi) v hv
      exact ⟨by dsimp [umEFXBuild]; omega, by dsimp [umEFXBuild]; omega, by dsimp; omega⟩
    · exact ⟨by dsimp [umEFXBuild]; omega, by dsimp [umEFXBuild]; omega, by dsimp; omega⟩
    · exact ⟨by dsimp [umEFXBuild]; omega, by dsimp [umEFXBuild]; omega, by dsimp; omega⟩
    · exact ⟨by dsimp [umEFXBuild]; omega, by dsimp [umEFXBuild]; omega, by dsimp; omega⟩
  · dsimp only [umEFXBuild]
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using hwf.edges_nodup
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i < M.classes.length := List.mem_range.1 hi
        rw [List.getD_eq_getElem _ _ hi', List.map_map]
        refine (hwf.classes_nodup M.classes[i] (List.getElem_mem hi')).map fun v₁ v₂ h => ?_
        have h1 : s(M.numVerts + 4 * i + 1, v₁) = s(M.numVerts + 4 * i + 1, v₂) := h
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, hEq⟩ | ⟨hEq1, hEq2⟩
        · exact hEq
        · exact hEq2.trans hEq1
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hne p hp₁ hp₂ => ?_
        have hi' : i < M.classes.length := List.mem_range.1 hi
        have hj' : j < M.classes.length := List.mem_range.1 hj
        dsimp only at hp₁ hp₂
        rw [List.getD_eq_getElem _ _ hi', List.map_map, List.mem_map] at hp₁
        rw [List.getD_eq_getElem _ _ hj', List.map_map, List.mem_map] at hp₂
        obtain ⟨v₁, hv₁, rfl⟩ := hp₁; obtain ⟨v₂, hv₂, hEq⟩ := hp₂
        have hv₁_lt := hwf.classes_valid _ (List.getElem_mem hi') v₁ hv₁
        have hv₂_lt := hwf.classes_valid _ (List.getElem_mem hj') v₂ hv₂
        have hsym : s(M.numVerts + 4 * j + 1, v₂) = s(M.numVerts + 4 * i + 1, v₁) := hEq
        rw [Sym2.eq_iff] at hsym; omega
    · intro p hp₁ q hq₂ hEq; subst hEq
      simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hp₁ hq₂
      obtain ⟨_, ⟨p₁, hp₁', rfl⟩, rfl⟩ := hp₁
      obtain ⟨_, ⟨i, hi, v, hv, rfl⟩, hsym⟩ := hq₂
      have hpv := hwf.edges_valid p₁ hp₁'
      have hsym' : s(M.numVerts + 4 * i + 1, v) = s(p₁.1, p₁.2) := hsym
      rw [Sym2.eq_iff] at hsym'; omega
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, List.nodup_nil, and_true, not_or, Sym2.eq_iff]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, not_false⟩⟩
      · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hne p hp₁ hp₂ => ?_
        dsimp only at hp₁ hp₂
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with h | h | h <;>
          (rw [Sym2.eq_iff] at h; omega)
    · intro p hp₁ q hq₂ hEq; subst hEq
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hp₁ hq₂
      obtain ⟨_, ⟨j, hj, h3⟩, hsym⟩ := hq₂
      rcases hp₁ with ⟨_, ⟨p₁, hp₁', rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, v, hv, rfl⟩, rfl⟩
      · have hpv := hwf.edges_valid p₁ hp₁'
        rcases h3 with rfl | rfl | rfl
        · change s(M.numVerts + 4 * j, M.numVerts + 4 * j + 1) = s(p₁.1, p₁.2) at hsym
          rw [Sym2.eq_iff] at hsym; omega
        · change s(M.numVerts + 4 * j + 1, M.numVerts + 4 * j + 2) = s(p₁.1, p₁.2) at hsym
          rw [Sym2.eq_iff] at hsym; omega
        · change s(M.numVerts + 4 * j + 2, M.numVerts + 4 * j + 3) = s(p₁.1, p₁.2) at hsym
          rw [Sym2.eq_iff] at hsym; omega
      · rw [List.getD_eq_getElem _ _ hi] at hv
        have hv_lt := hwf.classes_valid _ (List.getElem_mem hi) v hv
        rcases h3 with rfl | rfl | rfl
        · change s(M.numVerts + 4 * j, M.numVerts + 4 * j + 1) =
            s(M.numVerts + 4 * i + 1, v) at hsym
          rw [Sym2.eq_iff] at hsym; omega
        · change s(M.numVerts + 4 * j + 1, M.numVerts + 4 * j + 2) =
            s(M.numVerts + 4 * i + 1, v) at hsym
          rw [Sym2.eq_iff] at hsym; omega
        · change s(M.numVerts + 4 * j + 2, M.numVerts + 4 * j + 3) =
            s(M.numVerts + 4 * i + 1, v) at hsym
          rw [Sym2.eq_iff] at hsym; omega

private theorem umEFXBuild_forward {M : MCISInstance} (hwf : M.WellFormed)
    (hreg : M.IsRegular 8) (hmcis : M.HasMCIS) :
    ∃ φ : (umEFXBuild M).toGraphicalInstance.Allocation,
      (umEFXBuild M).toGraphicalInstance.IsEFX φ ∧
      (umEFXBuild M).toGraphicalInstance.IsUtilitarianMax φ := by
  classical
  have hwfI := umEFXBuild_wellFormed hwf
  obtain ⟨pick, hpick, hind⟩ := (M.hasMCIS_iff).1 hmcis
  set I := (umEFXBuild M).toGraphicalInstance
  let n := M.numVerts
  let k := M.classes.length
  let inS : Fin (umEFXBuild M).numAgents → Prop := fun a => ∃ i : Fin k, (pick i).val = a.val
  let φ : I.Allocation := fun e =>
    let ab := e.1.out
    if ab.1.val < n ∧ ab.2.val < n then
      if inS ab.1 then ab.1 else ab.2
    else if n ≤ ab.1.val ∧ ab.2.val < n then
      if inS ab.2 then ab.1 else ab.2
    else if ab.1.val < n ∧ n ≤ ab.2.val then
      if inS ab.1 then ab.2 else ab.1
    else
      if (ab.1.val - n) % 4 = 0 then ab.2
      else if (ab.2.val - n) % 4 = 0 then ab.1
      else if (ab.1.val - n) % 4 = 2 then ab.1
      else ab.2
  have hor : I.IsOrientation φ := by
    rw [I.isOrientation_iff]
    intro e
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    rw [← hout]; dsimp only [φ]; split_ifs <;> simp
  have hum : I.IsUtilitarianMax φ := by
    rw [isUtilitarianMax_iff_eq_maxUtilSum hwfI, I.utilitarianWelfare_eq_sum_edges]
    have hnd_e : (umEFXBuild M).edges.Nodup := List.Nodup.of_map _ hwfI.2
    have hsum_eq : maxUtilSum (umEFXBuild M) =
        ∑ e ∈ (umEFXBuild M).edges.toFinset, max e.valU e.valV := by
      unfold maxUtilSum; rw [List.sum_toFinset _ hnd_e]
    rw [hsum_eq]; symm
    refine Finset.sum_bij
      (fun (ed : WeightedEdge) (hed : ed ∈ (umEFXBuild M).edges.toFinset) =>
        let hmem := List.mem_toFinset.1 hed
        (⟨s(⟨ed.u, (hwfI.1 ed hmem).1⟩, ⟨ed.v, (hwfI.1 ed hmem).2.1⟩),
          ((umEFXBuild M).toGraphicalInstance_val_edge hwfI hmem).1⟩ : I.graph.edgeSet))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ hEq
      have hsym : s(e₁.u, e₁.v) = s(e₂.u, e₂.v) :=
        congrArg (fun x : I.graph.edgeSet => x.1.map Fin.val) hEq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 he₁)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 he₂)
      have hnd := List.nodup_iff_injective_getElem.1 hwfI.2
      have hfin : (⟨i, by simpa using hi⟩ :
            Fin ((umEFXBuild M).edges.map fun e => s(e.u, e.v)).length) =
          ⟨j, by simpa using hj⟩ := hnd (by simpa using hsym)
      have hij : i = j := by simpa using congrArg Fin.val hfin
      subst hij; rfl
    · intro ⟨p, hp⟩ _
      refine Sym2.ind (fun a b hab => ?_) p hp
      obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff a b).1 hab
      exact ⟨ed, List.mem_toFinset.2 hed, Subtype.ext (sym2_fin_eq_of_map hsym).symm⟩
    · intro ed hed
      have hmem := List.mem_toFinset.1 hed
      have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hmem
      let u : Fin (umEFXBuild M).numAgents := ⟨ed.u, (hwfI.1 ed hmem).1⟩
      let v : Fin (umEFXBuild M).numAgents := ⟨ed.v, (hwfI.1 ed hmem).2.1⟩
      let e : I.graph.edgeSet := ⟨s(u, v), hve.1⟩
      have hout : s(e.1.out.1, e.1.out.2) = s(u, v) := Quot.out_eq e.1
      rcases (umEFXBuild_mem_edges_iff M ed).1 hmem with
        ⟨p, hp, rfl⟩ | ⟨i, hi, w, hw, rfl⟩ | ⟨i, hi, rfl | rfl | rfl⟩
      · change max 1 1 = I.val (φ e) s(u, v)
        have hmem_φ : φ e ∈ s(u, v) := (I.isOrientation_iff.1 hor) e
        rcases Sym2.mem_iff.1 hmem_φ with h1 | h2
        · rw [h1, hve.2.1]; rfl
        · rw [h2, hve.2.2]; rfl
      · change max 8 8 = I.val (φ e) s(u, v)
        have hmem_φ : φ e ∈ s(u, v) := (I.isOrientation_iff.1 hor) e
        rcases Sym2.mem_iff.1 hmem_φ with h1 | h2
        · rw [h1, hve.2.1]; rfl
        · rw [h2, hve.2.2]; rfl
      · change max 0 1 = I.val (φ e) s(u, v)
        have hφv : φ e = v := by
          dsimp only [φ]
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; dsimp only [u, v]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
          · rw [h1, h2]; dsimp only [u, v]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hφv, hve.2.2]; rfl
      · change max 8 9 = I.val (φ e) s(u, v)
        have hφv : φ e = v := by
          dsimp only [φ]
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; dsimp only [u, v]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [h1, h2]; dsimp only [u, v]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hφv, hve.2.2]; rfl
      · change max 8 0 = I.val (φ e) s(u, v)
        have hφu : φ e = u := by
          dsimp only [φ]
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; dsimp only [u, v]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [h1, h2]; dsimp only [u, v]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hφu, hve.2.1]; rfl
  have hEF : I.IsEF φ := by
    rw [I.isEF_iff_forall_maxVal_le_of_isOrientation hor]
    intro a
    by_cases ha : a.val < n
    · have hmax_le : I.maxVal a ≤ 8 := by
        rw [I.maxVal_le_iff]; refine ⟨Nat.zero_le 8, fun ⟨p, hp⟩ => ?_⟩
        refine Sym2.ind (fun x y hxy => ?_) p hp
        obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff x y).1 hxy
        have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
        have hpair : s(x, y) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
          sym2_fin_eq_of_map hsym
        dsimp only; rw [hpair]
        by_cases hm : a ∈ s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩)
        · rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
            ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl | rfl | rfl⟩
          · rcases Sym2.mem_iff.1 hm with h1 | h2
            · rw [h1]; exact le_trans (le_of_eq hve.2.1) (by dsimp only; omega)
            · rw [h2]; exact le_trans (le_of_eq hve.2.2) (by dsimp only; omega)
          · rcases Sym2.mem_iff.1 hm with h1 | h2
            · rw [h1]; exact le_trans (le_of_eq hve.2.1) (by dsimp only; omega)
            · rw [h2]; exact le_trans (le_of_eq hve.2.2) (by dsimp only; omega)
          · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
              (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
          · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
              (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
          · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
              (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
        · rw [I.val_eq_zero_of_notMem a _ hm]; exact Nat.zero_le 8
      refine hmax_le.trans ?_
      obtain ⟨i, hi_mem, hi_uniq⟩ := exists_unique_class_of_wellFormed hwf ha
      by_cases haS : inS a
      · obtain ⟨i₀, hi₀⟩ := haS
        have hpi_eq : i₀ = i := hi_uniq i₀ (hi₀.symm ▸ hpick i₀)
        subst hpi_eq
        let emb : Fin n → Fin (umEFXBuild M).numAgents := fun u =>
          ⟨u.val, by dsimp [umEFXBuild]; omega⟩
        let nbrs := Finset.univ.filter (M.toSimpleGraph.Adj ⟨a.val, ha⟩)
        have hcard : nbrs.card = 8 := (M.isRegular_iff 8).1 hreg ⟨a.val, ha⟩
        have hmap_sub : ∀ u ∈ nbrs,
            ∃ e : I.graph.edgeSet, e.1 = s(a, emb u) ∧ φ e = a ∧ I.val a e.1 = 1 := by
          intro u hu
          have hadj := (Finset.mem_filter.1 hu).2
          obtain ⟨hne, p, hp, hsym⟩ := (M.toSimpleGraph_adj_iff ⟨a.val, ha⟩ u).1 hadj
          have hwe : (⟨p.1, p.2, 1, 1⟩ : WeightedEdge) ∈ (umEFXBuild M).edges :=
            (umEFXBuild_mem_edges_iff M _).2 (Or.inl ⟨p, hp, rfl⟩)
          have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe
          have hpair : s(a, emb u) =
              s(⟨p.1, (hwfI.1 _ hwe).1⟩, ⟨p.2, (hwfI.1 _ hwe).2.1⟩) :=
            sym2_fin_eq_of_map hsym
          let e : I.graph.edgeSet := ⟨s(a, emb u), hpair ▸ hve.1⟩
          have hval1 : I.val a e.1 = 1 := by
            change I.val a s(a, emb u) = 1; rw [hpair]
            rcases Sym2.eq_iff.1 hpair with ⟨h1, _⟩ | ⟨h2, _⟩
            · rw [h1]; exact hve.2.1
            · rw [h2]; exact hve.2.2
          have hnotS_u : ¬inS (emb u) := by
            rintro ⟨j, hj⟩
            have hj_eq : pick j = u := Fin.ext hj
            have hi_eq : pick i₀ = ⟨a.val, ha⟩ := Fin.ext hi₀
            exact hind i₀ j (fun h => hne (hi_eq.symm.trans (h ▸ hj_eq)))
              (hi_eq.symm ▸ hj_eq.symm ▸ hadj)
          have hφe : φ e = a := by
            dsimp only [φ]
            have hout : s(e.1.out.1, e.1.out.2) = s(a, emb u) := Quot.out_eq e.1
            rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, ite_eq_left ⟨ha, u.isLt⟩, ite_eq_left ⟨i₀, hi₀⟩]
            · rw [h1, h2, ite_eq_left ⟨u.isLt, ha⟩, ite_eq_right hnotS_u]
          exact ⟨e, rfl, hφe, hval1⟩
        choose f hf_eq hf_φ hf_val using hmap_sub
        let S := nbrs.attach.image fun u => f u.1 u.2
        have hS_sub : S ⊆ I.bundle φ a := fun e he => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he; exact I.mem_bundle.2 (hf_φ u.1 u.2)
        have hS_card : S.card = 8 := by
          rw [← hcard, ← Finset.card_attach (s := nbrs)]
          refine Finset.card_image_of_injective _ fun u₁ u₂ hEq => ?_
          have hsym : s(a, emb u₁.1) = s(a, emb u₂.1) :=
            (hf_eq u₁.1 u₁.2).symm.trans ((congrArg Subtype.val hEq).trans (hf_eq u₂.1 u₂.2))
          have hne1 : a ≠ emb u₁.1 := fun h =>
            (Finset.mem_filter.1 u₁.2).2.ne
              (Fin.ext (congrArg (Fin.val (n := (umEFXBuild M).numAgents)) h))
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Subtype.ext (Fin.ext (congrArg (Fin.val (n := (umEFXBuild M).numAgents)) h2))
          · exact absurd h2.symm hne1
        rw [I.agentUtil_eq]
        calc 8 = S.card := hS_card.symm
          _ = ∑ _ ∈ S, 1 := by simp
          _ = I.bundleUtil a S := by
              rw [I.bundleUtil_eq_sum]
              exact Finset.sum_congr rfl fun e he => by
                obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he; exact (hf_val u.1 u.2).symm
          _ ≤ I.bundleUtil a (I.bundle φ a) := I.bundleUtil_mono a hS_sub
      · have hwe : (⟨n + 4 * i.val + 1, a.val, 8, 8⟩ : WeightedEdge) ∈ (umEFXBuild M).edges :=
          (umEFXBuild_mem_edges_iff M _).2 (Or.inr (Or.inl ⟨i.val, i.isLt, a.val, hi_mem, rfl⟩))
        have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe
        let w2 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * i.val + 1, (hwfI.1 _ hwe).1⟩
        let e : I.graph.edgeSet := ⟨s(w2, a), hve.1⟩
        have hφe : φ e = a := by
          dsimp only [φ]
          have hout : s(e.1.out.1, e.1.out.2) = s(w2, a) := Quot.out_eq e.1
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, ite_eq_right (by dsimp [w2]; omega),
              ite_eq_left ⟨by dsimp [w2]; omega, ha⟩, ite_eq_right haS]
          · rw [h1, h2, ite_eq_right (by dsimp [w2]; omega),
              ite_eq_right (by dsimp [w2]; omega),
              ite_eq_left ⟨ha, by dsimp [w2]; omega⟩, ite_eq_right haS]
        rw [I.agentUtil_eq]
        calc 8 = I.val a e.1 := hve.2.2.symm
          _ ≤ I.bundleUtil a (I.bundle φ a) := I.val_le_bundleUtil (I.mem_bundle.2 hφe)
    · set iVal := (a.val - n) / 4
      set r := (a.val - n) % 4
      have hi_lt : iVal < k := by have := a.isLt; dsimp [umEFXBuild] at this; omega
      have ha_eq : a.val = n + 4 * iVal + r := by omega
      have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr4 with hr | hr | hr | hr
      · have hmax0 : I.maxVal a ≤ 0 := by
          rw [I.maxVal_le_iff]; refine ⟨le_refl 0, fun ⟨p, hp⟩ => ?_⟩
          refine Sym2.ind (fun x y hxy => ?_) p hp
          obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff x y).1 hxy
          have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
          have hpair : s(x, y) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
            sym2_fin_eq_of_map hsym
          dsimp only; rw [hpair]
          by_cases hm : a ∈ s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩)
          · rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
              ⟨q, hq, rfl⟩ | ⟨j, hj, w, hw, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
            · have hqv := hwf.edges_valid q hq
              rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · have hwv := hwf.classes_valid _ (List.getElem_mem hj) w hw
              rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2
              · rw [h1, hve.2.1]
              · have := congrArg Fin.val h2; dsimp only at this; omega
            · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
          · rw [I.val_eq_zero_of_notMem a _ hm]
        exact hmax0.trans (Nat.zero_le _)
      · have hmax8 : I.maxVal a ≤ 8 := by
          rw [I.maxVal_le_iff]; refine ⟨Nat.zero_le 8, fun ⟨p, hp⟩ => ?_⟩
          refine Sym2.ind (fun x y hxy => ?_) p hp
          obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff x y).1 hxy
          have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
          have hpair : s(x, y) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
            sym2_fin_eq_of_map hsym
          dsimp only; rw [hpair]
          by_cases hm : a ∈ s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩)
          · rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
              ⟨q, hq, rfl⟩ | ⟨j, hj, w, hw, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
            · have hqv := hwf.edges_valid q hq
              rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2
              · rw [h1, hve.2.1]
              · rw [h2, hve.2.2]
            · rcases Sym2.mem_iff.1 hm with h1 | h2
              · rw [h1]; exact le_trans (le_of_eq hve.2.1) (by dsimp only; omega)
              · rw [h2]; exact le_trans (le_of_eq hve.2.2) (by dsimp only; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2
              · rw [h1, hve.2.1]
              · have := congrArg Fin.val h2; dsimp only at this; omega
            · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
          · rw [I.val_eq_zero_of_notMem a _ hm]; exact Nat.zero_le 8
        let i : Fin k := ⟨iVal, hi_lt⟩
        have hwe : (⟨n + 4 * i.val + 1, (pick i).val, 8, 8⟩ : WeightedEdge) ∈
            (umEFXBuild M).edges :=
          (umEFXBuild_mem_edges_iff M _).2 (Or.inr (Or.inl ⟨i.val, i.isLt, (pick i).val,
            hpick i, rfl⟩))
        have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe
        have ha_w2 : (⟨n + 4 * i.val + 1, (hwfI.1 _ hwe).1⟩ : Fin (umEFXBuild M).numAgents) = a :=
          Fin.ext (by dsimp only [i]; omega)
        let si : Fin (umEFXBuild M).numAgents := ⟨(pick i).val, (hwfI.1 _ hwe).2.1⟩
        let e : I.graph.edgeSet := ⟨s(a, si), ha_w2 ▸ hve.1⟩
        have hφe : φ e = a := by
          dsimp only [φ]
          have hout : s(e.1.out.1, e.1.out.2) = s(a, si) := Quot.out_eq e.1
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, ite_eq_right (by omega),
              ite_eq_left ⟨by omega, (pick i).isLt⟩, ite_eq_left ⟨i, rfl⟩]
          · rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by dsimp [si]; omega),
              ite_eq_left ⟨(pick i).isLt, by omega⟩, ite_eq_left ⟨i, rfl⟩]
        have hval8 : I.val a e.1 = 8 := by
          have h1 := hve.2.1; dsimp only at h1; rw [ha_w2] at h1; exact h1
        rw [I.agentUtil_eq]
        exact hmax8.trans (hval8 ▸ I.val_le_bundleUtil (I.mem_bundle.2 hφe))
      · have hmax9 : I.maxVal a ≤ 9 := by
          rw [I.maxVal_le_iff]; refine ⟨Nat.zero_le 9, fun ⟨p, hp⟩ => ?_⟩
          refine Sym2.ind (fun x y hxy => ?_) p hp
          obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff x y).1 hxy
          have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
          have hpair : s(x, y) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
            sym2_fin_eq_of_map hsym
          dsimp only; rw [hpair]
          by_cases hm : a ∈ s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩)
          · rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
              ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl | rfl | rfl⟩ <;>
              (rcases Sym2.mem_iff.1 hm with h1 | h2
               · rw [h1]; exact le_trans (le_of_eq hve.2.1) (by dsimp only; omega)
               · rw [h2]; exact le_trans (le_of_eq hve.2.2) (by dsimp only; omega))
          · rw [I.val_eq_zero_of_notMem a _ hm]; exact Nat.zero_le 9
        have hwe : (⟨n + 4 * iVal + 1, n + 4 * iVal + 2, 8, 9⟩ : WeightedEdge) ∈
            (umEFXBuild M).edges :=
          (umEFXBuild_mem_edges_iff M _).2 (Or.inr (Or.inr ⟨iVal, hi_lt, Or.inr (Or.inl rfl)⟩))
        have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe
        have ha_w3 : (⟨n + 4 * iVal + 2, (hwfI.1 _ hwe).2.1⟩ : Fin (umEFXBuild M).numAgents) = a :=
          Fin.ext (by dsimp only; omega)
        let w2 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * iVal + 1, (hwfI.1 _ hwe).1⟩
        let e : I.graph.edgeSet := ⟨s(w2, a), ha_w3 ▸ hve.1⟩
        have hφe : φ e = a := by
          dsimp only [φ]
          have hout : s(e.1.out.1, e.1.out.2) = s(w2, a) := Quot.out_eq e.1
          rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, ite_eq_right (by dsimp [w2]; omega), ite_eq_right (by omega),
              ite_eq_right (by dsimp [w2]; omega), ite_eq_right (by dsimp [w2]; omega),
              ite_eq_right (by omega), ite_eq_right (by dsimp [w2]; omega)]
          · rw [h1, h2, ite_eq_right (by omega), ite_eq_right (by dsimp [w2]; omega),
              ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by dsimp [w2]; omega), ite_eq_left (by omega)]
        have hval9 : I.val a e.1 = 9 := by
          have h2 := hve.2.2; dsimp only at h2; rw [ha_w3] at h2; exact h2
        rw [I.agentUtil_eq]
        exact hmax9.trans (hval9 ▸ I.val_le_bundleUtil (I.mem_bundle.2 hφe))
      · have hmax0 : I.maxVal a ≤ 0 := by
          rw [I.maxVal_le_iff]; refine ⟨le_refl 0, fun ⟨p, hp⟩ => ?_⟩
          refine Sym2.ind (fun x y hxy => ?_) p hp
          obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff x y).1 hxy
          have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
          have hpair : s(x, y) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
            sym2_fin_eq_of_map hsym
          dsimp only; rw [hpair]
          by_cases hm : a ∈ s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩)
          · rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
              ⟨q, hq, rfl⟩ | ⟨j, hj, w, hw, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
            · have hqv := hwf.edges_valid q hq
              rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · have hwv := hwf.classes_valid _ (List.getElem_mem hj) w hw
              rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
                (have := congrArg Fin.val ‹_›; dsimp only at this; omega)
            · rcases Sym2.mem_iff.1 hm with h1 | h2
              · have := congrArg Fin.val h1; dsimp only at this; omega
              · rw [h2, hve.2.2]
          · rw [I.val_eq_zero_of_notMem a _ hm]
        exact hmax0.trans (Nat.zero_le _)
  exact ⟨φ, hEF.isEFX, hum⟩

private theorem umEFXBuild_reverse {M : MCISInstance} (hwf : M.WellFormed)
    (hreg : M.IsRegular 8)
    (h : ∃ φ : (umEFXBuild M).toGraphicalInstance.Allocation,
      (umEFXBuild M).toGraphicalInstance.IsEFX φ ∧
      (umEFXBuild M).toGraphicalInstance.IsUtilitarianMax φ) :
    M.HasMCIS := by
  classical
  have hwfI := umEFXBuild_wellFormed hwf
  let I := (umEFXBuild M).toGraphicalInstance
  obtain ⟨φ, hEFX, hum⟩ := h
  let n := M.numVerts
  let k := M.classes.length
  have hpick_ex : ∀ i : Fin k,
      ∃ v : Fin n, v.val ∈ M.classes[i.val] ∧
        8 ≤ I.agentUtil φ ⟨v.val, by dsimp [umEFXBuild]; omega⟩ ∧
        ∃ e : I.graph.edgeSet,
          e.1 = s(⟨n + 4 * i.val + 1, by dsimp [umEFXBuild]; omega⟩,
            ⟨v.val, by dsimp [umEFXBuild]; omega⟩) ∧
          φ e = ⟨n + 4 * i.val + 1, by dsimp [umEFXBuild]; omega⟩ := by
    intro i
    let w1 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * i.val, by dsimp [umEFXBuild]; omega⟩
    let w2 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * i.val + 1, by dsimp [umEFXBuild]; omega⟩
    let w3 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * i.val + 2, by dsimp [umEFXBuild]; omega⟩
    let w4 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * i.val + 3, by dsimp [umEFXBuild]; omega⟩
    have hwe12 : (⟨w1.val, w2.val, 0, 1⟩ : WeightedEdge) ∈ (umEFXBuild M).edges :=
      (umEFXBuild_mem_edges_iff M _).2 (Or.inr (Or.inr ⟨i.val, i.isLt, Or.inl rfl⟩))
    have hwe23 : (⟨w2.val, w3.val, 8, 9⟩ : WeightedEdge) ∈ (umEFXBuild M).edges :=
      (umEFXBuild_mem_edges_iff M _).2 (Or.inr (Or.inr ⟨i.val, i.isLt, Or.inr (Or.inl rfl)⟩))
    have hwe34 : (⟨w3.val, w4.val, 8, 0⟩ : WeightedEdge) ∈ (umEFXBuild M).edges :=
      (umEFXBuild_mem_edges_iff M _).2 (Or.inr (Or.inr ⟨i.val, i.isLt, Or.inr (Or.inr rfl)⟩))
    have hv12 := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe12
    have hv23 := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe23
    have hv34 := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hwe34
    let e12 : I.graph.edgeSet := ⟨s(w1, w2), hv12.1⟩
    let e23 : I.graph.edgeSet := ⟨s(w2, w3), hv23.1⟩
    let e34 : I.graph.edgeSet := ⟨s(w3, w4), hv34.1⟩
    have hφ12 : φ e12 = w2 := by
      have hm : I.val (φ e12) e12.1 = 1 :=
        val_eq_max_of_isUtilitarianMax hwfI hum hwe12
      by_contra hne
      have h0 : I.val (φ e12) e12.1 = 0 := by
        by_cases hmem : φ e12 ∈ s(w1, w2)
        · rcases Sym2.mem_iff.1 hmem with h1 | h2
          · rw [h1]; exact hv12.2.1
          · exact absurd h2 hne
        · exact I.val_eq_zero_of_notMem _ _ hmem
      omega
    have hφ23 : φ e23 = w3 := by
      have hm : I.val (φ e23) e23.1 = 9 :=
        val_eq_max_of_isUtilitarianMax hwfI hum hwe23
      by_contra hne
      have hle : I.val (φ e23) e23.1 ≤ 8 := by
        by_cases hmem : φ e23 ∈ s(w2, w3)
        · rcases Sym2.mem_iff.1 hmem with h1 | h2
          · rw [h1]; exact le_of_eq hv23.2.1
          · exact absurd h2 hne
        · rw [I.val_eq_zero_of_notMem _ _ hmem]; exact Nat.zero_le 8
      omega
    have hφ34 : φ e34 = w3 := by
      have hm : I.val (φ e34) e34.1 = 8 :=
        val_eq_max_of_isUtilitarianMax hwfI hum hwe34
      by_contra hne
      have h0 : I.val (φ e34) e34.1 = 0 := by
        by_cases hmem : φ e34 ∈ s(w3, w4)
        · rcases Sym2.mem_iff.1 hmem with h1 | h2
          · exact absurd h1 hne
          · rw [h2]; exact hv34.2.2
        · exact I.val_eq_zero_of_notMem _ _ hmem
      omega
    have he23_ne_34 : e23 ≠ e34 := fun h => by
      have := congrArg (fun x : I.graph.edgeSet => x.1.map Fin.val) h
      change s(w2.val, w3.val) = s(w3.val, w4.val) at this
      rw [Sym2.eq_iff] at this; dsimp only [w2, w3, w4] at this; omega
    have hw2_ge8 : 8 ≤ I.agentUtil φ w2 := by
      have hefx := (I.isEFX_iff.1 hEFX) w2 w3 e34 (I.mem_bundle.2 hφ34)
      have hmem23 : e23 ∈ I.bundle φ w3 \ {e34} :=
        Finset.mem_sdiff.2 ⟨I.mem_bundle.2 hφ23, Finset.notMem_singleton.2 he23_ne_34⟩
      calc 8 = I.val w2 e23.1 := hv23.2.1.symm
        _ ≤ I.bundleUtil w2 (I.bundle φ w3 \ {e34}) := I.val_le_bundleUtil hmem23
        _ ≤ I.agentUtil φ w2 := hefx
    have hex_sel : ∃ e ∈ I.bundle φ w2, e ≠ e12 ∧ 0 < I.val w2 e.1 := by
      by_contra hnone
      push Not at hnone
      have hle1 : I.agentUtil φ w2 = 1 := by
        rw [I.agentUtil_eq, I.bundleUtil_eq_sum]
        calc ∑ e ∈ I.bundle φ w2, I.val w2 e.1
            = ∑ e ∈ (I.bundle φ w2).filter (· = e12), I.val w2 e.1 +
              ∑ e ∈ (I.bundle φ w2).filter (· ≠ e12), I.val w2 e.1 :=
              (Finset.sum_filter_add_sum_filter_not (I.bundle φ w2) (· = e12)
                (fun e => I.val w2 e.1)).symm
          _ = I.val w2 e12.1 + 0 := by
              congr 1
              · have hf : (I.bundle φ w2).filter (· = e12) = {e12} := by
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨h ▸ I.mem_bundle.2 hφ12, h⟩⟩
                rw [hf, Finset.sum_singleton]
              · exact Finset.sum_eq_zero fun e he =>
                  Nat.le_zero.1 (hnone e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2)
          _ = 1 := by rw [add_zero]; exact hv12.2.2
      omega
    obtain ⟨es, hes_b, hes_ne12, hes_pos⟩ := hex_sel
    have hw2_mem : w2 ∈ es.1 := I.mem_of_val_pos hes_pos
    rcases es with ⟨p, hp⟩
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b, I.graph.Adj a b ∧ p = s(a, b) := by
      refine Sym2.ind (fun a b hab => ⟨a, b, hab, rfl⟩) p hp
    dsimp only at hw2_mem
    obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff a b).1 hab
    have hpair_ed : s(a, b) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
      sym2_fin_eq_of_map hsym
    rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
      ⟨q, hq, rfl⟩ | ⟨j, hj, v, hv, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
    · exfalso
      have hqv := hwf.edges_valid q hq
      have hm := hpair_ed ▸ hw2_mem
      rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
        (have := congrArg Fin.val ‹_›; dsimp only [w2] at this; omega)
    · have hv_lt : v < n := hwf.classes_valid _ (List.getElem_mem hj) v hv
      have hm := hpair_ed ▸ hw2_mem
      have hij : j = i.val := by
        rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
          (have := congrArg Fin.val ‹_›; dsimp only [w2] at this; omega)
      subst hij
      let vi : Fin (umEFXBuild M).numAgents := ⟨v, by dsimp [umEFXBuild]; omega⟩
      have hpair_sel : s(a, b) = s(w2, vi) := hpair_ed
      have hvsel := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
      have hes_ne12' : (⟨s(a, b), hp⟩ : I.graph.edgeSet) ≠ e12 := hes_ne12
      have hvi_ge8 : 8 ≤ I.agentUtil φ vi := by
        have hefx := (I.isEFX_iff.1 hEFX) vi w2 e12 (I.mem_bundle.2 hφ12)
        have hmem_s : (⟨s(a, b), hp⟩ : I.graph.edgeSet) ∈ I.bundle φ w2 \ {e12} :=
          Finset.mem_sdiff.2 ⟨hes_b, Finset.notMem_singleton.2 hes_ne12'⟩
        have hval8 : I.val vi s(a, b) = 8 := by rw [hpair_ed]; exact hvsel.2.2
        calc 8 = I.val vi (⟨s(a, b), hp⟩ : I.graph.edgeSet).1 := hval8.symm
          _ ≤ I.bundleUtil vi (I.bundle φ w2 \ {e12}) := I.val_le_bundleUtil hmem_s
          _ ≤ I.agentUtil φ vi := hefx
      exact ⟨⟨v, hv_lt⟩, hv, hvi_ge8, ⟨s(a, b), hp⟩, hpair_sel, I.mem_bundle.1 hes_b⟩
    · exfalso
      have hm := hpair_ed ▸ hw2_mem
      have hij : j = i.val := by
        rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
          (have := congrArg Fin.val ‹_›; dsimp only [w2] at this; omega)
      subst hij
      exact hes_ne12 (Subtype.ext hpair_ed)
    · exfalso
      have hm := hpair_ed ▸ hw2_mem
      have hij : j = i.val := by
        rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
          (have := congrArg Fin.val ‹_›; dsimp only [w2] at this; omega)
      subst hij
      have heq23 : (⟨s(a, b), hp⟩ : I.graph.edgeSet) = e23 := Subtype.ext hpair_ed
      have h1 : φ e23 = w2 := heq23 ▸ I.mem_bundle.1 hes_b
      have hne23 : w2 ≠ w3 := fun h => by
        have hEq := congrArg Fin.val h; dsimp only [w2, w3] at hEq; omega
      exact hne23 (h1.symm.trans hφ23)
    · exfalso
      have hm := hpair_ed ▸ hw2_mem
      rcases Sym2.mem_iff.1 hm with h1 | h2 <;>
        (have := congrArg Fin.val ‹_›; dsimp only [w2] at this; omega)
  choose pick hpick hutil8 hsel_e hsel_eq hsel_φ using hpick_ex
  have hpick_all_G : ∀ i : Fin k, ∀ u : Fin n, M.toSimpleGraph.Adj (pick i) u →
      ∃ e : I.graph.edgeSet,
        e.1 = s(⟨(pick i).val, by dsimp [umEFXBuild]; omega⟩,
          ⟨u.val, by dsimp [umEFXBuild]; omega⟩) ∧
        φ e = ⟨(pick i).val, by dsimp [umEFXBuild]; omega⟩ := by
    intro i u hadj
    let si : Fin (umEFXBuild M).numAgents := ⟨(pick i).val, by dsimp [umEFXBuild]; omega⟩
    let w2 : Fin (umEFXBuild M).numAgents := ⟨n + 4 * i.val + 1, by dsimp [umEFXBuild]; omega⟩
    let P := (I.bundle φ si).filter fun e => 0 < I.val si e.1
    have hP_G : ∀ e ∈ P, ∃ w : Fin n, M.toSimpleGraph.Adj (pick i) w ∧
        e.1 = s(si, ⟨w.val, by dsimp [umEFXBuild]; omega⟩) ∧ I.val si e.1 = 1 := by
      intro e he
      have ⟨he_b, he_pos⟩ := Finset.mem_filter.1 he
      have hsi_mem : si ∈ e.1 := I.mem_of_val_pos he_pos
      rcases e with ⟨p, hp⟩
      obtain ⟨a, b, hab, rfl⟩ : ∃ a b, I.graph.Adj a b ∧ p = s(a, b) := by
        refine Sym2.ind (fun a b hab => ⟨a, b, hab, rfl⟩) p hp
      dsimp only at hsi_mem
      obtain ⟨_, ed, hed, hsym⟩ := ((umEFXBuild M).toSimpleGraph_adj_iff a b).1 hab
      have hpair : s(a, b) = s(⟨ed.u, (hwfI.1 ed hed).1⟩, ⟨ed.v, (hwfI.1 ed hed).2.1⟩) :=
        sym2_fin_eq_of_map hsym
      rcases (umEFXBuild_mem_edges_iff M ed).1 hed with
        ⟨q, hq, rfl⟩ | ⟨j, hj, v, hv, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
      · have hqv := hwf.edges_valid q hq
        have hve := (umEFXBuild M).toGraphicalInstance_val_edge hwfI hed
        have hsi_in := hpair ▸ hsi_mem
        rcases Sym2.mem_iff.1 hsi_in with h1 | h2
        · have h1v : (pick i).val = q.1 :=
            congrArg (Fin.val (n := (umEFXBuild M).numAgents)) h1
          have hadj_q : M.toSimpleGraph.Adj (pick i) ⟨q.2, hqv.2.1⟩ :=
            (M.toSimpleGraph_adj_iff _ _).2 ⟨fun h => hqv.2.2 (h1v.symm.trans (congrArg Fin.val h)),
              q, hq, by rw [h1v]⟩
          exact ⟨⟨q.2, hqv.2.1⟩, hadj_q, hpair.trans (by rw [← h1]),
            by dsimp only; rw [hpair, h1]; exact hve.2.1⟩
        · have h2v : (pick i).val = q.2 :=
            congrArg (Fin.val (n := (umEFXBuild M).numAgents)) h2
          have hadj_q : M.toSimpleGraph.Adj (pick i) ⟨q.1, hqv.1⟩ :=
            (M.toSimpleGraph_adj_iff _ _).2 ⟨fun h => hqv.2.2 ((congrArg Fin.val h).symm.trans h2v),
              q, hq, by rw [h2v, Sym2.eq_swap]⟩
          exact ⟨⟨q.1, hqv.1⟩, hadj_q, hpair.trans (by rw [← h2, Sym2.eq_swap]),
            by dsimp only; rw [hpair, h2]; exact hve.2.2⟩
      · exfalso
        have hsi_in := hpair ▸ hsi_mem
        have hv_eq : (pick i).val = v := by
          rcases Sym2.mem_iff.1 hsi_in with h1 | h2
          · have hEq := congrArg Fin.val h1; have := (pick i).isLt; dsimp only [si] at hEq; omega
          · exact congrArg (Fin.val (n := (umEFXBuild M).numAgents)) h2
        obtain ⟨j₀, _, hj₀_uniq⟩ := exists_unique_class_of_wellFormed hwf (pick i).isLt
        have hj_eq : (⟨j, hj⟩ : Fin k) = i :=
          (hj₀_uniq ⟨j, hj⟩ (hv_eq ▸ hv)).trans (hj₀_uniq i (hpick i)).symm
        have hjv : j = i.val := congrArg Fin.val hj_eq
        subst hjv
        have hpair' : s(a, b) = s(w2, si) := sym2_fin_eq_of_map (by rw [hv_eq]; exact hsym)
        have he_eq : (⟨s(a, b), hp⟩ : I.graph.edgeSet) = hsel_e i :=
          Subtype.ext (hpair'.trans (hsel_eq i).symm)
        have hφ1 : φ (hsel_e i) = si := he_eq ▸ I.mem_bundle.1 he_b
        have hne_ws : si ≠ w2 := fun h => by
          have hEq := congrArg Fin.val h; have := (pick i).isLt; dsimp only [si, w2] at hEq; omega
        exact hne_ws (hφ1.symm.trans (hsel_φ i))
      · exfalso; have hsi_in := hpair ▸ hsi_mem
        rcases Sym2.mem_iff.1 hsi_in with h1 | h2 <;>
          (have hEq := congrArg Fin.val ‹_›; have := (pick i).isLt; dsimp only [si] at hEq; omega)
      · exfalso; have hsi_in := hpair ▸ hsi_mem
        rcases Sym2.mem_iff.1 hsi_in with h1 | h2 <;>
          (have hEq := congrArg Fin.val ‹_›; have := (pick i).isLt; dsimp only [si] at hEq; omega)
      · exfalso; have hsi_in := hpair ▸ hsi_mem
        rcases Sym2.mem_iff.1 hsi_in with h1 | h2 <;>
          (have hEq := congrArg Fin.val ‹_›; have := (pick i).isLt; dsimp only [si] at hEq; omega)
    choose wOf hw_adj hw_eq hw_val using hP_G
    have hsum_P : I.agentUtil φ si = P.card := by
      rw [I.agentUtil_eq, I.bundleUtil_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not (I.bundle φ si) (fun e => 0 < I.val si e.1)]
      have h0 : ∑ e ∈ (I.bundle φ si).filter (fun e => ¬0 < I.val si e.1), I.val si e.1 = 0 :=
        Finset.sum_eq_zero fun e he => Nat.le_zero.1 (not_lt.1 (Finset.mem_filter.1 he).2)
      rw [h0, add_zero]
      calc ∑ e ∈ P, I.val si e.1 = ∑ _ ∈ P, 1 := Finset.sum_congr rfl fun e he => hw_val e he
        _ = P.card := by simp
    have hP_ge8 : 8 ≤ P.card := by have := hutil8 i; rw [hsum_P] at this; omega
    let nbrs := Finset.univ.filter (M.toSimpleGraph.Adj (pick i))
    have hnbrs_card : nbrs.card = 8 := (M.isRegular_iff 8).1 hreg (pick i)
    let img := P.attach.image fun e => wOf e.1 e.2
    have himg_sub : img ⊆ nbrs := fun w hw => by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw_adj e.1 e.2⟩
    have himg_card : img.card = P.card := by
      rw [← Finset.card_attach (s := P)]
      refine Finset.card_image_of_injective _ fun e₁ e₂ hEq => ?_
      apply Subtype.ext; apply Subtype.ext; rw [hw_eq e₁.1 e₁.2, hw_eq e₂.1 e₂.2, hEq]
    have himg_eq : img = nbrs := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hu_img : u ∈ img := himg_eq.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
    obtain ⟨⟨e, heP⟩, _, hu_eq⟩ := Finset.mem_image.1 hu_img
    exact ⟨e, by rw [hw_eq e heP, hu_eq], I.mem_bundle.1 (Finset.mem_filter.1 heP).1⟩
  rw [M.hasMCIS_iff]
  refine ⟨pick, hpick, fun i j hij hadj => ?_⟩
  obtain ⟨e₁, he₁_eq, he₁_φ⟩ := hpick_all_G i (pick j) hadj
  obtain ⟨e₂, he₂_eq, he₂_φ⟩ := hpick_all_G j (pick i) hadj.symm
  have he_eq : e₁ = e₂ := Subtype.ext (he₁_eq.trans (Sym2.eq_swap.trans he₂_eq.symm))
  have hval_eq : (pick i).val = (pick j).val :=
    congrArg (Fin.val (n := (umEFXBuild M).numAgents))
      (he₁_φ.symm.trans ((congrArg φ he_eq).trans he₂_φ))
  have hdisj := List.pairwise_iff_getElem.1 hwf.classes_disjoint
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hdisj i.val j.val i.isLt j.isLt hlt (pick i).val (hpick i) (hval_eq ▸ hpick j)
  · exact hdisj j.val i.val j.isLt i.isLt hgt (pick i).val (hval_eq ▸ hpick j) (hpick i)

theorem umEFXReduce_mem_iff (M : MCISInstance) :
    M ∈ RegularMCIS 8 ↔ umEFXReduce M ∈ UMEFXGraphical := by
  unfold umEFXReduce
  by_cases hv : mcisValid8Bool M = true
  · rw [ite_eq_left hv]
    obtain ⟨hwf, hreg⟩ := (mcisValid8Bool_eq_true_iff M).1 hv
    rw [mem_RegularMCIS_iff, mem_UMEFXGraphical_iff]
    simp only [hwf, hreg, umEFXBuild_wellFormed hwf, true_and]
    exact ⟨umEFXBuild_forward hwf hreg, umEFXBuild_reverse hwf hreg⟩
  · rw [ite_eq_right hv]
    have hnot : M ∉ RegularMCIS 8 := fun h => by
      rw [mem_RegularMCIS_iff] at h
      exact hv ((mcisValid8Bool_eq_true_iff M).2 ⟨h.1, h.2.1⟩)
    exact ⟨fun h => absurd h hnot, fun h => absurd h umEFXNo_not_mem⟩

private theorem computableInPolyTime_umEFXBuild :
    ComputableInPolyTime umEFXBuild encMCISInstance encGraphicalInstance := by
  unfold umEFXBuild
  have hn_u : ComputableInPolyTime (fun M : MCISInstance => M.numVerts)
      encMCISInstance encUnary := encMCISInstance_numVerts_polyTime id'
  have hedges : ComputableInPolyTime (fun M : MCISInstance => M.edges)
      encMCISInstance (encList (encPair encNat encNat)) := encMCISInstance_edges_polyTime id'
  have hcls : ComputableInPolyTime (fun M : MCISInstance => M.classes)
      encMCISInstance (encList (encList encNat)) := encMCISInstance_classes_polyTime id'
  have hk_u : ComputableInPolyTime (fun M : MCISInstance => M.classes.length)
      encMCISInstance encUnary := (length_list (encList encNat)).comp' hcls
  have hnum := unary_add' hn_u (unary_mul' (const 4) hk_u)
  have hG : ComputableInPolyTime
      (fun M : MCISInstance => M.edges.map fun e => (⟨e.1, e.2, 1, 1⟩ : WeightedEdge))
      encMCISInstance (encList encWeightedEdge) := by
    refine mapWithInput hedges ?_
    exact encWeightedEdge_mk_polyTime
      ((fst encNat encNat).comp' (snd encMCISInstance (encPair encNat encNat)))
      ((snd encNat encNat).comp' (snd encMCISInstance (encPair encNat encNat)))
      (const 1) (const 1)
  have hS : ComputableInPolyTime
      (fun M : MCISInstance =>
        (List.range M.classes.length).flatMap fun i =>
          (M.classes.getD i []).map fun v => (⟨M.numVerts + 4 * i + 1, v, 8, 8⟩ : WeightedEdge))
      encMCISInstance (encList encWeightedEdge) := by
    refine flatMapWithInput (unary_range' hk_u) ?_
    have hget := listGetDWithInput (encA := encList encNat)
      (hcls.comp' (fst encMCISInstance encUnary)) (snd encMCISInstance encUnary) []
    refine mapWithInput hget ?_
    have hw2 := unary_to_binary.comp' (unary_add' (unary_add'
      (hn_u.comp' ((fst encMCISInstance encUnary).comp'
        (fst (encPair encMCISInstance encUnary) encNat)))
      (unary_mul' (const 4) ((snd encMCISInstance encUnary).comp'
        (fst (encPair encMCISInstance encUnary) encNat)))) (const 1))
    exact encWeightedEdge_mk_polyTime hw2 (snd (encPair encMCISInstance encUnary) encNat)
      (const 8) (const 8)
  have hP : ComputableInPolyTime
      (fun M : MCISInstance =>
        (List.range M.classes.length).flatMap fun i =>
          [(⟨M.numVerts + 4 * i, M.numVerts + 4 * i + 1, 0, 1⟩ : WeightedEdge),
           ⟨M.numVerts + 4 * i + 1, M.numVerts + 4 * i + 2, 8, 9⟩,
           ⟨M.numVerts + 4 * i + 2, M.numVerts + 4 * i + 3, 8, 0⟩])
      encMCISInstance (encList encWeightedEdge) := by
    have htri : ComputableInPolyTime
        (fun b : ℕ =>
          [(⟨b, b + 1, 0, 1⟩ : WeightedEdge), ⟨b + 1, b + 2, 8, 9⟩, ⟨b + 2, b + 3, 8, 0⟩])
        encUnary (encList encWeightedEdge) := by
      have b0 := unary_to_binary
      have b1 := unary_to_binary.comp' (unary_add' id' (const 1))
      have b2 := unary_to_binary.comp' (unary_add' id' (const 2))
      have b3 := unary_to_binary.comp' (unary_add' id' (const 3))
      have e1 := encWeightedEdge_mk_polyTime b0 b1 (const 0) (const 1)
      have e2 := encWeightedEdge_mk_polyTime b1 b2 (const 8) (const 9)
      have e3 := encWeightedEdge_mk_polyTime b2 b3 (const 8) (const 0)
      exact cons' e1 (cons' e2 (cons' e3 (const [])))
    refine flatMapWithInput (unary_range' hk_u) ?_
    exact htri.comp' (unary_add' (hn_u.comp' (fst encMCISInstance encUnary))
      (unary_mul' (const 4) (snd encMCISInstance encUnary)))
  exact encGraphicalInstance_mk_polyTime hnum (listAppend' (listAppend' hG hS) hP)

theorem computableInPolyTime_umEFXReduce :
    ComputableInPolyTime umEFXReduce encMCISInstance encGraphicalInstance :=
  computableInPolyTime_mcisValid8Bool.ite computableInPolyTime_umEFXBuild (const umEFXNo)

/-- **Theorem 11 (`thm:utilhard`, `main.tex:428-430`):** Deciding the existence of a utilitarian
welfare-maximizing and EFX allocation (`UM+EFX`) is NP-hard. -/
theorem umEFXGraphical_npHard : NPHard encGraphicalInstance UMEFXGraphical :=
  regularMCIS8_npHard.trans
    ⟨umEFXReduce, computableInPolyTime_umEFXReduce, umEFXReduce_mem_iff⟩

/-! ### Corollary 12 (`UM/EFX`) -/

/-- Polynomial-time reduction from `UMEFXGraphical` (`UM+EFX`) to `EFXUtilAtLeast` (`UM/EFX`). -/
def efxUtilAtLeastReduce (I : EncodedGraphicalInstance) : EncodedGraphicalInstance × ℕ :=
  (I, maxUtilSum I)

theorem efxUtilAtLeastReduce_mem_iff (I : EncodedGraphicalInstance) :
    I ∈ UMEFXGraphical ↔ efxUtilAtLeastReduce I ∈ EFXUtilAtLeast := by
  rw [mem_UMEFXGraphical_iff, mem_EFXUtilAtLeast_iff]
  dsimp only [efxUtilAtLeastReduce]
  constructor
  · rintro ⟨hwf, φ, hEFX, hum⟩
    exact ⟨hwf, φ, hEFX, le_of_eq ((isUtilitarianMax_iff_eq_maxUtilSum hwf φ).1 hum).symm⟩
  · rintro ⟨hwf, φ, hEFX, hge⟩
    refine ⟨hwf, φ, hEFX, (isUtilitarianMax_iff_eq_maxUtilSum hwf φ).2 ?_⟩
    exact le_antisymm (utilitarianWelfare_le_maxUtilSum hwf φ) hge

theorem computableInPolyTime_maxUtilSum :
    ComputableInPolyTime maxUtilSum encGraphicalInstance encNat := by
  unfold maxUtilSum
  have hmax_e : ComputableInPolyTime (fun e : WeightedEdge => max e.valU e.valV)
      encWeightedEdge encNat := by
    have hu : ComputableInPolyTime WeightedEdge.valU encWeightedEdge encNat :=
      encWeightedEdge_valU_polyTime id'
    have hv : ComputableInPolyTime WeightedEdge.valV encWeightedEdge encNat :=
      encWeightedEdge_valV_polyTime id'
    exact ((binary_lt' hu hv).ite hv hu).of_enc_eq fun e => by
      by_cases h : e.valU < e.valV
      · simp [h, max_eq_right (Nat.le_of_lt h)]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  have hmap : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => I.edges.map fun e => max e.valU e.valV)
      encGraphicalInstance (encList encNat) :=
    mapWithInput (encGraphicalInstance_edges_polyTime id')
      (hmax_e.comp' (snd encGraphicalInstance encWeightedEdge))
  exact binary_sum.comp' hmap

theorem computableInPolyTime_efxUtilAtLeastReduce :
    ComputableInPolyTime efxUtilAtLeastReduce encGraphicalInstance
      (encPair encGraphicalInstance encNat) :=
  id'.prod computableInPolyTime_maxUtilSum

/-- **Corollary 12 (`main.tex:468-470`):** Deciding the existence of an EFX allocation with
utilitarian welfare at least `w` (`UM/EFX`) is NP-hard. -/
theorem efxUtilAtLeast_npHard :
    NPHard (encPair encGraphicalInstance encNat) EFXUtilAtLeast :=
  umEFXGraphical_npHard.trans
    ⟨efxUtilAtLeastReduce, computableInPolyTime_efxUtilAtLeastReduce,
      efxUtilAtLeastReduce_mem_iff⟩

end Papers.arxiv_2410_14272
