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

public import Papers.arxiv_2410_14272.BinaryAlgorithms
public import Papers.arxiv_2410_14272.BinaryWelfare
public import Papers.arxiv_2410_14272.EFHardness
public import Papers.arxiv_2410_14272.LenstraFPT
public import Papers.arxiv_2410_14272.StructuralEF
public import Papers.arxiv_2410_14272.TernaryPoF
public import Papers.arxiv_2410_14272.VertexCoverFPT
public import Papers.arxiv_2410_14272.WelfareHardness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Non-Degenerate Witnesses and Source-Note Examples

This module provides concrete, non-degenerate (`n ≥ 3`, nonzero edges) witnesses certifying joint
satisfiability and non-triviality of every main carrier and decision language formalized from
Neeldhara Misra and Aditi Sethia, *"Envy-Free and Efficient Allocations for Graphical Valuations"*
(`arXiv:2410.14272`), together with:

* The Table 1 (`main.tex:216-229`) non-graphical `{0, 1}` additive valuation instance where every
  complete envy-free allocation allocates an item wastefully;
* A compiling comparison on a 2-regular `K₃` NO-instance of MCIS showing that symmetric `(d, d)`
  weights on `(w_i^2, w_i^3)` in the `thm:utilhard` proof gadget (`main.tex:434, 458`) admit a
  spurious `UM+EFX` allocation, whereas the `(d, d + 1)` weight used in `umEFXBuild` eliminates it.

## Main results

* `Papers.arxiv_2410_14272.witnessK3Binary_mem_BinaryEFGraphical`
* `Papers.arxiv_2410_14272.witnessPath3NoEF_not_mem_EFGraphical`
* `Papers.arxiv_2410_14272.witnessSymTernaryYes_mem_SymmetricTernaryEFGraphical`
* `Papers.arxiv_2410_14272.witnessAsymmetricEF_mem_BoundedUtilityEFGraphical`
* `Papers.arxiv_2410_14272.witnessILPFeasible_mem` and
  `Papers.arxiv_2410_14272.witnessILPInfeasible_not_mem`
* `Papers.arxiv_2410_14272.table1_exists_ef` and
  `Papers.arxiv_2410_14272.table1_no_nonWasteful_ef`
* `Papers.arxiv_2410_14272.umEFX_symmetric_gadget_spurious_yes` and
  `Papers.arxiv_2410_14272.umEFX_repaired_gadget_no`
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible Finset

/-! ### Helper for concrete encoded-instance verification -/

private theorem decodeAllocation_edgeEquiv {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {owners : List ℕ} (hlen : owners.length = I.edges.length)
    (hbound : ∀ w ∈ owners, w < I.numAgents) (hpos : 0 < I.numAgents)
    (idx : Fin I.edges.length) :
    (I.decodeAllocation owners hpos (edgeEquiv hwf idx)).val = owners[idx.val]'(by omega) :=
  I.decodeAllocation_edge hwf hlen hbound hpos idx

private theorem decodeAllocation_isEF_of_orientation_bounds
    {I : EncodedGraphicalInstance} (hwf : I.WellFormed) (hpos : 0 < I.numAgents)
    {owners : List ℕ} (hlen : owners.length = I.edges.length)
    (hbound : ∀ w ∈ owners, w < I.numAgents)
    (hor_list : ∀ idx : Fin I.edges.length,
      owners[idx.val]'(by omega) = I.edges[idx.val].u ∨
        owners[idx.val]'(by omega) = I.edges[idx.val].v)
    (hutil_ge : ∀ i : Fin I.numAgents,
      agentMaxVal I i.val ≤
        ∑ idx : Fin I.edges.length,
          if owners[idx.val]'(by omega) = i.val then
            if I.edges[idx.val].u = i.val then I.edges[idx.val].valU
            else if I.edges[idx.val].v = i.val then I.edges[idx.val].valV
            else 0
          else 0) :
    let φ := I.decodeAllocation owners hpos
    I.toGraphicalInstance.IsOrientation φ ∧ I.toGraphicalInstance.IsEF φ := by
  intro φ
  have hφ : ∀ idx : Fin I.edges.length,
      (φ (edgeEquiv hwf idx)).val = owners[idx.val]'(by omega) := fun idx =>
    I.decodeAllocation_edge hwf hlen hbound hpos idx
  have hor : I.toGraphicalInstance.IsOrientation φ := by
    rw [I.toGraphicalInstance.isOrientation_iff]
    intro e
    obtain ⟨idx, rfl⟩ := (edgeEquiv hwf).surjective e
    change φ (edgeEquiv hwf idx) ∈
      s((⟨I.edges[idx.val].u, _⟩ : Fin I.numAgents), ⟨I.edges[idx.val].v, _⟩)
    rw [Sym2.mem_iff]
    rcases hor_list idx with hu | hv
    · exact Or.inl (Fin.ext ((hφ idx).trans hu))
    · exact Or.inr (Fin.ext ((hφ idx).trans hv))
  refine ⟨hor, (I.toGraphicalInstance.isEF_iff_forall_maxVal_le_of_isOrientation hor).2 fun i => ?_⟩
  rw [← agentMaxVal_eq_maxVal hwf i.isLt, agentUtil_eq_sum_fin hwf φ i]
  refine (hutil_ge i).trans_eq (Finset.sum_congr rfl fun idx _ => ?_)
  have hiff : φ (edgeEquiv hwf idx) = i ↔ owners[idx.val]'(by omega) = i.val := by
    rw [Fin.ext_iff, hφ idx]
  simp only [hiff]

private theorem isBinary_of_edge_vals {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (h : ∀ e ∈ I.edges, (e.valU = 0 ∨ e.valU = 1) ∧ (e.valV = 0 ∨ e.valV = 1)) :
    I.toGraphicalInstance.IsBinary := by
  rw [I.toGraphicalInstance.isBinary_iff]
  intro i p
  by_cases hp : p ∈ I.toGraphicalInstance.graph.edgeSet
  · obtain ⟨idx, hidx⟩ := (edgeEquiv hwf).surjective ⟨p, hp⟩
    have hp_eq : p = (edgeEquiv hwf idx).1 := (congrArg Subtype.val hidx).symm
    rw [hp_eq, val_edgeEquiv hwf idx i]
    have he := h _ (List.getElem_mem idx.isLt)
    split_ifs
    · exact he.1
    · exact he.2
    · exact Or.inl rfl
  · exact Or.inl (I.toGraphicalInstance.val_eq_zero_of_not_edge i p hp)

private theorem isSymmetric_of_edge_vals {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    (h : ∀ e ∈ I.edges, e.valU = e.valV) :
    I.toGraphicalInstance.IsSymmetric := by
  rw [I.toGraphicalInstance.isSymmetric_iff]
  intro u v huv
  have hp : s(u, v) ∈ I.toGraphicalInstance.graph.edgeSet := huv
  obtain ⟨idx, hidx⟩ := (edgeEquiv hwf).surjective ⟨s(u, v), hp⟩
  have hp_eq : s(u, v) = (edgeEquiv hwf idx).1 := (congrArg Subtype.val hidx).symm
  have hmap : s(u.val, v.val) = s(I.edges[idx.val].u, I.edges[idx.val].v) := by
    have h1 := congrArg (Sym2.map Fin.val) hp_eq
    change s(u.val, v.val) = s(I.edges[idx.val].u, I.edges[idx.val].v) at h1
    exact h1
  have hne : I.edges[idx.val].u ≠ I.edges[idx.val].v :=
    (hwf.1 _ (List.getElem_mem idx.isLt)).2.2
  have heq := h _ (List.getElem_mem idx.isLt)
  rw [hp_eq, val_edgeEquiv hwf idx u, val_edgeEquiv hwf idx v]
  rcases Sym2.eq_iff.1 hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hnv : I.edges[idx.val].u ≠ v.val := by omega
    rw [ite_eq_left hu.symm, ite_eq_right hnv, ite_eq_left hv.symm]; exact heq
  · have hnu : I.edges[idx.val].u ≠ u.val := by omega
    rw [ite_eq_right hnu, ite_eq_left hu.symm, ite_eq_left hv.symm]; exact heq.symm

private theorem isTernary_of_edge_vals {I : EncodedGraphicalInstance} (hwf : I.WellFormed)
    {d : ℕ}
    (h : ∀ e ∈ I.edges,
      (e.valU = 0 ∨ e.valU = 1 ∨ e.valU = d) ∧ (e.valV = 0 ∨ e.valV = 1 ∨ e.valV = d)) :
    I.toGraphicalInstance.IsTernary d := by
  rw [I.toGraphicalInstance.isTernary_iff]
  intro i p
  by_cases hp : p ∈ I.toGraphicalInstance.graph.edgeSet
  · obtain ⟨idx, hidx⟩ := (edgeEquiv hwf).surjective ⟨p, hp⟩
    have hp_eq : p = (edgeEquiv hwf idx).1 := (congrArg Subtype.val hidx).symm
    rw [hp_eq, val_edgeEquiv hwf idx i]
    have he := h _ (List.getElem_mem idx.isLt)
    split_ifs
    · exact he.1
    · exact he.2
    · exact Or.inl rfl
  · exact Or.inl (I.toGraphicalInstance.val_eq_zero_of_not_edge i p hp)

/-! ### Non-degenerate witnesses for encoded graphical decision languages -/

section LanguageWitnesses

/-- Encoded `K₃` binary symmetric graphical instance (`3` agents, `3` edges valued `(1, 1)`). -/
@[expose] def witnessK3Binary : EncodedGraphicalInstance :=
  ⟨3, [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, 1, 1⟩]⟩

theorem witnessK3Binary_wellFormed : witnessK3Binary.WellFormed := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [witnessK3Binary, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

theorem witnessK3Binary_isBinary : witnessK3Binary.toGraphicalInstance.IsBinary :=
  isBinary_of_edge_vals witnessK3Binary_wellFormed (by decide)

theorem witnessK3Binary_mem_BinaryEFGraphical : witnessK3Binary ∈ BinaryEFGraphical := by
  rw [mem_BinaryEFGraphical_iff]
  have hspec := decodeAllocation_isEF_of_orientation_bounds witnessK3Binary_wellFormed
    (by decide) (owners := [0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
  exact ⟨witnessK3Binary_wellFormed, witnessK3Binary_isBinary, _, hspec.2⟩

theorem witnessK3Binary_mem_EFGraphical : witnessK3Binary ∈ EFGraphical := by
  rw [mem_EFGraphical_iff]
  have ⟨hwf, _, hEF⟩ := mem_BinaryEFGraphical_iff.1 witnessK3Binary_mem_BinaryEFGraphical
  exact ⟨hwf, hEF⟩

theorem witnessK3Binary_mem_UMEFXGraphical : witnessK3Binary ∈ UMEFXGraphical := by
  rw [mem_UMEFXGraphical_iff]
  have hspec := findEFXBinary_spec witnessK3Binary_wellFormed witnessK3Binary_isBinary (by decide)
  exact ⟨witnessK3Binary_wellFormed, _, hspec.2.1, hspec.2.2⟩

theorem witnessK3Binary_mem_EFXUtilAtLeast : (witnessK3Binary, 3) ∈ EFXUtilAtLeast := by
  rw [mem_EFXUtilAtLeast_iff]
  have hspec := decodeAllocation_isEF_of_orientation_bounds witnessK3Binary_wellFormed
    (by decide) (owners := [0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨witnessK3Binary_wellFormed, _, hspec.2.isEFX, ?_⟩
  have hutil : witnessK3Binary.toGraphicalInstance.utilitarianWelfare
      (witnessK3Binary.decodeAllocation [0, 1, 2] (by decide)) = 3 := by
    rw [witnessK3Binary.toGraphicalInstance.utilitarianWelfare_eq_sum]
    have hagent : ∀ i : Fin witnessK3Binary.numAgents,
        witnessK3Binary.toGraphicalInstance.agentUtil
          (witnessK3Binary.decodeAllocation [0, 1, 2] (by decide)) i = 1 := fun i => by
      rw [agentUtil_eq_sum_fin witnessK3Binary_wellFormed]
      let ow : List ℕ := [0, 1, 2]
      have hφ : ∀ idx : Fin witnessK3Binary.edges.length,
          (witnessK3Binary.decodeAllocation ow (by decide)
            (edgeEquiv witnessK3Binary_wellFormed idx)).val = ow[idx.val]'idx.isLt :=
        fun idx => decodeAllocation_edgeEquiv witnessK3Binary_wellFormed
          (by decide) (by decide) (by decide) idx
      have hcongr : (∑ idx : Fin witnessK3Binary.edges.length,
          if witnessK3Binary.decodeAllocation ow (by decide)
              (edgeEquiv witnessK3Binary_wellFormed idx) = i then
            if witnessK3Binary.edges[idx.val].u = i.val then witnessK3Binary.edges[idx.val].valU
            else if witnessK3Binary.edges[idx.val].v = i.val then
              witnessK3Binary.edges[idx.val].valV
            else 0
          else 0) =
          ∑ idx : Fin witnessK3Binary.edges.length,
            if ow[idx.val]'idx.isLt = i.val then
              if witnessK3Binary.edges[idx.val].u = i.val then witnessK3Binary.edges[idx.val].valU
              else if witnessK3Binary.edges[idx.val].v = i.val then
                witnessK3Binary.edges[idx.val].valV
              else 0
            else 0 := Finset.sum_congr rfl fun idx _ => by
        simp only [Fin.ext_iff, hφ idx]
      rw [hcongr]
      fin_cases i <;> decide
    have hsum : (∑ i : Fin witnessK3Binary.numAgents,
        witnessK3Binary.toGraphicalInstance.agentUtil
          (witnessK3Binary.decodeAllocation [0, 1, 2] (by decide)) i) =
        ∑ _i : Fin witnessK3Binary.numAgents, 1 := Finset.sum_congr rfl fun i _ => hagent i
    rw [hsum]
    decide
  exact le_of_eq hutil.symm

theorem witnessK3Binary_mem_EFXEgalAtLeast : (witnessK3Binary, 1) ∈ EFXEgalAtLeast := by
  rw [mem_EFXEgalAtLeast_iff]
  have hspec := decodeAllocation_isEF_of_orientation_bounds witnessK3Binary_wellFormed
    (by decide) (owners := [0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨witnessK3Binary_wellFormed, _, hspec.2.isEFX, ?_⟩
  have hne : Nonempty (Fin witnessK3Binary.numAgents) := ⟨⟨0, by decide⟩⟩
  rw [witnessK3Binary.toGraphicalInstance.le_egalitarianWelfare_iff]
  intro i
  have hmax := witnessK3Binary.toGraphicalInstance.maxVal_le_agentUtil_of_isEF hspec.2 i
  rw [← agentMaxVal_eq_maxVal witnessK3Binary_wellFormed i.isLt] at hmax
  have h1 : 1 ≤ agentMaxVal witnessK3Binary i.val := by fin_cases i <;> decide
  exact h1.trans hmax

theorem witnessK3Binary_mem_BoundedUtilityEFGraphical :
    witnessK3Binary ∈ BoundedUtilityEFGraphical 2 := by
  rw [mem_BoundedUtilityEFGraphical_iff]
  have ⟨hwf, hEF⟩ := mem_EFGraphical_iff.1 witnessK3Binary_mem_EFGraphical
  exact ⟨hwf, by decide, hEF⟩

/-- `3`-agent path `P₃` with two symmetric `(1, 1)` edges: binary, well-formed, and admitting no
envy-free allocation (by pigeonholing, `2 < 3`). -/
@[expose] def witnessPath3NoEF : EncodedGraphicalInstance :=
  ⟨3, [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩]⟩

theorem witnessPath3NoEF_wellFormed : witnessPath3NoEF.WellFormed := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [witnessPath3NoEF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

theorem witnessPath3NoEF_isBinary : witnessPath3NoEF.toGraphicalInstance.IsBinary :=
  isBinary_of_edge_vals witnessPath3NoEF_wellFormed (by decide)

theorem witnessPath3NoEF_not_mem_EFGraphical : witnessPath3NoEF ∉ EFGraphical := by
  rw [mem_EFGraphical_iff]
  rintro ⟨_, φ, hEF⟩
  have hge : ∀ i : Fin witnessPath3NoEF.numAgents,
      1 ≤ witnessPath3NoEF.toGraphicalInstance.agentUtil φ i := fun i => by
    have hmax := witnessPath3NoEF.toGraphicalInstance.maxVal_le_agentUtil_of_isEF hEF i
    rw [← agentMaxVal_eq_maxVal witnessPath3NoEF_wellFormed i.isLt] at hmax
    have h1 : 1 ≤ agentMaxVal witnessPath3NoEF i.val := by fin_cases i <;> decide
    exact h1.trans hmax
  have hsum_ge : 3 ≤ witnessPath3NoEF.toGraphicalInstance.utilitarianWelfare φ := by
    rw [witnessPath3NoEF.toGraphicalInstance.utilitarianWelfare_eq_sum]
    calc 3 = ∑ _i : Fin 3, 1 := by decide
      _ ≤ ∑ i : Fin 3, witnessPath3NoEF.toGraphicalInstance.agentUtil φ i :=
        Finset.sum_le_sum fun i _ => hge i
  have hsum_le : witnessPath3NoEF.toGraphicalInstance.utilitarianWelfare φ ≤ 2 := by
    rw [witnessPath3NoEF.toGraphicalInstance.utilitarianWelfare_eq_sum_edges,
      ← Equiv.sum_comp (edgeEquiv witnessPath3NoEF_wellFormed)]
    calc ∑ idx : Fin witnessPath3NoEF.edges.length,
          witnessPath3NoEF.toGraphicalInstance.val
            (φ (edgeEquiv witnessPath3NoEF_wellFormed idx))
            (edgeEquiv witnessPath3NoEF_wellFormed idx).1
        ≤ ∑ _idx : Fin witnessPath3NoEF.edges.length, 1 := Finset.sum_le_sum fun idx _ => by
          rw [val_edgeEquiv witnessPath3NoEF_wellFormed]
          fin_cases idx <;> split_ifs <;> decide
      _ = 2 := by decide
  omega

/-- Non-degenerate `4`-agent, `4`-edge symmetric `{0, 1, 8}`-graphical YES-instance: a triangle of
`(8, 8)` edges on `{0, 1, 2}` plus a `(1, 1)` pendant edge `(2, 3)`. -/
@[expose] def witnessSymTernaryYes : EncodedGraphicalInstance :=
  ⟨4, [⟨0, 1, 8, 8⟩, ⟨1, 2, 8, 8⟩, ⟨2, 0, 8, 8⟩, ⟨2, 3, 1, 1⟩]⟩

theorem witnessSymTernaryYes_wellFormed : witnessSymTernaryYes.WellFormed := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [witnessSymTernaryYes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem witnessSymTernaryYes_mem_SymmetricTernaryEFGraphical :
    witnessSymTernaryYes ∈ SymmetricTernaryEFGraphical 8 := by
  rw [mem_SymmetricTernaryEFGraphical_iff]
  have hspec := decodeAllocation_isEF_of_orientation_bounds witnessSymTernaryYes_wellFormed
    (by decide) (owners := [0, 1, 2, 3]) (by decide) (by decide) (by decide) (by decide)
  exact ⟨witnessSymTernaryYes_wellFormed,
    isSymmetric_of_edge_vals witnessSymTernaryYes_wellFormed (by decide),
    isTernary_of_edge_vals witnessSymTernaryYes_wellFormed (by decide), _, hspec.2⟩

/-- Non-degenerate `3`-agent asymmetric multi-valued graphical YES-instance with distinct utilities
`{0, 1, 2, 3, 5}`. -/
@[expose] def witnessAsymmetricEF : EncodedGraphicalInstance :=
  ⟨3, [⟨0, 1, 2, 0⟩, ⟨1, 2, 3, 3⟩, ⟨2, 0, 5, 1⟩]⟩

theorem witnessAsymmetricEF_wellFormed : witnessAsymmetricEF.WellFormed := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [witnessAsymmetricEF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

theorem witnessAsymmetricEF_mem_BoundedUtilityEFGraphical :
    witnessAsymmetricEF ∈ BoundedUtilityEFGraphical 5 := by
  rw [mem_BoundedUtilityEFGraphical_iff]
  have hspec := decodeAllocation_isEF_of_orientation_bounds witnessAsymmetricEF_wellFormed
    (by decide) (owners := [0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
  exact ⟨witnessAsymmetricEF_wellFormed, by decide, _, hspec.2⟩

/-- Non-trivial feasible 2-variable integer program: `x + y ≤ 5`, `-x ≤ -1`, `-y ≤ -2`. -/
@[expose] def witnessILPFeasible : IntegerProgram :=
  ⟨2, [⟨[1, 1], 5⟩, ⟨[-1, 0], -1⟩, ⟨[0, -1], -2⟩]⟩

theorem witnessILPFeasible_mem : witnessILPFeasible ∈ IntegerProgram.Feasible := by
  refine ⟨![1, 2], fun c hc => ?_⟩
  simp only [witnessILPFeasible, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

/-- LP-feasible but integer-infeasible 1-variable integer program: `2x ≤ 1`, `-2x ≤ -1`. -/
@[expose] def witnessILPInfeasible : IntegerProgram :=
  ⟨1, [⟨[2], 1⟩, ⟨[-2], -1⟩]⟩

theorem witnessILPInfeasible_not_mem : witnessILPInfeasible ∉ IntegerProgram.Feasible := by
  rintro ⟨x, hx⟩
  let z0 : Fin witnessILPInfeasible.numVars := ⟨0, by decide⟩
  have h1 := hx ⟨[2], 1⟩ (by simp [witnessILPInfeasible])
  have h2 := hx ⟨[-2], -1⟩ (by simp [witnessILPInfeasible])
  have hsing : ∀ f : Fin witnessILPInfeasible.numVars → ℤ,
      ∑ j : Fin witnessILPInfeasible.numVars, f j = f z0 := fun f =>
    Finset.sum_eq_single z0 (fun j _ hne => absurd (Fin.ext (by
      have hj : j.val < 1 := j.isLt; change j.val = 0; omega)) hne)
      (fun h => absurd (Finset.mem_univ _) h)
  rw [hsing] at h1 h2
  change 2 * x z0 ≤ 1 at h1
  change -2 * x z0 ≤ -1 at h2
  omega

end LanguageWitnesses

/-! ### Table 1 (`main.tex:216-229`): non-graphical binary valuations require waste for EF -/

section Table1Example

/-- The `3`-agent, `4`-item non-graphical `{0, 1}` additive valuation instance from Table 1
(`main.tex:216-229`): agents `0, 2` value items `{0, 2, 3}` at `1`, while agent `1` values only
item `1` at `1`. -/
@[expose] def table1Valuation : AdditiveValuation 3 4 ℕ where
  weight i g :=
    match i.val, g.val with
    | 0, 0 | 0, 2 | 0, 3 => 1
    | 1, 1 => 1
    | 2, 0 | 2, 2 | 2, 3 => 1
    | _, _ => 0
  weight_nonneg _ _ := Nat.zero_le _

/-- The circled allocation in Table 1 (`g₁ ↦ a₁`, `g₂ ↦ a₂`, `g₃ ↦ a₃`, `g₄ ↦ a₂`), which is
complete and envy-free while allocating `g₄` wastefully to `a₂`. -/
@[expose] def table1Alloc : BundleAllocation 3 4 :=
  BundleAllocation.ofAssignment ![0, 1, 2, 1]

theorem table1_exists_ef :
    table1Alloc.IsComplete ∧
      table1Valuation.toMonotoneValuation.IsEnvyFree table1Alloc := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-- Every complete envy-free allocation of Table 1 allocates at least one item from `{g₁, g₃, g₄}`
wastefully (to `a₂`, who values it at `0`). -/
theorem table1_no_nonWasteful_ef (A : BundleAllocation 3 4) (hcomp : A.IsComplete)
    (hEF : table1Valuation.toMonotoneValuation.IsEnvyFree A) :
    ∃ g : Fin 4, (∃ i : Fin 3, 0 < table1Valuation.weight i g) ∧
      ∃ j : Fin 3, g ∈ A.bundle j ∧ table1Valuation.weight j g = 0 := by
  by_contra hnone
  push Not at hnone
  have hmem : ∀ g : Fin 4, ∃ j : Fin 3, g ∈ A.bundle j := fun g => hcomp g
  have h134 : ∀ g ∈ ({0, 2, 3} : Finset (Fin 4)), g ∈ A.bundle 0 ∨ g ∈ A.bundle 2 := by
    intro g hg
    obtain ⟨j, hj⟩ := hmem g
    have hpos : ∃ i : Fin 3, 0 < table1Valuation.weight i g :=
      ⟨0, by fin_cases g <;> simp_all [table1Valuation]⟩
    have hj_ne0 : table1Valuation.weight j g ≠ 0 := hnone g hpos j hj
    fin_cases g <;> fin_cases j <;> simp_all [table1Valuation]
  let S : Finset (Fin 4) := {0, 2, 3}
  have hS_sub : S ⊆ (A.bundle 0 ∩ S) ∪ (A.bundle 2 ∩ S) := fun g hg => by
    rcases h134 g hg with h0 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h0, hg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h2, hg⟩)
  have hdisj : Disjoint (A.bundle 0 ∩ S) (A.bundle 2 ∩ S) :=
    (A.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2)).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hcard : 3 ≤ (A.bundle 0 ∩ S).card + (A.bundle 2 ∩ S).card := by
    calc 3 = S.card := by decide
      _ ≤ ((A.bundle 0 ∩ S) ∪ (A.bundle 2 ∩ S)).card := Finset.card_le_card hS_sub
      _ = (A.bundle 0 ∩ S).card + (A.bundle 2 ∩ S).card := Finset.card_union_of_disjoint hdisj
  have hval_eq : ∀ i : Fin 3, i = 0 ∨ i = 2 → ∀ j : Fin 3,
      table1Valuation.bundleVal i (A.bundle j) = (A.bundle j ∩ S).card := by
    intro i hi j
    rw [AdditiveValuation.bundleVal, Finset.card_eq_sum_ones,
      ← Finset.sum_filter_add_sum_filter_not (A.bundle j) (· ∈ S)]
    have hfilt : (A.bundle j).filter (· ∈ S) = A.bundle j ∩ S := by
      ext g; simp
    rw [hfilt]
    have h1 : ∑ g ∈ A.bundle j ∩ S, table1Valuation.weight i g = ∑ _g ∈ A.bundle j ∩ S, 1 :=
      Finset.sum_congr rfl fun g hg => by
        have hgS : g = 0 ∨ g = 2 ∨ g = 3 := by
          simpa [S] using (Finset.mem_inter.1 hg).2
        rcases hi with rfl | rfl <;> rcases hgS with rfl | rfl | rfl <;> decide
    have h2 : ∑ g ∈ (A.bundle j).filter (· ∉ S), table1Valuation.weight i g = 0 :=
      Finset.sum_eq_zero fun g hg => by
        have hnot : g ∉ S := (Finset.mem_filter.1 hg).2
        have hg1 : g = 1 := by
          fin_cases g <;> simp_all [S]
        subst hg1
        rcases hi with rfl | rfl <;> decide
    omega
  have hef02 := hEF 0 2
  have hef20 := hEF 2 0
  simp only [AdditiveValuation.toMonotoneValuation_val] at hef02 hef20
  rw [hval_eq 0 (Or.inl rfl) 0, hval_eq 0 (Or.inl rfl) 2] at hef02
  rw [hval_eq 2 (Or.inr rfl) 2, hval_eq 2 (Or.inr rfl) 0] at hef20
  have hle : (A.bundle 0 ∩ S).card + (A.bundle 2 ∩ S).card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)).trans_eq (by decide : S.card = 3)
  omega

end Table1Example

/-! ### Proof-gadget witness for `thm:utilhard` (`main.tex:434, 458`) -/

section UtilHardGadgetWitness

/-- Minimal 2-regular `K₃` gadget (`V₀ = {0, 1}`, `V₁ = {2}` — a NO-instance of MCIS since `2` is
adjacent to both `0` and `1`) using the source paper's symmetric `(d, d) = (2, 2)` weight on
`(w_i^2, w_i^3)` (`main.tex:434`): agents `0, 1, 2` are `V(K₃)`, `(3, 4, 5, 6)` are
`(w₀¹, w₀², w₀³, w₀⁴)`, and `(7, 8, 9, 10)` are `(w₁¹, w₁², w₁³, w₁⁴)`. -/
@[expose] def umEFXSymmetricGadgetK3 : EncodedGraphicalInstance :=
  ⟨11,
    [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, 1, 1⟩,
     ⟨4, 0, 2, 2⟩, ⟨4, 1, 2, 2⟩, ⟨3, 4, 0, 1⟩, ⟨4, 5, 2, 2⟩, ⟨5, 6, 2, 0⟩,
     ⟨8, 2, 2, 2⟩, ⟨7, 8, 0, 1⟩, ⟨8, 9, 2, 2⟩, ⟨9, 10, 2, 0⟩]⟩

/-- The same 2-regular `K₃` gadget with the asymmetric `(d, d + 1) = (2, 3)` weight on
`(w_i^2, w_i^3)` (matching the `(8, 9)` repair in `WelfareHardness.umEFXBuild`). -/
@[expose] def umEFXRepairedGadgetK3 : EncodedGraphicalInstance :=
  ⟨11,
    [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, 1, 1⟩,
     ⟨4, 0, 2, 2⟩, ⟨4, 1, 2, 2⟩, ⟨3, 4, 0, 1⟩, ⟨4, 5, 2, 3⟩, ⟨5, 6, 2, 0⟩,
     ⟨8, 2, 2, 2⟩, ⟨7, 8, 0, 1⟩, ⟨8, 9, 2, 3⟩, ⟨9, 10, 2, 0⟩]⟩

theorem umEFXSymmetricGadgetK3_wellFormed : umEFXSymmetricGadgetK3.WellFormed := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [umEFXSymmetricGadgetK3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem umEFXRepairedGadgetK3_wellFormed : umEFXRepairedGadgetK3.WellFormed := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [umEFXRepairedGadgetK3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Although `K₃` with classes `{0, 1}, {2}` is a NO-instance of 2-regular MCIS, the symmetric
`(d, d) = (2, 2)` weight on `(w_i^2, w_i^3)` (`main.tex:434`) admits a `UM+EFX` (in fact `UM+EF`)
allocation: orient `(w_i^2, w_i^3)` to `w_i^2`, `(w_i^3, w_i^4)` to `w_i^3`, `(w_i^1, w_i^2)` to
`w_i^2`, and every `(v, w_i^2)` to `v`. -/
theorem umEFX_symmetric_gadget_spurious_yes : umEFXSymmetricGadgetK3 ∈ UMEFXGraphical := by
  rw [mem_UMEFXGraphical_iff]
  let owners : List ℕ := [0, 1, 2, 0, 1, 4, 4, 5, 2, 8, 8, 9]
  have hspec := decodeAllocation_isEF_of_orientation_bounds umEFXSymmetricGadgetK3_wellFormed
    (by decide) (owners := owners) (by decide) (by decide) (by decide) (by decide)
  let φ := umEFXSymmetricGadgetK3.decodeAllocation owners (by decide)
  have hum : umEFXSymmetricGadgetK3.toGraphicalInstance.IsUtilitarianMax φ := by
    rw [umEFXSymmetricGadgetK3.toGraphicalInstance.isUtilitarianMax_iff]
    intro ψ
    rw [umEFXSymmetricGadgetK3.toGraphicalInstance.utilitarianWelfare_eq_sum_edges ψ,
      umEFXSymmetricGadgetK3.toGraphicalInstance.utilitarianWelfare_eq_sum_edges φ,
      ← Equiv.sum_comp (edgeEquiv umEFXSymmetricGadgetK3_wellFormed),
      ← Equiv.sum_comp (edgeEquiv umEFXSymmetricGadgetK3_wellFormed)]
    refine Finset.sum_le_sum fun idx _ => ?_
    have hφ := decodeAllocation_edgeEquiv umEFXSymmetricGadgetK3_wellFormed
      (owners := owners) (by decide) (by decide) (by decide) idx
    have hv1 := val_edgeEquiv umEFXSymmetricGadgetK3_wellFormed idx
      (ψ (edgeEquiv umEFXSymmetricGadgetK3_wellFormed idx))
    have hv2 := val_edgeEquiv umEFXSymmetricGadgetK3_wellFormed idx
      (φ (edgeEquiv umEFXSymmetricGadgetK3_wellFormed idx))
    rw [hv1, hv2]
    dsimp only [φ]
    rw [hφ]
    have hle :
        (if umEFXSymmetricGadgetK3.edges[idx.val].u =
            (ψ (edgeEquiv umEFXSymmetricGadgetK3_wellFormed idx)).val then
          umEFXSymmetricGadgetK3.edges[idx.val].valU
        else if umEFXSymmetricGadgetK3.edges[idx.val].v =
            (ψ (edgeEquiv umEFXSymmetricGadgetK3_wellFormed idx)).val then
          umEFXSymmetricGadgetK3.edges[idx.val].valV else 0) ≤
        max umEFXSymmetricGadgetK3.edges[idx.val].valU
          umEFXSymmetricGadgetK3.edges[idx.val].valV := by
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact Nat.zero_le _
    have heq :
        (if umEFXSymmetricGadgetK3.edges[idx.val].u = owners[idx.val]'idx.isLt then
          umEFXSymmetricGadgetK3.edges[idx.val].valU
        else if umEFXSymmetricGadgetK3.edges[idx.val].v = owners[idx.val]'idx.isLt then
          umEFXSymmetricGadgetK3.edges[idx.val].valV else 0) =
        max umEFXSymmetricGadgetK3.edges[idx.val].valU
          umEFXSymmetricGadgetK3.edges[idx.val].valV := by
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> rfl
    exact hle.trans_eq heq.symm
  exact ⟨umEFXSymmetricGadgetK3_wellFormed, φ, hspec.2.isEFX, hum⟩

/-- Replacing `(d, d) = (2, 2)` by `(d, d + 1) = (2, 3)` on `(w_i^2, w_i^3)` eliminates the
spurious `UM+EFX` allocation on the 2-regular `K₃` NO-instance. -/
theorem umEFX_repaired_gadget_no : umEFXRepairedGadgetK3 ∉ UMEFXGraphical := by
  rw [mem_UMEFXGraphical_iff]
  rintro ⟨_, φ, hEFX, hum⟩
  have hwf := umEFXRepairedGadgetK3_wellFormed
  have hmax : ∀ idx : Fin umEFXRepairedGadgetK3.edges.length,
      umEFXRepairedGadgetK3.toGraphicalInstance.val (φ (edgeEquiv hwf idx))
        (edgeEquiv hwf idx).1 =
        max umEFXRepairedGadgetK3.edges[idx.val].valU
          umEFXRepairedGadgetK3.edges[idx.val].valV := by
    intro idx
    have hopt_ge : (∑ j : Fin umEFXRepairedGadgetK3.edges.length,
          max umEFXRepairedGadgetK3.edges[j.val].valU
            umEFXRepairedGadgetK3.edges[j.val].valV) ≤
        umEFXRepairedGadgetK3.toGraphicalInstance.utilitarianWelfare φ := by
      let bestOwners : List ℕ := [0, 1, 2, 4, 4, 4, 5, 5, 8, 8, 9, 9]
      let best := umEFXRepairedGadgetK3.decodeAllocation bestOwners (by decide)
      have hbest : umEFXRepairedGadgetK3.toGraphicalInstance.utilitarianWelfare best =
          ∑ j : Fin umEFXRepairedGadgetK3.edges.length,
            max umEFXRepairedGadgetK3.edges[j.val].valU
              umEFXRepairedGadgetK3.edges[j.val].valV := by
        rw [umEFXRepairedGadgetK3.toGraphicalInstance.utilitarianWelfare_eq_sum_edges,
          ← Equiv.sum_comp (edgeEquiv hwf)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hb := decodeAllocation_edgeEquiv hwf (owners := bestOwners)
          (by decide) (by decide) (by decide) j
        rw [val_edgeEquiv hwf]
        dsimp only [best]
        rw [hb]
        fin_cases j <;> decide
      exact hbest ▸ (umEFXRepairedGadgetK3.toGraphicalInstance.isUtilitarianMax_iff.1 hum) best
    have hle_each : ∀ j : Fin umEFXRepairedGadgetK3.edges.length,
        umEFXRepairedGadgetK3.toGraphicalInstance.val (φ (edgeEquiv hwf j)) (edgeEquiv hwf j).1 ≤
          max umEFXRepairedGadgetK3.edges[j.val].valU
            umEFXRepairedGadgetK3.edges[j.val].valV := fun j => by
      rw [val_edgeEquiv hwf]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact Nat.zero_le _
    have hsum_eq : ∑ j : Fin umEFXRepairedGadgetK3.edges.length,
        umEFXRepairedGadgetK3.toGraphicalInstance.val (φ (edgeEquiv hwf j)) (edgeEquiv hwf j).1 =
        ∑ j : Fin umEFXRepairedGadgetK3.edges.length,
          max umEFXRepairedGadgetK3.edges[j.val].valU
            umEFXRepairedGadgetK3.edges[j.val].valV := by
      apply le_antisymm (Finset.sum_le_sum fun j _ => hle_each j)
      rw [umEFXRepairedGadgetK3.toGraphicalInstance.utilitarianWelfare_eq_sum_edges,
        ← Equiv.sum_comp (edgeEquiv hwf)] at hopt_ge
      exact hopt_ge
    by_contra hne
    have hlt := lt_of_le_of_ne (hle_each idx) hne
    have hstrict := Finset.sum_lt_sum (fun j _ => hle_each j) ⟨idx, Finset.mem_univ _, hlt⟩
    omega
  have howner : ∀ (idx : Fin umEFXRepairedGadgetK3.edges.length)
      (a : Fin umEFXRepairedGadgetK3.numAgents),
      (∀ b : Fin umEFXRepairedGadgetK3.numAgents, b ≠ a →
        (if umEFXRepairedGadgetK3.edges[idx.val].u = b.val then
            umEFXRepairedGadgetK3.edges[idx.val].valU
          else if umEFXRepairedGadgetK3.edges[idx.val].v = b.val then
            umEFXRepairedGadgetK3.edges[idx.val].valV
          else 0) <
        max umEFXRepairedGadgetK3.edges[idx.val].valU
          umEFXRepairedGadgetK3.edges[idx.val].valV) →
      φ (edgeEquiv hwf idx) = a := by
    intro idx a huniq
    by_contra hne
    have hval := hmax idx
    rw [val_edgeEquiv hwf] at hval
    have hlt := huniq (φ (edgeEquiv hwf idx)) hne
    omega
  -- Forced recipients under utilitarian maximality
  have h5 : φ (edgeEquiv hwf ⟨5, by decide⟩) = ⟨4, by decide⟩ :=
    howner ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h6 : φ (edgeEquiv hwf ⟨6, by decide⟩) = ⟨5, by decide⟩ :=
    howner ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h7 : φ (edgeEquiv hwf ⟨7, by decide⟩) = ⟨5, by decide⟩ :=
    howner ⟨7, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h9 : φ (edgeEquiv hwf ⟨9, by decide⟩) = ⟨8, by decide⟩ :=
    howner ⟨9, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h10 : φ (edgeEquiv hwf ⟨10, by decide⟩) = ⟨9, by decide⟩ :=
    howner ⟨10, by decide⟩ ⟨9, by decide⟩ (by decide)
  have h11 : φ (edgeEquiv hwf ⟨11, by decide⟩) = ⟨9, by decide⟩ :=
    howner ⟨11, by decide⟩ ⟨9, by decide⟩ (by decide)
  -- Helper: lower bound on `agentUtil φ i` from `e_keep ≠ e_rem` both held by `j`
  have hEFX_lb : ∀ (i j : Fin umEFXRepairedGadgetK3.numAgents)
      (k_rem k_keep : Fin umEFXRepairedGadgetK3.edges.length),
      k_rem ≠ k_keep →
      φ (edgeEquiv hwf k_rem) = j →
      φ (edgeEquiv hwf k_keep) = j →
      (if umEFXRepairedGadgetK3.edges[k_keep.val].u = i.val then
          umEFXRepairedGadgetK3.edges[k_keep.val].valU
        else if umEFXRepairedGadgetK3.edges[k_keep.val].v = i.val then
          umEFXRepairedGadgetK3.edges[k_keep.val].valV
        else 0) ≤ umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ i := by
    intro i j k_rem k_keep hne hr hk
    have hmem_rem : edgeEquiv hwf k_rem ∈ umEFXRepairedGadgetK3.toGraphicalInstance.bundle φ j :=
      umEFXRepairedGadgetK3.toGraphicalInstance.mem_bundle.2 hr
    have hmem_keep : edgeEquiv hwf k_keep ∈
        umEFXRepairedGadgetK3.toGraphicalInstance.bundle φ j \ {edgeEquiv hwf k_rem} :=
      Finset.mem_sdiff.2 ⟨umEFXRepairedGadgetK3.toGraphicalInstance.mem_bundle.2 hk,
        Finset.notMem_singleton.2 fun heq => hne ((edgeEquiv hwf).injective heq).symm⟩
    have h := (umEFXRepairedGadgetK3.toGraphicalInstance.val_le_bundleUtil hmem_keep).trans
      ((umEFXRepairedGadgetK3.toGraphicalInstance.isEFX_iff.1 hEFX) i j _ hmem_rem)
    rw [val_edgeEquiv hwf k_keep i] at h
    exact h
  -- Helper: upper bound `agentUtil φ a ≤ 1` when only edge `k` (value ≤ 1) can contribute to `a`
  have hle_one : ∀ (a : Fin umEFXRepairedGadgetK3.numAgents)
      (k : Fin umEFXRepairedGadgetK3.edges.length),
      (∀ idx : Fin umEFXRepairedGadgetK3.edges.length, idx ≠ k →
        φ (edgeEquiv hwf idx) = a →
        (if umEFXRepairedGadgetK3.edges[idx.val].u = a.val then
            umEFXRepairedGadgetK3.edges[idx.val].valU
          else if umEFXRepairedGadgetK3.edges[idx.val].v = a.val then
            umEFXRepairedGadgetK3.edges[idx.val].valV else 0) = 0) →
      (if umEFXRepairedGadgetK3.edges[k.val].u = a.val then
          umEFXRepairedGadgetK3.edges[k.val].valU
        else if umEFXRepairedGadgetK3.edges[k.val].v = a.val then
          umEFXRepairedGadgetK3.edges[k.val].valV else 0) ≤ 1 →
      umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ a ≤ 1 := by
    intro a k hzero hk1
    rw [agentUtil_eq_sum_fin hwf]
    have hsub : ∀ idx : Fin umEFXRepairedGadgetK3.edges.length,
        (if φ (edgeEquiv hwf idx) = a then
          if umEFXRepairedGadgetK3.edges[idx.val].u = a.val then
            umEFXRepairedGadgetK3.edges[idx.val].valU
          else if umEFXRepairedGadgetK3.edges[idx.val].v = a.val then
            umEFXRepairedGadgetK3.edges[idx.val].valV else 0
        else 0) ≤ if idx = k then 1 else 0 := fun idx => by
      by_cases hik : idx = k
      · subst hik; rw [ite_eq_left rfl]
        by_cases hφ : φ (edgeEquiv hwf idx) = a
        · rw [ite_eq_left hφ]; exact hk1
        · rw [ite_eq_right hφ]; exact Nat.zero_le 1
      · rw [ite_eq_right hik]
        by_cases hφ : φ (edgeEquiv hwf idx) = a
        · rw [ite_eq_left hφ]; exact le_of_eq (hzero idx hik hφ)
        · rw [ite_eq_right hφ]
    exact (Finset.sum_le_sum fun idx _ => hsub idx).trans (by simp)
  have hutil4_ge : 2 ≤ umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨4, by decide⟩ := by
    have h := hEFX_lb ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide) h7 h6
    exact le_trans le_rfl h
  have hutil8_ge : 2 ≤ umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨8, by decide⟩ := by
    have h := hEFX_lb ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨11, by decide⟩ ⟨10, by decide⟩
      (by decide) h11 h10
    exact le_trans le_rfl h
  -- Agent 8 must receive edge 8 (`(8, 2)`) since its only other incident edges are 9 (val 1) and
  -- 10 (owned by 9)
  have h8 : φ (edgeEquiv hwf ⟨8, by decide⟩) = ⟨8, by decide⟩ := by
    by_contra hne8
    have hle : umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨8, by decide⟩ ≤ 1 := by
      refine hle_one ⟨8, by decide⟩ ⟨9, by decide⟩ (fun idx hik hφ => ?_) le_rfl
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> dsimp only at hik hφ ⊢
      all_goals first
        | rfl
        | exact absurd (Fin.ext rfl) hik
        | exact absurd hφ hne8
        | (rw [h10] at hφ; cases hφ)
    omega
  -- Agent 2 envies agent 8 unless agent 2 gets utility ≥ 2 (from edges 1 and 2, since edge 8 goes
  -- to 8), forcing BOTH edges 1 and 2 to go to agent 2
  have hutil2_ge : 2 ≤ umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨2, by decide⟩ := by
    have h := hEFX_lb ⟨2, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨8, by decide⟩ (by decide) h9 h8
    exact le_trans le_rfl h
  have h1_to_2 : φ (edgeEquiv hwf ⟨1, by decide⟩) = ⟨2, by decide⟩ := by
    by_contra hne1
    have hle : umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨2, by decide⟩ ≤ 1 := by
      refine hle_one ⟨2, by decide⟩ ⟨2, by decide⟩ (fun idx hik hφ => ?_) le_rfl
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> dsimp only at hik hφ ⊢
      all_goals first
        | rfl
        | exact absurd (Fin.ext rfl) hik
        | exact absurd hφ hne1
        | (rw [h8] at hφ; cases hφ)
    omega
  have h2_to_2 : φ (edgeEquiv hwf ⟨2, by decide⟩) = ⟨2, by decide⟩ := by
    by_contra hne2
    have hle : umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨2, by decide⟩ ≤ 1 := by
      refine hle_one ⟨2, by decide⟩ ⟨1, by decide⟩ (fun idx hik hφ => ?_) le_rfl
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> dsimp only at hik hφ ⊢
      all_goals first
        | rfl
        | exact absurd (Fin.ext rfl) hik
        | exact absurd hφ hne2
        | (rw [h8] at hφ; cases hφ)
    omega
  -- Agent 4 must receive edge 3 (`(4, 0)`) or edge 4 (`(4, 1)`), since edge 5 gives only 1 and
  -- edge 6 goes to 5
  have h3_or_4 : φ (edgeEquiv hwf ⟨3, by decide⟩) = ⟨4, by decide⟩ ∨
      φ (edgeEquiv hwf ⟨4, by decide⟩) = ⟨4, by decide⟩ := by
    by_contra hnor
    push Not at hnor
    have hle : umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨4, by decide⟩ ≤ 1 := by
      refine hle_one ⟨4, by decide⟩ ⟨5, by decide⟩ (fun idx hik hφ => ?_) le_rfl
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> dsimp only at hik hφ ⊢
      all_goals first
        | rfl
        | exact absurd (Fin.ext rfl) hik
        | exact absurd hφ hnor.1
        | exact absurd hφ hnor.2
        | (rw [h6] at hφ; cases hφ)
    omega
  -- Either branch forces agent 0 or agent 1 to get utility ≥ 2, impossible since edges 1 and 2
  -- already went to agent 2
  rcases h3_or_4 with h3 | h4
  · have hutil0_ge : 2 ≤ umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨0, by decide⟩ := by
      have h := hEFX_lb ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩
        (by decide) h5 h3
      exact le_trans le_rfl h
    have hutil0_le : umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨0, by decide⟩ ≤ 1 := by
      refine hle_one ⟨0, by decide⟩ ⟨0, by decide⟩ (fun idx hik hφ => ?_) le_rfl
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> dsimp only at hik hφ ⊢
      all_goals first
        | rfl
        | exact absurd (Fin.ext rfl) hik
        | (rw [h2_to_2] at hφ; cases hφ)
        | (rw [h3] at hφ; cases hφ)
    omega
  · have hutil1_ge : 2 ≤ umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨1, by decide⟩ := by
      have h := hEFX_lb ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨4, by decide⟩
        (by decide) h5 h4
      exact le_trans le_rfl h
    have hutil1_le : umEFXRepairedGadgetK3.toGraphicalInstance.agentUtil φ ⟨1, by decide⟩ ≤ 1 := by
      refine hle_one ⟨1, by decide⟩ ⟨0, by decide⟩ (fun idx hik hφ => ?_) le_rfl
      rcases idx with ⟨m, hm⟩
      have hm12 : m < 12 := hm
      interval_cases m <;> dsimp only at hik hφ ⊢
      all_goals first
        | rfl
        | exact absurd (Fin.ext rfl) hik
        | (rw [h1_to_2] at hφ; cases hφ)
        | (rw [h4] at hφ; cases hφ)
    omega

end UtilHardGadgetWitness

end Papers.arxiv_2410_14272
