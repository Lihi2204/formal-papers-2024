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

public import Papers.arxiv_2410_14272.Defs
import Mathlib.Tactic.FinCases

/-!
# Structural Results for Envy-Free Graphical Allocations

This module formalizes the structural theorems of Section 3 of Neeldhara Misra and Aditi Sethia,
*"Envy-Free and Efficient Allocations for Graphical Valuations"* (`arXiv:2410.14272`):

* **Theorem 1 (`lem:AllocationToOrientation`, `main.tex:174-177`):** A graphical allocation instance
  admits an EF allocation if and only if it admits an EF orientation (and equivalently, a
  non-wasteful EF orientation).
* **Lemma 2 (`lem:EForientation`, `main.tex:187-190`):** A non-wasteful allocation (or orientation)
  is EF if and only if every agent `i` receives utility at least `v_i^{max}`.
* **Corollary 3 (`cor:EFagent`, `main.tex:206-208`):** If agent `i` receives utility at least
  `v_i^{max}` under a partial orientation, then `i` remains envy-free under every orientation
  extending it.
* **Corollary 4 (`main.tex:211-213`):** For `{0, 1}`-graphical instances, the Price of EF with
  respect to utilitarian social welfare is `1`.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset
open scoped BigOperators ENNReal

namespace GraphicalInstance

section StructuralEF

variable {V : Type*} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
  {I : GraphicalInstance V R} [DecidableEq V] [Fintype I.graph.edgeSet]

/-- Under any envy-free allocation (wasteful or not), every agent receives utility at least its
maximum item value `v_i^{max}`. -/
theorem maxVal_le_agentUtil_of_isEF {φ : I.Allocation} (hEF : I.IsEF φ) (i : V) :
    I.maxVal i ≤ I.agentUtil φ i := by
  rcases lt_or_ge (0 : R) (I.maxVal i) with hpos | hle
  · obtain ⟨e, he⟩ := I.exists_val_eq_maxVal hpos
    calc I.maxVal i = I.val i e.1 := he.symm
      _ ≤ I.bundleUtil i (I.bundle φ (φ e)) := I.val_le_bundleUtil (I.mem_bundle.2 rfl)
      _ ≤ I.agentUtil φ i := (I.isEF_iff.1 hEF) i (φ e)
  · exact hle.trans (I.agentUtil_nonneg φ i)

/-- **Lemma 2 (`lem:EForientation`, orientation form):** An orientation is envy-free if and only
if every agent `i` receives utility at least `v_i^{max}`. -/
theorem isEF_iff_forall_maxVal_le_of_isOrientation {φ : I.Allocation}
    (hor : I.IsOrientation φ) :
    I.IsEF φ ↔ ∀ i : V, I.maxVal i ≤ I.agentUtil φ i := by
  refine ⟨fun hEF => I.maxVal_le_agentUtil_of_isEF hEF, fun hmax => ?_⟩
  rw [I.isEF_iff]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · rw [I.agentUtil_eq]
  · refine (I.bundleUtil_le_maxVal_of_pos_mem hij fun e hφ _ => ?_).trans (hmax i)
    rw [← hφ]
    exact (I.isOrientation_iff.1 hor) e

/-- **Lemma 2 (`lem:EForientation`, non-wasteful form, `main.tex:187-190`):** A non-wasteful
allocation is envy-free if and only if every agent `i` receives utility at least `v_i^{max}`. -/
theorem isEF_iff_forall_maxVal_le_of_isNonWasteful {φ : I.Allocation}
    (hnw : I.IsNonWasteful φ) :
    I.IsEF φ ↔ ∀ i : V, I.maxVal i ≤ I.agentUtil φ i := by
  refine ⟨fun hEF => I.maxVal_le_agentUtil_of_isEF hEF, fun hmax => ?_⟩
  rw [I.isEF_iff]
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · rw [I.agentUtil_eq]
  · refine (I.bundleUtil_le_maxVal_of_pos_mem hij fun e hφ hpos => ?_).trans (hmax i)
    have hjpos : 0 < I.val j e.1 := hφ ▸ (I.isNonWasteful_iff.1 hnw) e ⟨i, hpos⟩
    exact I.mem_of_val_pos hjpos

/-- **Corollary 3 (`cor:EFagent`, `main.tex:206-208`):** If agent `i` receives utility at least
`v_i^{max}` under a partial orientation `ψ`, then `i` remains envy-free under every orientation
`φ` extending `ψ`. -/
theorem agentIsEF_of_partialOrientation_maxVal_le {ψ : I.PartialAllocation} {φ : I.Allocation}
    {i : V} (hmax : I.maxVal i ≤ I.partialAgentUtil ψ i) (hext : I.Extends ψ φ)
    (hor : I.IsOrientation φ) : I.AgentIsEF φ i := by
  rw [I.agentIsEF_iff]
  intro j
  rcases eq_or_ne i j with rfl | hij
  · rw [I.agentUtil_eq]
  · have hor' := I.isOrientation_iff.1 hor
    have hle : I.bundleUtil i (I.bundle φ j) ≤ I.maxVal i :=
      I.bundleUtil_le_maxVal_of_pos_mem hij fun e hφ _ => hφ ▸ hor' e
    exact hle.trans (hmax.trans (I.partialAgentUtil_le_agentUtil hext i))

omit [DecidableEq V] in
/-- Every element of `Sym2 V` has an endpoint. -/
private theorem sym2_nonempty (e : Sym2 V) : ∃ v : V, v ∈ e :=
  Quot.inductionOn e fun p => ⟨p.1, Sym2.mem_mk_left p.1 p.2⟩

/-- **Theorem 1 (`lem:AllocationToOrientation`, non-wasteful orientation refinement):** A graphical
allocation instance admits an EF allocation if and only if it admits a non-wasteful EF orientation.
-/
theorem exists_ef_iff_exists_nonWasteful_ef_orientation :
    (∃ φ : I.Allocation, I.IsEF φ) ↔
      (∃ φ : I.Allocation, I.IsOrientation φ ∧ I.IsNonWasteful φ ∧ I.IsEF φ) := by
  classical
  refine ⟨?_, fun ⟨φ, _, _, hEF⟩ => ⟨φ, hEF⟩⟩
  rintro ⟨φ, hEF⟩
  let φ' : I.Allocation := fun e =>
    if 0 < I.val (φ e) e.1 then φ e
    else if h : ∃ v : V, 0 < I.val v e.1 then Classical.choose h
    else Classical.choose (sym2_nonempty e.1)
  have hor : I.IsOrientation φ' := by
    rw [I.isOrientation_iff]
    intro e
    dsimp only [φ']
    split_ifs with h1 h2
    · exact I.mem_of_val_pos h1
    · exact I.mem_of_val_pos (Classical.choose_spec h2)
    · exact Classical.choose_spec (sym2_nonempty e.1)
  have hnw : I.IsNonWasteful φ' := by
    rw [I.isNonWasteful_iff]
    intro e hex
    dsimp only [φ']
    by_cases h1 : 0 < I.val (φ e) e.1
    · rw [ite_eq_left h1]
      exact h1
    · rw [ite_eq_right h1, dite_eq_left hex]
      exact Classical.choose_spec hex
  have hutil : ∀ i : V, I.agentUtil φ i ≤ I.agentUtil φ' i := by
    intro i
    let P := (I.bundle φ i).filter fun e => 0 < I.val i e.1
    have hP_eq : I.agentUtil φ i = I.bundleUtil i P := by
      rw [I.agentUtil_eq, I.bundleUtil_eq_sum, I.bundleUtil_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not (I.bundle φ i) (fun e => 0 < I.val i e.1)]
      have hzero : ∑ e ∈ (I.bundle φ i).filter (fun e => ¬0 < I.val i e.1), I.val i e.1 = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        exact le_antisymm (not_lt.1 (Finset.mem_filter.1 he).2) (I.val_nonneg i e.1)
      rw [hzero, add_zero]
    have hP_sub : P ⊆ I.bundle φ' i := by
      intro e he
      have ⟨hmem, hpos⟩ := Finset.mem_filter.1 he
      have hφi : φ e = i := I.mem_bundle.1 hmem
      rw [I.mem_bundle]
      dsimp only [φ']
      rw [ite_eq_left (hφi ▸ hpos), hφi]
    rw [hP_eq, I.agentUtil_eq]
    exact I.bundleUtil_mono i hP_sub
  have hEF' : I.IsEF φ' :=
    (I.isEF_iff_forall_maxVal_le_of_isOrientation hor).2 fun i =>
      (I.maxVal_le_agentUtil_of_isEF hEF i).trans (hutil i)
  exact ⟨φ', hor, hnw, hEF'⟩

/-- **Theorem 1 (`lem:AllocationToOrientation`, `main.tex:174-177`):** Given a graphical allocation
instance, there is an EF allocation if and only if there is an EF orientation. -/
theorem exists_ef_iff_exists_ef_orientation :
    (∃ φ : I.Allocation, I.IsEF φ) ↔
      (∃ φ : I.Allocation, I.IsOrientation φ ∧ I.IsEF φ) := by
  constructor
  · intro h
    obtain ⟨φ, hor, -, hEF⟩ := I.exists_ef_iff_exists_nonWasteful_ef_orientation.1 h
    exact ⟨φ, hor, hEF⟩
  · rintro ⟨φ, -, hEF⟩
    exact ⟨φ, hEF⟩

end StructuralEF

end GraphicalInstance

/-! ### Corollary 4: Price of EF with respect to Utilitarian welfare for `{0, 1}`-graphical
instances (`main.tex:211-213`) -/

section PriceOfEFBinary

/-- The complete graph `K₃` on `Fin 3` with uniform symmetric `{0, 1}` valuations `(1, 1)` on all
three edges, serving as a non-degenerate witness that optimal EF welfare is positive. -/
@[expose] def k3BinaryInstance : GraphicalInstance (Fin 3) ℕ where
  graph := ⊤
  val i e := if e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet ∧ i ∈ e then 1 else 0
  val_nonneg _ _ := Nat.zero_le _
  val_eq_zero_of_notMem _ _ h := ite_eq_right fun h' => h h'.2
  val_eq_zero_of_not_edge _ _ h := ite_eq_right fun h' => h h'.1

instance instFintypeK3EdgeSet : Fintype k3BinaryInstance.graph.edgeSet := by
  change Fintype (⊤ : SimpleGraph (Fin 3)).edgeSet
  infer_instance

theorem k3BinaryInstance_isBinary : k3BinaryInstance.IsBinary := by
  rw [k3BinaryInstance.isBinary_iff]
  intro i e
  dsimp only [k3BinaryInstance]
  split_ifs <;> simp

/-- Cyclic orientation of `K₃`: `{0, 1} ↦ 0`, `{1, 2} ↦ 1`, `{2, 0} ↦ 2`. -/
def k3CyclicAlloc : k3BinaryInstance.Allocation := fun e =>
  if (0 : Fin 3) ∈ e.1 ∧ (1 : Fin 3) ∈ e.1 then 0
  else if (1 : Fin 3) ∈ e.1 ∧ (2 : Fin 3) ∈ e.1 then 1
  else 2

theorem k3CyclicAlloc_isOrientation : k3BinaryInstance.IsOrientation k3CyclicAlloc := by
  rw [k3BinaryInstance.isOrientation_iff]
  rintro ⟨e, he⟩
  refine Sym2.ind (fun a b hab => ?_) e he
  have hne : a ≠ b := hab
  dsimp only [k3CyclicAlloc]
  fin_cases a <;> fin_cases b <;> simp_all

theorem k3CyclicAlloc_agentUtil (i : Fin 3) :
    k3BinaryInstance.agentUtil k3CyclicAlloc i = 1 := by
  have he01 : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  have he12 : s((1 : Fin 3), 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  have he20 : s((2 : Fin 3), 0) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by decide
  fin_cases i
  · change k3BinaryInstance.agentUtil k3CyclicAlloc 0 = 1
    have hsub : k3BinaryInstance.bundle k3CyclicAlloc 0 = {⟨s((0 : Fin 3), 1), he01⟩} := by
      ext ⟨e, he⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hne : a ≠ b := hab
      rw [GraphicalInstance.mem_bundle, Finset.mem_singleton, Subtype.ext_iff]
      fin_cases a <;> fin_cases b <;> simp_all [k3CyclicAlloc]
    rw [k3BinaryInstance.agentUtil_eq, hsub, k3BinaryInstance.bundleUtil_singleton]
    simp [k3BinaryInstance]
  · change k3BinaryInstance.agentUtil k3CyclicAlloc 1 = 1
    have hsub : k3BinaryInstance.bundle k3CyclicAlloc 1 = {⟨s((1 : Fin 3), 2), he12⟩} := by
      ext ⟨e, he⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hne : a ≠ b := hab
      rw [GraphicalInstance.mem_bundle, Finset.mem_singleton, Subtype.ext_iff]
      fin_cases a <;> fin_cases b <;> simp_all [k3CyclicAlloc]
    rw [k3BinaryInstance.agentUtil_eq, hsub, k3BinaryInstance.bundleUtil_singleton]
    simp [k3BinaryInstance]
  · change k3BinaryInstance.agentUtil k3CyclicAlloc 2 = 1
    have hsub : k3BinaryInstance.bundle k3CyclicAlloc 2 = {⟨s((2 : Fin 3), 0), he20⟩} := by
      ext ⟨e, he⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hne : a ≠ b := hab
      rw [GraphicalInstance.mem_bundle, Finset.mem_singleton, Subtype.ext_iff]
      fin_cases a <;> fin_cases b <;> simp_all [k3CyclicAlloc]
    rw [k3BinaryInstance.agentUtil_eq, hsub, k3BinaryInstance.bundleUtil_singleton]
    simp [k3BinaryInstance]

theorem k3CyclicAlloc_isEF : k3BinaryInstance.IsEF k3CyclicAlloc := by
  rw [k3BinaryInstance.isEF_iff_forall_maxVal_le_of_isOrientation k3CyclicAlloc_isOrientation]
  intro i
  rw [k3CyclicAlloc_agentUtil i]
  exact k3BinaryInstance.maxVal_le_one_of_isBinary k3BinaryInstance_isBinary i

theorem k3CyclicAlloc_isNonWasteful : k3BinaryInstance.IsNonWasteful k3CyclicAlloc := by
  rw [k3BinaryInstance.isNonWasteful_iff]
  intro e _
  have hor := (k3BinaryInstance.isOrientation_iff.1 k3CyclicAlloc_isOrientation) e
  change 0 < (if e.1 ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet ∧ k3CyclicAlloc e ∈ e.1 then 1 else 0)
  rw [ite_eq_left ⟨e.2, hor⟩]
  exact Nat.one_pos

theorem k3CyclicAlloc_utilitarianWelfare :
    k3BinaryInstance.utilitarianWelfare k3CyclicAlloc = 3 := by
  rw [k3BinaryInstance.utilitarianWelfare_eq_sum]
  simp [k3CyclicAlloc_agentUtil]

/-- **Corollary 4 (`main.tex:211-213`):** For `{0, 1}`-graphical instances, the Price of EF with
respect to utilitarian social welfare is `1`. -/
theorem priceOfEFUtilBinary_eq_one : priceOfEFUtilBinary = 1 := by
  apply le_antisymm
  · refine priceOfEFUtilBinary_le fun n I _ hbin hEF => ?_
    obtain ⟨φ, _, hnw, hφEF⟩ := I.exists_ef_iff_exists_nonWasteful_ef_orientation.1 hEF
    have hum : I.IsUtilitarianMax φ := I.isUtilitarianMax_of_isNonWasteful_binary hbin hnw
    exact instancePoF_le_one_of_exists_fair_opt I hφEF
      (fun ψ => Nat.cast_le.2 ((I.isUtilitarianMax_iff.1 hum) ψ))
  · have hk3_poF :
        instancePoF k3BinaryInstance k3BinaryInstance.IsEF
          (fun φ => (k3BinaryInstance.utilitarianWelfare φ : ℝ≥0∞)) = 1 := by
      have hum : k3BinaryInstance.IsUtilitarianMax k3CyclicAlloc :=
        k3BinaryInstance.isUtilitarianMax_of_isNonWasteful_binary k3BinaryInstance_isBinary
          k3CyclicAlloc_isNonWasteful
      refine instancePoF_eq_one_of_exists_fair_opt k3BinaryInstance k3CyclicAlloc_isEF
        (fun ψ => Nat.cast_le.2 ((k3BinaryInstance.isUtilitarianMax_iff.1 hum) ψ))
        ?_ (ENNReal.natCast_ne_top _)
      rw [k3CyclicAlloc_utilitarianWelfare]
      norm_num
    rw [← hk3_poF]
    exact le_priceOfEFUtilBinary 3 k3BinaryInstance k3BinaryInstance_isBinary
      ⟨k3CyclicAlloc, k3CyclicAlloc_isEF⟩

end PriceOfEFBinary

end Papers.arxiv_2410_14272
