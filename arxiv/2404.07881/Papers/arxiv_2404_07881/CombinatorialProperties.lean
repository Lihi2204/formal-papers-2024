module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2404_07881.CombinatorialNegligibility
public import Papers.arxiv_2404_07881.DiagramOperations

/-!
# Stability of $\eqinf$ under Algorithmic Operations and Double-Edge Removal

Formalizes Lemma `lem:eqinf-properties` (`results-statement.tex:85-96`,
`app-omitted-proofs.tex:125-163`), Lemma `lem:remove-double-edge` (`results-statement.tex:104-110`,
`app-omitted-proofs.tex:166-185`), and Lemma `lem:comb-neg-scalar` (`app-scalars.tex:81-88`) of
Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

private theorem multiset_count_finset_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (x : α) :
    (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

private theorem finset_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-! ### Section 1: Removing Hanging Double Edges (`lem:remove-double-edge`) -/

theorem VectorDiagram.remove_double_edge_eqInf {a : ℕ → ℝ} {α : VectorDiagram}
    (ha : IsCombOrderAtMostOneTerm a α) {u w : Fin (α.numNonRoot + 1)}
    (h : α.HasHangingDoubleEdge u w) :
    VectorDiagramEqInf
      (fun n A i ↦ a n * α.evalVector A i)
      (fun n A i ↦ a n * (α.removeHangingDoubleEdge u w h).evalVector A i) := by
  obtain ⟨m, hdec, hexp⟩ := ha
  let α₀ := α.removeHangingDoubleEdge u w h
  let α₂ := α.replaceHangingDoubleEdge u w h
  have h0_exp : α₀.combExponent = α.combExponent := by
    dsimp only [VectorDiagram.combExponent_eq, α₀]
    have hV := α.removeHangingDoubleEdge_numNonRoot h
    have hE := α.removeHangingDoubleEdge_edgeWeight h
    have hI := α.removeHangingDoubleEdge_isolatedSet_card h
    omega
  have h2_exp : α₂.combExponent ≤ α.combExponent - 1 := by
    dsimp only [VectorDiagram.combExponent_eq, α₂]
    have hV : (α.replaceHangingDoubleEdge u w h).numNonRoot = α.numNonRoot := rfl
    have hE := α.replaceHangingDoubleEdge_edgeWeight h
    have hI := α.replaceHangingDoubleEdge_isolatedSet_card_lt h
    omega
  refine ⟨[(fun n ↦ -a n * ((α.numNonRoot : ℝ) * (n : ℝ)⁻¹), α₀), (a, α₂)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨m + 2, ?_, by dsimp only; omega⟩
      have h1 : CoeffDecayHalf (fun n ↦ (-(α.numNonRoot : ℝ)) * (a n * (n : ℝ)⁻¹)) (m + 2) :=
        coeffDecayHalf_const_mul _ (coeffDecayHalf_mul hdec coeffDecayHalf_inv_n)
      obtain ⟨C, hC, hbd⟩ := h1
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      convert hbd n hn using 2; ring
    · exact ⟨m, hdec, by dsimp only; omega⟩
  · intro n hn A _ i
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [α.syntactic_removal h hn A i, div_eq_mul_inv]
    ring

theorem ScalarDiagram.remove_double_edge_eqInf {a : ℕ → ℝ} {α : ScalarDiagram}
    (ha : IsCombOrderAtMostOneScalarTerm a α) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    ScalarDiagramEqInf
      (fun n A ↦ a n * α.evalScalar A)
      (fun n A ↦ a n * (α.removeHangingDoubleEdge u w h).evalScalar A) := by
  obtain ⟨m, hdec, hexp⟩ := ha
  let α₀ := α.removeHangingDoubleEdge u w h
  let α₂ := α.replaceHangingDoubleEdge u w h
  have h0_exp : α₀.combExponent = α.combExponent := by
    dsimp only [ScalarDiagram.combExponent_eq, α₀]
    have hV := α.removeHangingDoubleEdge_numVerts h
    have hE := α.removeHangingDoubleEdge_edgeWeight h
    have hI := α.removeHangingDoubleEdge_isolatedSet_card h
    omega
  have h2_exp : α₂.combExponent ≤ α.combExponent - 1 := by
    dsimp only [ScalarDiagram.combExponent_eq, α₂]
    have hV : (α.replaceHangingDoubleEdge u w h).numVerts = α.numVerts := rfl
    have hE := α.replaceHangingDoubleEdge_edgeWeight h
    have hI := α.replaceHangingDoubleEdge_isolatedSet_card_lt h
    omega
  refine ⟨[(fun n ↦ -a n * (((α.numVerts - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹), α₀), (a, α₂)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨m + 2, ?_, by dsimp only; omega⟩
      have h1 : CoeffDecayHalf (fun n ↦ (-((α.numVerts - 1 : ℕ) : ℝ)) * (a n * (n : ℝ)⁻¹))
          (m + 2) := coeffDecayHalf_const_mul _ (coeffDecayHalf_mul hdec coeffDecayHalf_inv_n)
      obtain ⟨C, hC, hbd⟩ := h1
      refine ⟨C, hC, fun n hn ↦ ?_⟩
      convert hbd n hn using 2; ring
    · exact ⟨m, hdec, by dsimp only; omega⟩
  · intro n hn A _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [α.syntactic_removal h hn A, div_eq_mul_inv]
    ring

/-! ### Section 2: Matrix Multiplication Preserves Order (`lem:eqinf-properties` (i)) -/

theorem VectorDiagram.extendRoot_combExponent (α : VectorDiagram) :
    α.extendRoot.combExponent = α.combExponent := by
  dsimp only [combExponent_eq, extendRoot, edgeWeight]
  rw [α.extendRoot_isolatedSet_card]
  simp only [Multiset.card_cons, Multiset.card_map]
  omega

theorem VectorDiagram.contractWithRoot_combExponent_le (α : VectorDiagram)
    (v : Fin (α.numNonRoot + 1)) :
    (α.contractWithRoot v).combExponent ≤ α.combExponent := by
  suffices hiso : (α.contractWithRoot v).isolatedSet.card ≤ α.isolatedSet.card + 1 by
    have hnum : (α.contractWithRoot v).numNonRoot = α.numNonRoot := rfl
    have hE : (α.contractWithRoot v).edgeWeight = α.edgeWeight + 1 := by
      dsimp only [contractWithRoot, edgeWeight]
      simp only [Multiset.card_cons, Multiset.card_map]; omega
    dsimp only [combExponent_eq]; omega
  let eSwap := Equiv.swap (0 : Fin (α.numNonRoot + 1)) v
  have hsub : (α.contractWithRoot v).isolatedSet.erase v ⊆ α.isolatedSet.map eSwap.toEmbedding := by
    intro w hw
    obtain ⟨hwv, hw_iso⟩ := Finset.mem_erase.mp hw
    simp only [isolatedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw_iso
    refine Finset.mem_map.mpr ⟨eSwap w, ?_, by simp [eSwap]⟩
    simp only [isolatedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hu0 : eSwap w ≠ 0 := by
      intro h0
      have : w = v := by
        have := congrArg eSwap h0
        simpa [eSwap] using this
      exact hwv this
    refine ⟨hu0, fun e he hmem ↦ ?_⟩
    have he_ne_new : e.map eSwap ≠ s(0, v) := by
      intro hEq
      have hw_in : w ∈ s((0 : Fin (α.numNonRoot + 1)), v) := by
        rw [← hEq]; exact Sym2.mem_map.mpr ⟨eSwap w, hmem, by simp [eSwap]⟩
      rcases Sym2.mem_iff.mp hw_in with h0 | hv'
      · exact hw_iso.1 h0
      · exact hwv hv'
    have he_img : e.map eSwap ∈ (α.contractWithRoot v).allEdges := by
      dsimp only [allEdges, contractWithRoot]
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))
    have hw_img : w ∈ e.map eSwap := Sym2.mem_map.mpr ⟨eSwap w, hmem, by simp [eSwap]⟩
    rcases hw_iso.2 (e.map eSwap) he_img hw_img with hd | hcnt
    · left; rwa [sym2_isDiag_map_iff eSwap.injective] at hd
    · right
      dsimp only [allEdges, contractWithRoot] at hcnt
      rw [Multiset.cons_add, Multiset.count_cons_of_ne he_ne_new, ← Multiset.map_add,
        Multiset.count_map_eq_count' _ _ (Sym2.map.injective eSwap.injective)] at hcnt
      exact hcnt
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map] at h1
  by_cases hv_mem : v ∈ (α.contractWithRoot v).isolatedSet
  · rw [← Finset.card_erase_add_one hv_mem]; omega
  · rw [Finset.erase_eq_of_notMem hv_mem] at h1; omega

/-- **Matrix multiplication preserves $\eqinf$** (`lem:eqinf-properties` (i)):
if $x \eqinf y$ then $A x \eqinf A y$. -/
theorem vectorDiagramEqInf_matMul {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hxy : VectorDiagramEqInf x y) :
    VectorDiagramEqInf
      (fun n A i ↦ ∑ j : Fin n, A i j * x n A j)
      (fun n A i ↦ ∑ j : Fin n, A i j * y n A j) := by
  obtain ⟨L, hneg, heq⟩ := hxy
  let expandTerm (t : (ℕ → ℝ) × VectorDiagram) : List ((ℕ → ℝ) × VectorDiagram) :=
    (t.1, t.2.extendRoot) ::
      (List.finRange (t.2.numNonRoot + 1)).map (fun v ↦ (t.1, t.2.contractWithRoot v))
  refine ⟨L.flatMap expandTerm, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, htL, hst⟩ := List.mem_flatMap.mp hs
    obtain ⟨m, hdec, hexp⟩ := hneg t htL
    simp only [expandTerm, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hst
    rcases hst with rfl | ⟨v, rfl⟩
    · exact ⟨m, hdec, by rw [t.2.extendRoot_combExponent]; exact hexp⟩
    · exact ⟨m, hdec, (t.2.contractWithRoot_combExponent_le v).trans hexp⟩
  · intro n hn A hA i
    have hdiff : ∑ j : Fin n, A i j * x n A j - ∑ j : Fin n, A i j * y n A j =
        ∑ j : Fin n, A i j * (x n A j - y n A j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]
    simp_rw [heq n hn A hA]
    clear hneg heq hdiff x y
    induction L with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ih]
      congr 1
      simp_rw [show ∀ j : Fin n, A i j * (t.1 n * t.2.evalVector A j) =
        t.1 n * (A i j * t.2.evalVector A j) by intro j; ring]
      rw [← Finset.mul_sum, t.2.matMul_evalVector hA i, mul_add]
      simp only [expandTerm, List.map_cons, List.sum_cons, List.map_map]
      congr 1
      rw [Finset.mul_sum]
      have hfin_sum : ∀ (k : ℕ) (f : Fin k → ℝ),
          ∑ v : Fin k, f v = ((List.finRange k).map f).sum := fun k f ↦ by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        have hcoe : ((List.finRange k : Multiset (Fin k))) = (Finset.univ : Finset (Fin k)).val :=
          congrArg Finset.val (Fin.univ_def (n := k)).symm
        rw [hcoe]; rfl
      exact hfin_sum _ (fun v ↦ t.1 n * (t.2.contractWithRoot v).evalVector A i)

theorem isOrderAtMostOneVectorExpr_matMul {x : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : IsOrderAtMostOneVectorExpr x) :
    IsOrderAtMostOneVectorExpr (fun n A i ↦ ∑ j : Fin n, A i j * x n A j) := by
  obtain ⟨L, hord, heq⟩ := hx
  let expandTerm (t : (ℕ → ℝ) × VectorDiagram) : List ((ℕ → ℝ) × VectorDiagram) :=
    (t.1, t.2.extendRoot) ::
      (List.finRange (t.2.numNonRoot + 1)).map (fun v ↦ (t.1, t.2.contractWithRoot v))
  refine ⟨L.flatMap expandTerm, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, htL, hst⟩ := List.mem_flatMap.mp hs
    obtain ⟨m, hdec, hexp⟩ := hord t htL
    simp only [expandTerm, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hst
    rcases hst with rfl | ⟨v, rfl⟩
    · exact ⟨m, hdec, by rw [t.2.extendRoot_combExponent]; exact hexp⟩
    · exact ⟨m, hdec, (t.2.contractWithRoot_combExponent_le v).trans hexp⟩
  · intro n hn A hA i
    simp_rw [heq n hn A hA]
    clear hord heq x
    induction L with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ih]
      congr 1
      simp_rw [show ∀ j : Fin n, A i j * (t.1 n * t.2.evalVector A j) =
        t.1 n * (A i j * t.2.evalVector A j) by intro j; ring]
      rw [← Finset.mul_sum, t.2.matMul_evalVector hA i, mul_add]
      simp only [expandTerm, List.map_cons, List.sum_cons, List.map_map]
      congr 1
      rw [Finset.mul_sum]
      have hfin_sum : ∀ (k : ℕ) (f : Fin k → ℝ),
          ∑ v : Fin k, f v = ((List.finRange k).map f).sum := fun k f ↦ by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        have hcoe : ((List.finRange k : Multiset (Fin k))) = (Finset.univ : Finset (Fin k)).val :=
          congrArg Finset.val (Fin.univ_def (n := k)).symm
        rw [hcoe]; rfl
      exact hfin_sum _ (fun v ↦ t.1 n * (t.2.contractWithRoot v).evalVector A i)

/-! ### Section 3: Intersection Diagrams Preserve Order (`lem:eqinf-properties` (ii)) -/

private lemma isolated_fiber_split_le {β : Type*}
    (sγ I : Finset β) (fibCard : β → ℕ) (nG : ℕ)
    (hI_sub : I ⊆ sγ) (hfib_pos : ∀ w ∈ sγ, 0 < fibCard w)
    (hsum_fib : ∑ w ∈ sγ, fibCard w ≤ nG)
    {W1 W2 : Finset β}
    (hW1 : W1 = I.filter (fun w ↦ fibCard w = 1))
    (hW2 : W2 = I.filter (fun w ↦ 2 ≤ fibCard w)) :
    I.card = W1.card + W2.card ∧ W2.card + sγ.card ≤ nG := by
  classical
  have hdisj : Disjoint W1 W2 := by
    rw [hW1, hW2]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : W1 ∪ W2 = I := by
    rw [hW1, hW2]; ext w; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ ?_⟩
    have hpos := hfib_pos w (hI_sub hw)
    by_cases h1 : fibCard w = 1
    · exact Or.inl ⟨hw, h1⟩
    · exact Or.inr ⟨hw, by omega⟩
  have hI_split : I.card = W1.card + W2.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hW2_sub : W2 ⊆ sγ := by rw [hW2]; exact (Finset.filter_subset _ _).trans hI_sub
  have hsplit_s : sγ = W2 ∪ (sγ \ W2) := (Finset.union_sdiff_of_subset hW2_sub).symm
  have hsum_split : ∑ w ∈ sγ, fibCard w =
      (∑ w ∈ W2, fibCard w) + ∑ w ∈ sγ \ W2, fibCard w := by
    conv_lhs => rw [hsplit_s]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hcard_split : sγ.card = W2.card + (sγ \ W2).card := by
    conv_lhs => rw [hsplit_s]
    exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
  have h1 : 2 * W2.card ≤ ∑ w ∈ W2, fibCard w := by
    calc 2 * W2.card = ∑ _w ∈ W2, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ W2, fibCard w := Finset.sum_le_sum fun w hw ↦ by
        rw [hW2] at hw; exact (Finset.mem_filter.mp hw).2
  have h2 : (sγ \ W2).card ≤ ∑ w ∈ sγ \ W2, fibCard w := by
    calc (sγ \ W2).card = ∑ _w ∈ sγ \ W2, 1 := by simp
      _ ≤ ∑ w ∈ sγ \ W2, fibCard w :=
        Finset.sum_le_sum fun w hw ↦ hfib_pos w (Finset.mem_sdiff.mp hw).1
  exact ⟨hI_split, by omega⟩

/-- Combinatorial exponent subadditivity for any intersection pattern of $k$ vector diagrams
(`app-omitted-proofs.tex:148-163`). -/
theorem VectorDiagram.quotientBy_graftFamily_combExponent_le {k : ℕ}
    (α : Fin k → VectorDiagram) (P : IntersectionPattern α) :
    ((VectorDiagram.graftFamily α).quotientBy P.1).combExponent ≤
      ∑ r : Fin k, (α r).combExponent := by
  classical
  let G := VectorDiagram.graftFamily α
  let γ := G.quotientBy P.1
  let q := rootedQuotientMap P.1
  have hE : γ.edgeWeight = ∑ r : Fin k, (α r).edgeWeight := by
    dsimp only [γ, G, VectorDiagram.edgeWeight_eq, VectorDiagram.quotientBy_edges1,
      VectorDiagram.quotientBy_edges2, VectorDiagram.graftFamily_edges1,
      VectorDiagram.graftFamily_edges2]
    simp only [Multiset.card_map]
    have hcard_sum : ∀ (f : Fin k → Multiset (Sym2 (Fin (G.numNonRoot + 1)))),
        (∑ r : Fin k, f r).card = ∑ r : Fin k, (f r).card := fun f ↦ by
      have h : ∀ s : Finset (Fin k), (∑ r ∈ s, f r).card = ∑ r ∈ s, (f r).card := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]
      exact h Finset.univ
    rw [hcard_sum, hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  -- Split γ.isolatedSet into fiber-size-1 vertices W₁ and fiber-size-≥2 vertices W₂
  let nonRootsG : Finset (Fin (G.numNonRoot + 1)) := Finset.univ.erase 0
  let nonRootsγ : Finset (Fin (γ.numNonRoot + 1)) := Finset.univ.erase 0
  let fib (w : Fin (γ.numNonRoot + 1)) := nonRootsG.filter (fun x ↦ q x = w)
  have hfib_pos : ∀ w ∈ nonRootsγ, 0 < (fib w).card := by
    intro w hw
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    obtain ⟨x, hx⟩ := rootedQuotientMap_surjective P.1 w
    have hx0 : x ≠ 0 := fun h0 ↦ hw0 (hx ▸ h0 ▸ rootedQuotientMap_zero P.1)
    exact Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hx⟩⟩
  let W1 := γ.isolatedSet.filter (fun w ↦ (fib w).card = 1)
  let W2 := γ.isolatedSet.filter (fun w ↦ 2 ≤ (fib w).card)
  have hI_sub : γ.isolatedSet ⊆ nonRootsγ := fun w hw ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩
  have hsum_fib : ∑ w ∈ nonRootsγ, (fib w).card ≤ nonRootsG.card := by
    dsimp only [fib]
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := nonRootsG) (t := nonRootsγ) (g := q)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have ⟨hI_split, hW2_raw⟩ := isolated_fiber_split_le nonRootsγ γ.isolatedSet (fun w ↦ (fib w).card)
    nonRootsG.card hI_sub hfib_pos hsum_fib (W1 := W1) (W2 := W2) rfl rfl
  have hW2_le : W2.card + γ.numNonRoot ≤ G.numNonRoot := by
    have hcardG : nonRootsG.card = G.numNonRoot := by simp [nonRootsG]
    have hcardγ : nonRootsγ.card = γ.numNonRoot := by simp [nonRootsγ]
    omega
  -- Bound W1.card ≤ ∑ r, (α r).isolatedSet.card
  have hW1_le : W1.card ≤ ∑ r : Fin k, (α r).isolatedSet.card := by
    let eVert : (Σ j : Fin k, Fin (α j).numNonRoot) ≃ Fin (∑ j : Fin k, (α j).numNonRoot) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let IsoSum := (Finset.univ : Finset (Fin k)).sigma (fun r ↦ (α r).isolatedSet)
    have hIsoSum_card : IsoSum.card = ∑ r : Fin k, (α r).isolatedSet.card := by
      rw [Finset.card_sigma]
    rw [← hIsoSum_card]
    have hsub_img : W1 ⊆ IsoSum.image (fun p ↦ q (graftFamilyIncl α p.1 p.2)) := by
      intro w hw
      obtain ⟨hw_iso, hfib1⟩ := Finset.mem_filter.mp hw
      simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw_iso
      obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by omega : 0 < (fib w).card)
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx_mem).1).1
      have hqx : q x = w := (Finset.mem_filter.mp hx_mem).2
      let p := eVert.symm (x.pred hx0)
      have hinc : graftFamilyIncl α p.1 p.2.succ = x := by
        change (eVert p).succ = x
        rw [eVert.apply_symm_apply, Fin.succ_pred]
      refine Finset.mem_image.mpr ⟨⟨p.1, p.2.succ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩,
        by rw [hinc, hqx]⟩
      simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Fin.succ_ne_zero p.2, fun e he hmem ↦ ?_⟩
      have hq_inj_r : Function.Injective (q ∘ graftFamilyIncl α p.1) := fun a b hab ↦
        P.2 p.1 a b ((rootedQuotientMap_eq_iff P.1 _ _).mp hab)
      have hall_γ : γ.allEdges =
          ∑ r : Fin k, (α r).allEdges.map (Sym2.map (q ∘ graftFamilyIncl α r)) := by
        dsimp only [γ, G, VectorDiagram.allEdges_eq, VectorDiagram.quotientBy_edges1,
          VectorDiagram.quotientBy_edges2, VectorDiagram.graftFamily_edges1,
          VectorDiagram.graftFamily_edges2]
        rw [← Multiset.map_add, ← Finset.sum_add_distrib]
        have hms : ∀ s : Finset (Fin k),
            (∑ r ∈ s, ((α r).edges1.map (Sym2.map (graftFamilyIncl α r)) +
              (α r).edges2.map (Sym2.map (graftFamilyIncl α r)))).map (Sym2.map q) =
            ∑ r ∈ s, ((α r).edges1 + (α r).edges2).map
              (Sym2.map (q ∘ graftFamilyIncl α r)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha, Multiset.map_add, ih]
            congr 1
            rw [Multiset.map_map, Multiset.map_map]
            congr 1
            · refine Multiset.map_congr rfl fun e' _ ↦ ?_
              induction e' using Sym2.ind with | _ u v => rfl
            · refine Multiset.map_congr rfl fun e' _ ↦ ?_
              induction e' using Sym2.ind with | _ u v => rfl
        exact hms Finset.univ
      have he_img : e.map (q ∘ graftFamilyIncl α p.1) ∈ γ.allEdges := by
        rw [hall_γ]
        have hle := Finset.single_le_sum
          (f := fun r ↦ (α r).allEdges.map (Sym2.map (q ∘ graftFamilyIncl α r)))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p.1)
        exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ he)
      have hw_in_e : w ∈ e.map (q ∘ graftFamilyIncl α p.1) :=
        Sym2.mem_map.mpr ⟨p.2.succ, hmem, by dsimp only [Function.comp_apply]; rw [hinc, hqx]⟩
      rcases hw_iso.2 _ he_img hw_in_e with hd | hcnt
      · left; rwa [sym2_isDiag_map_iff hq_inj_r] at hd
      · right
        rw [hall_γ] at hcnt
        have hcnt_sum := multiset_count_finset_sum (Finset.univ : Finset (Fin k))
          (fun r ↦ (α r).allEdges.map (Sym2.map (q ∘ graftFamilyIncl α r)))
          (e.map (q ∘ graftFamilyIncl α p.1))
        rw [hcnt_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)] at hcnt
        have hother0 : ∑ r ∈ Finset.univ.erase p.1,
            ((α r).allEdges.map (Sym2.map (q ∘ graftFamilyIncl α r))).count
              (e.map (q ∘ graftFamilyIncl α p.1)) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_ne : r ≠ p.1 := (Finset.mem_erase.mp hr).1
          rw [Multiset.count_eq_zero]
          intro hmem_r
          obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp hmem_r
          have hw_in_r : w ∈ e'.map (q ∘ graftFamilyIncl α r) := he'_eq ▸ hw_in_e
          obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp hw_in_r
          have hu'0 : u' ≠ 0 := by
            intro h0; subst h0
            have : w = 0 := by
              rw [← hu'_eq]; dsimp only [Function.comp_apply]
              rw [graftFamilyIncl_zero]
              exact rootedQuotientMap_zero P.1
            exact hw_iso.1 this
          have hxr_mem : graftFamilyIncl α r u' ∈ fib w :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨fun h0 ↦ hu'0 ((graftFamilyIncl α r).injective
                (h0.trans (graftFamilyIncl_zero α r).symm)),
               Finset.mem_univ _⟩, hu'_eq⟩
          have hxr_ne : graftFamilyIncl α r u' ≠ x := by
            intro hEq
            rw [← hinc] at hEq
            have hu'_s : u' = (u'.pred hu'0).succ := (Fin.succ_pred u' hu'0).symm
            rw [hu'_s] at hEq
            have hsig : (⟨r, u'.pred hu'0⟩ : Σ j : Fin k, Fin (α j).numNonRoot) = p :=
              eVert.injective (Fin.succ_inj.mp hEq)
            exact hr_ne (congrArg Sigma.fst hsig)
          have h2le : 2 ≤ (fib w).card :=
            Finset.one_lt_card.mpr ⟨graftFamilyIncl α r u', hxr_mem, x, hx_mem, hxr_ne⟩
          omega
        rw [hother0, add_zero,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective hq_inj_r)] at hcnt
        exact hcnt
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  change (γ.numNonRoot : ℤ) - (γ.edgeWeight : ℤ) + (γ.isolatedSet.card : ℤ) ≤ _
  dsimp only [VectorDiagram.combExponent_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hE]
  have hG_num : G.numNonRoot = ∑ r : Fin k, (α r).numNonRoot := rfl
  have hcast1 : ((∑ r : Fin k, (α r).numNonRoot : ℕ) : ℤ) = ∑ r : Fin k, ((α r).numNonRoot : ℤ) :=
    Nat.cast_sum _ _
  have hcast2 : ((∑ r : Fin k, (α r).edgeWeight : ℕ) : ℤ) = ∑ r : Fin k, ((α r).edgeWeight : ℤ) :=
    Nat.cast_sum _ _
  have hcast3 : ((∑ r : Fin k, (α r).isolatedSet.card : ℕ) : ℤ) =
      ∑ r : Fin k, ((α r).isolatedSet.card : ℤ) := Nat.cast_sum _ _
  omega

/-- Combinatorial exponent subadditivity for any intersection pattern of $m$ scalar diagrams
(`app-scalars.tex`, Lemma `lem:comb-neg-scalar`). -/
theorem ScalarDiagram.quotientBy_disjointUnion_combExponent_le {m : ℕ}
    (β : Fin m → ScalarDiagram) (P : ScalarIntersectionPattern β) :
    ((ScalarDiagram.disjointUnion β).quotientBy P.1).combExponent ≤
      ∑ s : Fin m, (β s).combExponent := by
  classical
  let G := ScalarDiagram.disjointUnion β
  let γ := G.quotientBy P.1
  let q := unrootedQuotientMap P.1
  have hE : γ.edgeWeight = ∑ s : Fin m, (β s).edgeWeight := by
    dsimp only [γ, G, ScalarDiagram.edgeWeight_eq, ScalarDiagram.quotientBy_edges1,
      ScalarDiagram.quotientBy_edges2, ScalarDiagram.disjointUnion_edges1,
      ScalarDiagram.disjointUnion_edges2]
    simp only [Multiset.card_map]
    have hcard_sum : ∀ (f : Fin m → Multiset (Sym2 (Fin G.numVerts))),
        (∑ s : Fin m, f s).card = ∑ s : Fin m, (f s).card := fun f ↦ by
      have h : ∀ t : Finset (Fin m), (∑ s ∈ t, f s).card = ∑ s ∈ t, (f s).card := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]
      exact h Finset.univ
    rw [hcard_sum, hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by simp
  let fib (w : Fin γ.numVerts) := (Finset.univ : Finset (Fin G.numVerts)).filter (fun x ↦ q x = w)
  have hfib_pos : ∀ w : Fin γ.numVerts, 0 < (fib w).card := fun w ↦ by
    obtain ⟨x, hx⟩ := unrootedQuotientMap_surjective P.1 w
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let W1 := γ.isolatedSet.filter (fun w ↦ (fib w).card = 1)
  let W2 := γ.isolatedSet.filter (fun w ↦ 2 ≤ (fib w).card)
  have hsum_fib : ∑ w : Fin γ.numVerts, (fib w).card ≤
      (Finset.univ : Finset (Fin G.numVerts)).card := by
    dsimp only [fib]
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := q)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have ⟨hI_split, hW2_raw⟩ := isolated_fiber_split_le (Finset.univ : Finset (Fin γ.numVerts))
    γ.isolatedSet (fun w ↦ (fib w).card) (Finset.univ : Finset (Fin G.numVerts)).card
    (Finset.subset_univ _) (fun w _ ↦ hfib_pos w) hsum_fib (W1 := W1) (W2 := W2) rfl rfl
  have hW2_le : W2.card + γ.numVerts ≤ G.numVerts := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hW2_raw
  have hW1_le : W1.card ≤ ∑ s : Fin m, (β s).isolatedSet.card := by
    let eVert : (Σ j : Fin m, Fin (β j).numVerts) ≃ Fin (∑ j : Fin m, (β j).numVerts) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let IsoSum := (Finset.univ : Finset (Fin m)).sigma (fun s ↦ (β s).isolatedSet)
    rw [← Finset.card_sigma (s := Finset.univ) (t := fun s ↦ (β s).isolatedSet)]
    have hsub_img : W1 ⊆ IsoSum.image (fun p ↦ q (scalarDisjointUnionIncl β p.1 p.2)) := by
      intro w hw
      obtain ⟨hw_iso, hfib1⟩ := Finset.mem_filter.mp hw
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw_iso
      obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by omega : 0 < (fib w).card)
      have hqx : q x = w := (Finset.mem_filter.mp hx_mem).2
      let p := eVert.symm x
      have hinc : scalarDisjointUnionIncl β p.1 p.2 = x := eVert.apply_symm_apply x
      refine Finset.mem_image.mpr ⟨p, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩,
        by rw [hinc, hqx]⟩
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he hmem
      have hq_inj_s : Function.Injective (q ∘ scalarDisjointUnionIncl β p.1) := fun a b hab ↦
        P.2 p.1 a b ((unrootedQuotientMap_eq_iff P.1 _ _).mp hab)
      have hall_γ : γ.allEdges =
          ∑ s : Fin m, (β s).allEdges.map (Sym2.map (q ∘ scalarDisjointUnionIncl β s)) := by
        dsimp only [γ, G, ScalarDiagram.allEdges_eq, ScalarDiagram.quotientBy_edges1,
          ScalarDiagram.quotientBy_edges2, ScalarDiagram.disjointUnion_edges1,
          ScalarDiagram.disjointUnion_edges2]
        rw [← Multiset.map_add, ← Finset.sum_add_distrib]
        have hms : ∀ t : Finset (Fin m),
            (∑ s ∈ t, ((β s).edges1.map (Sym2.map (scalarDisjointUnionIncl β s)) +
              (β s).edges2.map (Sym2.map (scalarDisjointUnionIncl β s)))).map (Sym2.map q) =
            ∑ s ∈ t, ((β s).edges1 + (β s).edges2).map
              (Sym2.map (q ∘ scalarDisjointUnionIncl β s)) := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            simp only [Finset.sum_insert ha, Multiset.map_add, ih]
            congr 1; rw [Multiset.map_map, Multiset.map_map]; congr 1
            · refine Multiset.map_congr rfl fun e' _ ↦ ?_
              induction e' using Sym2.ind with | _ u v => rfl
            · refine Multiset.map_congr rfl fun e' _ ↦ ?_
              induction e' using Sym2.ind with | _ u v => rfl
        exact hms Finset.univ
      have he_img : e.map (q ∘ scalarDisjointUnionIncl β p.1) ∈ γ.allEdges := by
        rw [hall_γ]
        have hle := Finset.single_le_sum
          (f := fun s ↦ (β s).allEdges.map (Sym2.map (q ∘ scalarDisjointUnionIncl β s)))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p.1)
        exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ he)
      have hw_in_e : w ∈ e.map (q ∘ scalarDisjointUnionIncl β p.1) :=
        Sym2.mem_map.mpr ⟨p.2, hmem, by dsimp only [Function.comp_apply]; rw [hinc, hqx]⟩
      rcases hw_iso _ he_img hw_in_e with hd | hcnt
      · left; rwa [sym2_isDiag_map_iff hq_inj_s] at hd
      · right
        rw [hall_γ] at hcnt
        have hcnt_sum := multiset_count_finset_sum (Finset.univ : Finset (Fin m))
          (fun s ↦ (β s).allEdges.map (Sym2.map (q ∘ scalarDisjointUnionIncl β s)))
          (e.map (q ∘ scalarDisjointUnionIncl β p.1))
        rw [hcnt_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)] at hcnt
        have hother0 : ∑ s ∈ Finset.univ.erase p.1,
            ((β s).allEdges.map (Sym2.map (q ∘ scalarDisjointUnionIncl β s))).count
              (e.map (q ∘ scalarDisjointUnionIncl β p.1)) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs_ne : s ≠ p.1 := (Finset.mem_erase.mp hs).1
          rw [Multiset.count_eq_zero]
          intro hmem_s
          obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp hmem_s
          have hw_in_s : w ∈ e'.map (q ∘ scalarDisjointUnionIncl β s) := he'_eq ▸ hw_in_e
          obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp hw_in_s
          have hxs_mem : scalarDisjointUnionIncl β s u' ∈ fib w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_eq⟩
          have hxs_ne : scalarDisjointUnionIncl β s u' ≠ x := by
            intro hEq
            rw [← hinc] at hEq
            have hsig : (⟨s, u'⟩ : Σ j : Fin m, Fin (β j).numVerts) = p := eVert.injective hEq
            exact hs_ne (congrArg Sigma.fst hsig)
          have h2le : 2 ≤ (fib w).card :=
            Finset.one_lt_card.mpr ⟨scalarDisjointUnionIncl β s u', hxs_mem, x, hx_mem, hxs_ne⟩
          omega
        rw [hother0, add_zero,
          Multiset.count_map_eq_count' _ _ (Sym2.map.injective hq_inj_s)] at hcnt
        exact hcnt
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  change (γ.numVerts : ℤ) - (γ.edgeWeight : ℤ) + (γ.isolatedSet.card : ℤ) ≤ _
  dsimp only [ScalarDiagram.combExponent_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hE]
  have hG_num : G.numVerts = ∑ s : Fin m, (β s).numVerts := rfl
  have hcast1 : ((∑ s : Fin m, (β s).numVerts : ℕ) : ℤ) = ∑ s : Fin m, ((β s).numVerts : ℤ) :=
    Nat.cast_sum _ _
  have hcast2 : ((∑ s : Fin m, (β s).edgeWeight : ℕ) : ℤ) = ∑ s : Fin m, ((β s).edgeWeight : ℤ) :=
    Nat.cast_sum _ _
  have hcast3 : ((∑ s : Fin m, (β s).isolatedSet.card : ℕ) : ℤ) =
      ∑ s : Fin m, ((β s).isolatedSet.card : ℤ) := Nat.cast_sum _ _
  omega

/-- Combinatorial exponent subadditivity for any mixed intersection pattern of vector and scalar
diagrams (`app-scalars.tex`, Lemma `lem:comb-neg-scalar`). -/
theorem graftMixed_quotientBy_combExponent_le {k m : ℕ}
    (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram)
    (P : MixedIntersectionPattern α β) :
    ((graftMixed α β).quotientBy P.1).combExponent ≤
      (∑ r : Fin k, (α r).combExponent) + ∑ s : Fin m, (β s).combExponent := by
  classical
  let G := graftMixed α β
  let γ := G.quotientBy P.1
  let q := rootedQuotientMap P.1
  have hE : γ.edgeWeight = (∑ r : Fin k, (α r).edgeWeight) + ∑ s : Fin m, (β s).edgeWeight := by
    dsimp only [γ, G, VectorDiagram.edgeWeight_eq, ScalarDiagram.edgeWeight_eq,
      VectorDiagram.quotientBy_edges1, VectorDiagram.quotientBy_edges2,
      graftMixed_edges1, graftMixed_edges2]
    simp only [Multiset.card_map, Multiset.card_add]
    have hcs1 : ∀ (f : Fin k → Multiset (Sym2 (Fin (G.numNonRoot + 1)))),
        (∑ r : Fin k, f r).card = ∑ r : Fin k, (f r).card := fun f ↦ by
      have h : ∀ t : Finset (Fin k), (∑ r ∈ t, f r).card = ∑ r ∈ t, (f r).card := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]
      exact h Finset.univ
    have hcs2 : ∀ (f : Fin m → Multiset (Sym2 (Fin (G.numNonRoot + 1)))),
        (∑ s : Fin m, f s).card = ∑ s : Fin m, (f s).card := fun f ↦ by
      have h : ∀ t : Finset (Fin m), (∑ s ∈ t, f s).card = ∑ s ∈ t, (f s).card := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]
      exact h Finset.univ
    rw [hcs1, hcs2, hcs1, hcs2]
    simp only [Multiset.card_map, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  let nonRootsG : Finset (Fin (G.numNonRoot + 1)) := Finset.univ.erase 0
  let nonRootsγ : Finset (Fin (γ.numNonRoot + 1)) := Finset.univ.erase 0
  let fib (w : Fin (γ.numNonRoot + 1)) := nonRootsG.filter (fun x ↦ q x = w)
  have hfib_pos : ∀ w ∈ nonRootsγ, 0 < (fib w).card := by
    intro w hw
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    obtain ⟨x, hx⟩ := rootedQuotientMap_surjective P.1 w
    have hx0 : x ≠ 0 := fun h0 ↦ hw0 (hx ▸ h0 ▸ rootedQuotientMap_zero P.1)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hx⟩⟩
  let W1 := γ.isolatedSet.filter (fun w ↦ (fib w).card = 1)
  let W2 := γ.isolatedSet.filter (fun w ↦ 2 ≤ (fib w).card)
  have hI_sub : γ.isolatedSet ⊆ nonRootsγ := fun w hw ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩
  have hsum_fib : ∑ w ∈ nonRootsγ, (fib w).card ≤ nonRootsG.card := by
    dsimp only [fib]
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := nonRootsG) (t := nonRootsγ) (g := q)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have ⟨hI_split, hW2_raw⟩ := isolated_fiber_split_le nonRootsγ γ.isolatedSet (fun w ↦ (fib w).card)
    nonRootsG.card hI_sub hfib_pos hsum_fib (W1 := W1) (W2 := W2) rfl rfl
  have hW2_le : W2.card + γ.numNonRoot ≤ G.numNonRoot := by
    have hcardG : nonRootsG.card = G.numNonRoot := by simp [nonRootsG]
    have hcardγ : nonRootsγ.card = γ.numNonRoot := by simp [nonRootsγ]
    omega
  have hW1_le : W1.card ≤ (∑ r : Fin k, (α r).isolatedSet.card) +
      ∑ s : Fin m, (β s).isolatedSet.card := by
    let N := (∑ j : Fin k, (α j).numNonRoot) + ∑ j : Fin m, (β j).numVerts
    let eVert : ((Σ j : Fin k, Fin (α j).numNonRoot) ⊕ (Σ j : Fin m, Fin (β j).numVerts)) ≃
        Fin N := Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
    let IsoV := (Finset.univ : Finset (Fin k)).sigma (fun r ↦ (α r).isolatedSet)
    let IsoS := (Finset.univ : Finset (Fin m)).sigma (fun s ↦ (β s).isolatedSet)
    have hcard_disj : (IsoV.disjSum IsoS).card =
        (∑ r : Fin k, (α r).isolatedSet.card) + ∑ s : Fin m, (β s).isolatedSet.card := by
      rw [Finset.card_disjSum, Finset.card_sigma, Finset.card_sigma]
    rw [← hcard_disj]
    let toVert : ((Σ r : Fin k, Fin ((α r).numNonRoot + 1)) ⊕ (Σ s : Fin m, Fin (β s).numVerts)) →
        Fin (γ.numNonRoot + 1) :=
      Sum.elim (fun p ↦ q (graftMixedInclV α β p.1 p.2))
        (fun p ↦ q (graftMixedInclS α β p.1 p.2))
    have hall_γ : γ.allEdges =
        (∑ r : Fin k, (α r).allEdges.map (Sym2.map (q ∘ graftMixedInclV α β r))) +
        (∑ s : Fin m, (β s).allEdges.map (Sym2.map (q ∘ graftMixedInclS α β s))) := by
      dsimp only [γ, G, VectorDiagram.allEdges_eq, ScalarDiagram.allEdges_eq,
        VectorDiagram.quotientBy_edges1, VectorDiagram.quotientBy_edges2,
        graftMixed_edges1, graftMixed_edges2]
      rw [← Multiset.map_add]
      have hrearr : ((∑ r : Fin k, (α r).edges1.map (Sym2.map (graftMixedInclV α β r))) +
          ∑ s : Fin m, (β s).edges1.map (Sym2.map (graftMixedInclS α β s))) +
          ((∑ r : Fin k, (α r).edges2.map (Sym2.map (graftMixedInclV α β r))) +
          ∑ s : Fin m, (β s).edges2.map (Sym2.map (graftMixedInclS α β s))) =
          (∑ r : Fin k, ((α r).edges1 + (α r).edges2).map (Sym2.map (graftMixedInclV α β r))) +
          (∑ s : Fin m, ((β s).edges1 + (β s).edges2).map (Sym2.map (graftMixedInclS α β s))) := by
        simp_rw [Multiset.map_add, Finset.sum_add_distrib]; abel
      rw [hrearr, Multiset.map_add]
      congr 1
      · have hms : ∀ t : Finset (Fin k),
            (∑ r ∈ t, ((α r).edges1 + (α r).edges2).map
              (Sym2.map (graftMixedInclV α β r))).map (Sym2.map q) =
            ∑ r ∈ t, ((α r).edges1 + (α r).edges2).map
              (Sym2.map (q ∘ graftMixedInclV α β r)) := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
            congr 1; rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun e' _ ↦ ?_
            induction e' using Sym2.ind with | _ u v => rfl
        exact hms Finset.univ
      · have hms : ∀ t : Finset (Fin m),
            (∑ s ∈ t, ((β s).edges1 + (β s).edges2).map
              (Sym2.map (graftMixedInclS α β s))).map (Sym2.map q) =
            ∑ s ∈ t, ((β s).edges1 + (β s).edges2).map
              (Sym2.map (q ∘ graftMixedInclS α β s)) := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
            congr 1; rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun e' _ ↦ ?_
            induction e' using Sym2.ind with | _ u v => rfl
        exact hms Finset.univ
    have hsub_img : W1 ⊆ (IsoV.disjSum IsoS).image toVert := by
      intro w hw
      obtain ⟨hw_iso, hfib1⟩ := Finset.mem_filter.mp hw
      simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw_iso
      obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by omega : 0 < (fib w).card)
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx_mem).1).1
      have hqx : q x = w := (Finset.mem_filter.mp hx_mem).2
      have hcnt_sumV : ∀ (e0 : Sym2 (Fin (γ.numNonRoot + 1))),
          (∑ r : Fin k, (α r).allEdges.map (Sym2.map (q ∘ graftMixedInclV α β r))).count e0 =
          ∑ r : Fin k, ((α r).allEdges.map (Sym2.map (q ∘ graftMixedInclV α β r))).count e0 :=
        fun e0 ↦ multiset_count_finset_sum Finset.univ _ e0
      have hcnt_sumS : ∀ (e0 : Sym2 (Fin (γ.numNonRoot + 1))),
          (∑ s : Fin m, (β s).allEdges.map (Sym2.map (q ∘ graftMixedInclS α β s))).count e0 =
          ∑ s : Fin m, ((β s).allEdges.map (Sym2.map (q ∘ graftMixedInclS α β s))).count e0 :=
        fun e0 ↦ multiset_count_finset_sum Finset.univ _ e0
      rcases hpre : eVert.symm (x.pred hx0) with ⟨r, u⟩ | ⟨s, u⟩
      · have hinc : graftMixedInclV α β r u.succ = x := by
          change (eVert (Sum.inl ⟨r, u⟩)).succ = x
          rw [← hpre, eVert.apply_symm_apply, Fin.succ_pred]
        refine Finset.mem_image.mpr ⟨Sum.inl ⟨r, u.succ⟩,
          Finset.mem_disjSum.mpr (Or.inl ⟨⟨r, u.succ⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩),
          by dsimp only [toVert, Sum.elim_inl]; rw [hinc, hqx]⟩
        simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.succ_ne_zero u, fun e he hmem ↦ ?_⟩
        have hq_inj : Function.Injective (q ∘ graftMixedInclV α β r) := fun a b hab ↦
          P.2.1 r a b ((rootedQuotientMap_eq_iff P.1 _ _).mp hab)
        have he_img : e.map (q ∘ graftMixedInclV α β r) ∈ γ.allEdges := by
          rw [hall_γ]
          have hle := Finset.single_le_sum
            (f := fun j ↦ (α j).allEdges.map (Sym2.map (q ∘ graftMixedInclV α β j)))
            (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ r)
          exact Multiset.mem_add.mpr
            (Or.inl (Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ he)))
        have hw_in_e : w ∈ e.map (q ∘ graftMixedInclV α β r) :=
          Sym2.mem_map.mpr ⟨u.succ, hmem, by dsimp only [Function.comp_apply]; rw [hinc, hqx]⟩
        rcases hw_iso.2 _ he_img hw_in_e with hd | hcnt
        · left; rwa [sym2_isDiag_map_iff hq_inj] at hd
        · right
          rw [hall_γ, Multiset.count_add, hcnt_sumV, hcnt_sumS,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hcnt
          have hotherV : ∑ j ∈ Finset.univ.erase r,
              ((α j).allEdges.map (Sym2.map (q ∘ graftMixedInclV α β j))).count
                (e.map (q ∘ graftMixedInclV α β r)) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_ne : j ≠ r := (Finset.mem_erase.mp hj).1
            rw [Multiset.count_eq_zero]; intro hmem_j
            obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp hmem_j
            obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp (he'_eq ▸ hw_in_e)
            have hu'0 : u' ≠ 0 := fun h0 ↦ hw_iso.1 (by
              rw [← hu'_eq, h0]; dsimp only [Function.comp_apply]; rw [graftMixedInclV_zero]
              exact rootedQuotientMap_zero P.1)
            have hxj_mem : graftMixedInclV α β j u' ∈ fib w :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                ⟨by rw [← Fin.succ_pred u' hu'0]; exact Fin.succ_ne_zero _, Finset.mem_univ _⟩,
                hu'_eq⟩
            have hxj_ne : graftMixedInclV α β j u' ≠ x := by
              intro hEq; rw [← hinc, ← Fin.succ_pred u' hu'0] at hEq
              have hsig := eVert.injective (Fin.succ_inj.mp hEq)
              exact hj_ne (congrArg Sigma.fst (Sum.inl.inj hsig))
            have h2le := Finset.one_lt_card.mpr ⟨_, hxj_mem, x, hx_mem, hxj_ne⟩
            omega
          have hotherS : ∑ s : Fin m,
              ((β s).allEdges.map (Sym2.map (q ∘ graftMixedInclS α β s))).count
                (e.map (q ∘ graftMixedInclV α β r)) = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            rw [Multiset.count_eq_zero]; intro hmem_s
            obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp hmem_s
            obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp (he'_eq ▸ hw_in_e)
            have hxs_mem : graftMixedInclS α β s u' ∈ fib w :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩, hu'_eq⟩
            have hxs_ne : graftMixedInclS α β s u' ≠ x := by
              intro hEq; rw [← hinc] at hEq
              have hsig := eVert.injective (Fin.succ_inj.mp hEq)
              exact Sum.inr_ne_inl hsig
            have h2le := Finset.one_lt_card.mpr ⟨_, hxs_mem, x, hx_mem, hxs_ne⟩
            omega
          rw [hotherV, hotherS, add_zero, add_zero,
            Multiset.count_map_eq_count' _ _ (Sym2.map.injective hq_inj)] at hcnt
          exact hcnt
      · have hinc : graftMixedInclS α β s u = x := by
          change (eVert (Sum.inr ⟨s, u⟩)).succ = x
          rw [← hpre, eVert.apply_symm_apply, Fin.succ_pred]
        refine Finset.mem_image.mpr ⟨Sum.inr ⟨s, u⟩,
          Finset.mem_disjSum.mpr (Or.inr ⟨⟨s, u⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩),
          by dsimp only [toVert, Sum.elim_inr]; rw [hinc, hqx]⟩
        simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he hmem
        have hq_inj : Function.Injective (q ∘ graftMixedInclS α β s) := fun a b hab ↦
          P.2.2 s a b ((rootedQuotientMap_eq_iff P.1 _ _).mp hab)
        have he_img : e.map (q ∘ graftMixedInclS α β s) ∈ γ.allEdges := by
          rw [hall_γ]
          have hle := Finset.single_le_sum
            (f := fun j ↦ (β j).allEdges.map (Sym2.map (q ∘ graftMixedInclS α β j)))
            (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ s)
          exact Multiset.mem_add.mpr
            (Or.inr (Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ he)))
        have hw_in_e : w ∈ e.map (q ∘ graftMixedInclS α β s) :=
          Sym2.mem_map.mpr ⟨u, hmem, by dsimp only [Function.comp_apply]; rw [hinc, hqx]⟩
        rcases hw_iso.2 _ he_img hw_in_e with hd | hcnt
        · left; rwa [sym2_isDiag_map_iff hq_inj] at hd
        · right
          rw [hall_γ, Multiset.count_add, hcnt_sumV, hcnt_sumS,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hcnt
          have hotherV : ∑ r : Fin k,
              ((α r).allEdges.map (Sym2.map (q ∘ graftMixedInclV α β r))).count
                (e.map (q ∘ graftMixedInclS α β s)) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [Multiset.count_eq_zero]; intro hmem_r
            obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp hmem_r
            obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp (he'_eq ▸ hw_in_e)
            have hu'0 : u' ≠ 0 := fun h0 ↦ hw_iso.1 (by
              rw [← hu'_eq, h0]; dsimp only [Function.comp_apply]; rw [graftMixedInclV_zero]
              exact rootedQuotientMap_zero P.1)
            have hxr_mem : graftMixedInclV α β r u' ∈ fib w :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                ⟨by rw [← Fin.succ_pred u' hu'0]; exact Fin.succ_ne_zero _, Finset.mem_univ _⟩,
                hu'_eq⟩
            have hxr_ne : graftMixedInclV α β r u' ≠ x := by
              intro hEq; rw [← hinc, ← Fin.succ_pred u' hu'0] at hEq
              exact Sum.inl_ne_inr (eVert.injective (Fin.succ_inj.mp hEq))
            have h2le := Finset.one_lt_card.mpr ⟨_, hxr_mem, x, hx_mem, hxr_ne⟩
            omega
          have hotherS : ∑ j ∈ Finset.univ.erase s,
              ((β j).allEdges.map (Sym2.map (q ∘ graftMixedInclS α β j))).count
                (e.map (q ∘ graftMixedInclS α β s)) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_ne : j ≠ s := (Finset.mem_erase.mp hj).1
            rw [Multiset.count_eq_zero]; intro hmem_j
            obtain ⟨e', _, he'_eq⟩ := Multiset.mem_map.mp hmem_j
            obtain ⟨u', _, hu'_eq⟩ := Sym2.mem_map.mp (he'_eq ▸ hw_in_e)
            have hxj_mem : graftMixedInclS α β j u' ∈ fib w :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩, hu'_eq⟩
            have hxj_ne : graftMixedInclS α β j u' ≠ x := by
              intro hEq; rw [← hinc] at hEq
              have hsig := eVert.injective (Fin.succ_inj.mp hEq)
              exact hj_ne (congrArg Sigma.fst (Sum.inr.inj hsig))
            have h2le := Finset.one_lt_card.mpr ⟨_, hxj_mem, x, hx_mem, hxj_ne⟩
            omega
          rw [hotherV, hotherS, zero_add, add_zero,
            Multiset.count_map_eq_count' _ _ (Sym2.map.injective hq_inj)] at hcnt
          exact hcnt
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  change (γ.numNonRoot : ℤ) - (γ.edgeWeight : ℤ) + (γ.isolatedSet.card : ℤ) ≤ _
  dsimp only [VectorDiagram.combExponent_eq, ScalarDiagram.combExponent_eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hE]
  have hG_num : G.numNonRoot = (∑ r : Fin k, (α r).numNonRoot) + ∑ s : Fin m, (β s).numVerts := rfl
  have hcast1 : ((∑ r : Fin k, (α r).numNonRoot : ℕ) : ℤ) = ∑ r : Fin k, ((α r).numNonRoot : ℤ) :=
    Nat.cast_sum _ _
  have hcast2 : ((∑ r : Fin k, (α r).edgeWeight : ℕ) : ℤ) = ∑ r : Fin k, ((α r).edgeWeight : ℤ) :=
    Nat.cast_sum _ _
  have hcast3 : ((∑ r : Fin k, (α r).isolatedSet.card : ℕ) : ℤ) =
      ∑ r : Fin k, ((α r).isolatedSet.card : ℤ) := Nat.cast_sum _ _
  have hcast4 : ((∑ s : Fin m, (β s).numVerts : ℕ) : ℤ) = ∑ s : Fin m, ((β s).numVerts : ℤ) :=
    Nat.cast_sum _ _
  have hcast5 : ((∑ s : Fin m, (β s).edgeWeight : ℕ) : ℤ) = ∑ s : Fin m, ((β s).edgeWeight : ℤ) :=
    Nat.cast_sum _ _
  have hcast6 : ((∑ s : Fin m, (β s).isolatedSet.card : ℕ) : ℤ) =
      ∑ s : Fin m, ((β s).isolatedSet.card : ℤ) := Nat.cast_sum _ _
  omega

/-! ### Section 4: Products and Polynomials Preserve $\eqinf$ (`lem:eqinf-properties`) -/

private theorem vectorDiagram_mul_neg_orderOne {a b : ℕ → ℝ} {α β : VectorDiagram}
    (ha : IsCombNegTerm a α) (hb : IsCombOrderAtMostOneTerm b β) :
    VectorDiagramEqInf (fun n A i ↦ (a n * α.evalVector A i) * (b n * β.evalVector A i))
      (fun _ _ _ ↦ 0) := by
  classical
  obtain ⟨m₁, hd₁, he₁⟩ := ha
  obtain ⟨m₂, hd₂, he₂⟩ := hb
  let f : Fin 2 → VectorDiagram := ![α, β]
  let pats := (Finset.univ : Finset (IntersectionPattern f)).toList
  refine ⟨pats.map (fun P ↦ (fun n ↦ a n * b n, (VectorDiagram.graftFamily f).quotientBy P.1)),
    ?_, ?_⟩
  · intro t ht
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp ht
    refine ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, ?_⟩
    have hle := VectorDiagram.quotientBy_graftFamily_combExponent_le f P
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    dsimp only [f]
    omega
  · intro n _ A _ i
    dsimp only
    rw [sub_zero, show (a n * α.evalVector A i) * (b n * β.evalVector A i) =
      (a n * b n) * (∏ r : Fin 2, (f r).evalVector A i) by
      simp only [Fin.prod_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring]
    rw [prod_evalVector_eq_sum_intersectionPattern f A i, Finset.mul_sum, List.map_map]
    symm
    exact finset_toList_map_sum (Finset.univ : Finset (IntersectionPattern f))
      (fun P ↦ a n * b n * ((VectorDiagram.graftFamily f).quotientBy P.1).evalVector A i)

theorem IsOrderAtMostOneVectorExpr.const (c : ℝ) :
    IsOrderAtMostOneVectorExpr (fun _ _ _ ↦ c) := by
  refine ⟨[(fun _ ↦ c, VectorDiagram.singleton)], ?_, fun n _ A _ i ↦ ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    refine ⟨0, coeffDecayHalf_const c, ?_⟩
    have hiso0 : VectorDiagram.singleton.isolatedSet = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact (Finset.mem_filter.mp hv).2.1 (Fin.eq_zero v)
    change (VectorDiagram.singleton.numNonRoot : ℤ) - (VectorDiagram.singleton.edgeWeight : ℤ) +
        (VectorDiagram.singleton.isolatedSet.card : ℤ) ≤ 0
    rw [hiso0, Finset.card_empty]
    rw [VectorDiagram.edgeWeight_eq, VectorDiagram.singleton_edges1, VectorDiagram.singleton_edges2,
      Multiset.card_zero, VectorDiagram.singleton_numNonRoot]
    norm_num
  · simp [VectorDiagram.evalVector_singleton]

theorem IsOrderAtMostOneVectorExpr.add {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : IsOrderAtMostOneVectorExpr x) (hy : IsOrderAtMostOneVectorExpr y) :
    IsOrderAtMostOneVectorExpr (fun n A i ↦ x n A i + y n A i) := by
  obtain ⟨L₁, h1, heq1⟩ := hx
  obtain ⟨L₂, h2, heq2⟩ := hy
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (h1 t) (h2 t), fun n hn A hA i ↦ ?_⟩
  dsimp only
  rw [List.map_append, List.sum_append, heq1 n hn A hA i, heq2 n hn A hA i]

private lemma list_sum_mul_eq_flatMap {α β γ : Type*}
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) (mulPair : α → β → List γ)
    (hpair : ∀ a b, f a * g b = ((mulPair a b).map h).sum) (L₁ : List α) (L₂ : List β) :
    (L₁.map f).sum * (L₂.map g).sum =
      ((L₁.flatMap fun a ↦ L₂.flatMap fun b ↦ mulPair a b).map h).sum := by
  induction L₁ with
  | nil => simp
  | cons a l₁ ih₁ =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      add_mul, ih₁]
    congr 1
    clear ih₁ l₁
    induction L₂ with
    | nil => simp
    | cons b l₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, mul_add, ih₂]
      congr 1
      exact hpair a b

private lemma forall_mem_flatMap_finset {α β γ : Type*} {ι : α → β → Type*}
    [∀ a b, Fintype (ι a b)] {L₁ : List α} {L₂ : List β}
    {f : ∀ a b, ι a b → γ} {P : γ → Prop}
    (h : ∀ a ∈ L₁, ∀ b ∈ L₂, ∀ i : ι a b, P (f a b i)) :
    ∀ s ∈ L₁.flatMap (fun a ↦ L₂.flatMap (fun b ↦
      (Finset.univ : Finset (ι a b)).toList.map (f a b))), P s := by
  intro s hs
  obtain ⟨a, ha, hs1⟩ := List.mem_flatMap.mp hs
  obtain ⟨b, hb, hs2⟩ := List.mem_flatMap.mp hs1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs2
  exact h a ha b hb i

theorem IsOrderAtMostOneVectorExpr.mul {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : IsOrderAtMostOneVectorExpr x) (hy : IsOrderAtMostOneVectorExpr y) :
    IsOrderAtMostOneVectorExpr (fun n A i ↦ x n A i * y n A i) := by
  classical
  obtain ⟨L₁, h1, heq1⟩ := hx
  obtain ⟨L₂, h2, heq2⟩ := hy
  let mulPair (t₁ t₂ : (ℕ → ℝ) × VectorDiagram) : List ((ℕ → ℝ) × VectorDiagram) :=
    let f : Fin 2 → VectorDiagram := ![t₁.2, t₂.2]
    (Finset.univ : Finset (IntersectionPattern f)).toList.map
      (fun P ↦ (fun n ↦ t₁.1 n * t₂.1 n, (VectorDiagram.graftFamily f).quotientBy P.1))
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (fun t₂ ↦ mulPair t₁ t₂)), ?_, ?_⟩
  · refine forall_mem_flatMap_finset (fun t₁ ht₁ t₂ ht₂ P ↦ ?_)
    obtain ⟨m₁, hd₁, he₁⟩ := h1 t₁ ht₁
    obtain ⟨m₂, hd₂, he₂⟩ := h2 t₂ ht₂
    have hle := VectorDiagram.quotientBy_graftFamily_combExponent_le ![t₁.2, t₂.2] P
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    exact ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, by dsimp only; omega⟩
  · intro n hn A hA i
    dsimp only
    rw [heq1 n hn A hA i, heq2 n hn A hA i]
    refine list_sum_mul_eq_flatMap (fun t ↦ t.1 n * t.2.evalVector A i)
      (fun t ↦ t.1 n * t.2.evalVector A i) (fun t ↦ t.1 n * t.2.evalVector A i) mulPair
      (fun t₁ t₂ ↦ ?_) L₁ L₂
    dsimp only [mulPair]
    rw [List.map_map]
    have hsum := finset_toList_map_sum
      (Finset.univ : Finset (IntersectionPattern ![t₁.2, t₂.2]))
      (fun P ↦ t₁.1 n * t₂.1 n *
        ((VectorDiagram.graftFamily ![t₁.2, t₂.2]).quotientBy P.1).evalVector A i)
    change _ = (Finset.univ.toList.map fun P : IntersectionPattern ![t₁.2, t₂.2] ↦
        t₁.1 n * t₂.1 n *
          ((VectorDiagram.graftFamily ![t₁.2, t₂.2]).quotientBy P.1).evalVector A i).sum
    rw [hsum, ← Finset.mul_sum,
      ← prod_evalVector_eq_sum_intersectionPattern ![t₁.2, t₂.2] A i]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Componentwise product of a combinatorially negligible vector expression with an order-at-most-1
vector expression is combinatorially negligible. -/
theorem vectorDiagramEqInf_mul_zero_left
    {d y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hd : VectorDiagramEqInf d (fun _ _ _ ↦ 0)) (hy : IsOrderAtMostOneVectorExpr y) :
    VectorDiagramEqInf (fun n A i ↦ d n A i * y n A i) (fun _ _ _ ↦ 0) := by
  classical
  obtain ⟨L₁, h1, heq1⟩ := hd
  obtain ⟨L₂, h2, heq2⟩ := hy
  let mulPair (t₁ t₂ : (ℕ → ℝ) × VectorDiagram) : List ((ℕ → ℝ) × VectorDiagram) :=
    let f : Fin 2 → VectorDiagram := ![t₁.2, t₂.2]
    (Finset.univ : Finset (IntersectionPattern f)).toList.map
      (fun P ↦ (fun n ↦ t₁.1 n * t₂.1 n, (VectorDiagram.graftFamily f).quotientBy P.1))
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (fun t₂ ↦ mulPair t₁ t₂)), ?_, ?_⟩
  · refine forall_mem_flatMap_finset (fun t₁ ht₁ t₂ ht₂ P ↦ ?_)
    obtain ⟨m₁, hd₁, he₁⟩ := h1 t₁ ht₁
    obtain ⟨m₂, hd₂, he₂⟩ := h2 t₂ ht₂
    have hle := VectorDiagram.quotientBy_graftFamily_combExponent_le ![t₁.2, t₂.2] P
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    exact ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, by dsimp only; omega⟩
  · intro n hn A hA i
    dsimp only
    have hd_eq : d n A i = (L₁.map fun t ↦ t.1 n * t.2.evalVector A i).sum := by
      simpa using heq1 n hn A hA i
    rw [sub_zero, hd_eq, heq2 n hn A hA i]
    refine list_sum_mul_eq_flatMap (fun t ↦ t.1 n * t.2.evalVector A i)
      (fun t ↦ t.1 n * t.2.evalVector A i) (fun t ↦ t.1 n * t.2.evalVector A i) mulPair
      (fun t₁ t₂ ↦ ?_) L₁ L₂
    dsimp only [mulPair]
    rw [List.map_map]
    have hsum := finset_toList_map_sum
      (Finset.univ : Finset (IntersectionPattern ![t₁.2, t₂.2]))
      (fun P ↦ t₁.1 n * t₂.1 n *
        ((VectorDiagram.graftFamily ![t₁.2, t₂.2]).quotientBy P.1).evalVector A i)
    change _ = (Finset.univ.toList.map fun P : IntersectionPattern ![t₁.2, t₂.2] ↦
        t₁.1 n * t₂.1 n *
          ((VectorDiagram.graftFamily ![t₁.2, t₂.2]).quotientBy P.1).evalVector A i).sum
    rw [hsum, ← Finset.mul_sum,
      ← prod_evalVector_eq_sum_intersectionPattern ![t₁.2, t₂.2] A i]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem vectorDiagramEqInf_mul
    {x₁ y₁ x₂ y₂ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (h₁ : VectorDiagramEqInf x₁ y₁) (h₂ : VectorDiagramEqInf x₂ y₂)
    (hy₁ : IsOrderAtMostOneVectorExpr y₁) (hx₂ : IsOrderAtMostOneVectorExpr x₂) :
    VectorDiagramEqInf (fun n A i ↦ x₁ n A i * x₂ n A i) (fun n A i ↦ y₁ n A i * y₂ n A i) := by
  have hd₁ : VectorDiagramEqInf (fun n A i ↦ x₁ n A i - y₁ n A i) (fun _ _ _ ↦ 0) := by
    obtain ⟨L, hn, heq⟩ := h₁
    exact ⟨L, hn, fun n h A hA i ↦ by rw [sub_zero]; exact heq n h A hA i⟩
  have hd₂ : VectorDiagramEqInf (fun n A i ↦ x₂ n A i - y₂ n A i) (fun _ _ _ ↦ 0) := by
    obtain ⟨L, hn, heq⟩ := h₂
    exact ⟨L, hn, fun n h A hA i ↦ by rw [sub_zero]; exact heq n h A hA i⟩
  have hm₁ := vectorDiagramEqInf_mul_zero_left hd₁ hx₂
  have hm₂ := vectorDiagramEqInf_mul_zero_left hd₂ hy₁
  have hsum := hm₁.add hm₂
  obtain ⟨L, hneg, heq⟩ := hsum
  refine ⟨L, hneg, fun n hn A hA i ↦ ?_⟩
  have h := heq n hn A hA i
  simp only [add_zero, sub_zero] at h
  rw [← h]; ring

/-- **Componentwise polynomials preserve $\eqinf$** (`results-statement.tex`,
Lemma `lem:eqinf-properties`): for any multivariate polynomial $f \in \mathbb{R}[X_1, \dots, X_t]$
and order-at-most-1 diagram expressions $x_r \eqinf y_r$, we have
$f(x_1, \dots, x_t) \eqinf f(y_1, \dots, y_t)$. -/
theorem vectorDiagramEqInf_mvPolynomial {t : ℕ} (f : MvPolynomial (Fin t) ℝ)
    {x y : Fin t → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hx : ∀ r, IsOrderAtMostOneVectorExpr (x r))
    (hy : ∀ r, IsOrderAtMostOneVectorExpr (y r))
    (hxy : ∀ r, VectorDiagramEqInf (x r) (y r)) :
    IsOrderAtMostOneVectorExpr (fun n A i ↦ MvPolynomial.eval (fun r ↦ x r n A i) f) ∧
    IsOrderAtMostOneVectorExpr (fun n A i ↦ MvPolynomial.eval (fun r ↦ y r n A i) f) ∧
    VectorDiagramEqInf
      (fun n A i ↦ MvPolynomial.eval (fun r ↦ x r n A i) f)
      (fun n A i ↦ MvPolynomial.eval (fun r ↦ y r n A i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact ⟨IsOrderAtMostOneVectorExpr.const c, IsOrderAtMostOneVectorExpr.const c,
      VectorDiagramEqInf.refl _⟩
  | add p q ihp ihq =>
    simp only [map_add]
    exact ⟨ihp.1.add ihq.1, ihp.2.1.add ihq.2.1, ihp.2.2.add ihq.2.2⟩
  | mul_X p r ihp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ⟨ihp.1.mul (hx r), ihp.2.1.mul (hy r),
      vectorDiagramEqInf_mul ihp.2.2 (hxy r) ihp.2.1 (hx r)⟩

/-- **Product of a combinatorially negligible scalar term with an order-at-most-1 scalar term**
(`app-scalars.tex`, Lemma `lem:comb-neg-scalar`, scalar-scalar case). -/
theorem scalarDiagramEqInf_mul_scalar_zero_left
    {d y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hd : ScalarDiagramEqInf d (fun _ _ ↦ 0)) (hy : IsOrderAtMostOneScalarExpr y) :
    ScalarDiagramEqInf (fun n A ↦ d n A * y n A) (fun _ _ ↦ 0) := by
  classical
  obtain ⟨L₁, h1, heq1⟩ := hd
  obtain ⟨L₂, h2, heq2⟩ := hy
  let mulPair (t₁ t₂ : (ℕ → ℝ) × ScalarDiagram) : List ((ℕ → ℝ) × ScalarDiagram) :=
    let f : Fin 2 → ScalarDiagram := ![t₁.2, t₂.2]
    (Finset.univ : Finset (ScalarIntersectionPattern f)).toList.map
      (fun P ↦ (fun n ↦ t₁.1 n * t₂.1 n, (ScalarDiagram.disjointUnion f).quotientBy P.1))
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (fun t₂ ↦ mulPair t₁ t₂)), ?_, ?_⟩
  · refine forall_mem_flatMap_finset (fun t₁ ht₁ t₂ ht₂ P ↦ ?_)
    obtain ⟨m₁, hd₁, he₁⟩ := h1 t₁ ht₁
    obtain ⟨m₂, hd₂, he₂⟩ := h2 t₂ ht₂
    have hle := ScalarDiagram.quotientBy_disjointUnion_combExponent_le ![t₁.2, t₂.2] P
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    exact ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, by dsimp only; omega⟩
  · intro n hn A hA
    dsimp only
    have hd_eq : d n A = (L₁.map fun t ↦ t.1 n * t.2.evalScalar A).sum := by
      simpa using heq1 n hn A hA
    rw [sub_zero, hd_eq, heq2 n hn A hA]
    refine list_sum_mul_eq_flatMap (fun t ↦ t.1 n * t.2.evalScalar A)
      (fun t ↦ t.1 n * t.2.evalScalar A) (fun t ↦ t.1 n * t.2.evalScalar A) mulPair
      (fun t₁ t₂ ↦ ?_) L₁ L₂
    dsimp only [mulPair]; rw [List.map_map]
    have hsum := finset_toList_map_sum
      (Finset.univ : Finset (ScalarIntersectionPattern ![t₁.2, t₂.2]))
      (fun P ↦ t₁.1 n * t₂.1 n *
        ((ScalarDiagram.disjointUnion ![t₁.2, t₂.2]).quotientBy P.1).evalScalar A)
    change _ = (Finset.univ.toList.map fun P : ScalarIntersectionPattern ![t₁.2, t₂.2] ↦
        t₁.1 n * t₂.1 n *
          ((ScalarDiagram.disjointUnion ![t₁.2, t₂.2]).quotientBy P.1).evalScalar A).sum
    rw [hsum, ← Finset.mul_sum,
      ← prod_evalScalar_eq_sum_intersectionPattern ![t₁.2, t₂.2] A]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Product of a combinatorially negligible scalar term with an order-at-most-1 vector term**
(`app-scalars.tex`, Lemma `lem:comb-neg-scalar`, scalar-vector case). -/
theorem scalarDiagramEqInf_mul_vector_zero_left
    {d : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    {y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    (hd : ScalarDiagramEqInf d (fun _ _ ↦ 0)) (hy : IsOrderAtMostOneVectorExpr y) :
    VectorDiagramEqInf (fun n A i ↦ d n A * y n A i) (fun _ _ _ ↦ 0) := by
  classical
  obtain ⟨L₁, h1, heq1⟩ := hd
  obtain ⟨L₂, h2, heq2⟩ := hy
  let mulPair (t₁ : (ℕ → ℝ) × ScalarDiagram) (t₂ : (ℕ → ℝ) × VectorDiagram) :
      List ((ℕ → ℝ) × VectorDiagram) :=
    (Finset.univ : Finset (MixedIntersectionPattern ![t₂.2] ![t₁.2])).toList.map
      (fun P ↦ (fun n ↦ t₁.1 n * t₂.1 n, (graftMixed ![t₂.2] ![t₁.2]).quotientBy P.1))
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (fun t₂ ↦ mulPair t₁ t₂)), ?_, ?_⟩
  · refine forall_mem_flatMap_finset (fun t₁ ht₁ t₂ ht₂ P ↦ ?_)
    obtain ⟨m₁, hd₁, he₁⟩ := h1 t₁ ht₁
    obtain ⟨m₂, hd₂, he₂⟩ := h2 t₂ ht₂
    have hle := graftMixed_quotientBy_combExponent_le ![t₂.2] ![t₁.2] P
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hle
    exact ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, by dsimp only; omega⟩
  · intro n hn A hA i
    dsimp only
    have hd_eq : d n A = (L₁.map fun t ↦ t.1 n * t.2.evalScalar A).sum := by
      simpa using heq1 n hn A hA
    rw [sub_zero, hd_eq, heq2 n hn A hA i]
    refine list_sum_mul_eq_flatMap (fun t ↦ t.1 n * t.2.evalScalar A)
      (fun t ↦ t.1 n * t.2.evalVector A i) (fun t ↦ t.1 n * t.2.evalVector A i) mulPair
      (fun t₁ t₂ ↦ ?_) L₁ L₂
    dsimp only [mulPair]; rw [List.map_map]
    have hsum := finset_toList_map_sum
      (Finset.univ : Finset (MixedIntersectionPattern ![t₂.2] ![t₁.2]))
      (fun P ↦ t₁.1 n * t₂.1 n *
        ((graftMixed ![t₂.2] ![t₁.2]).quotientBy P.1).evalVector A i)
    change _ = (Finset.univ.toList.map fun P : MixedIntersectionPattern ![t₂.2] ![t₁.2] ↦
        t₁.1 n * t₂.1 n *
          ((graftMixed ![t₂.2] ![t₁.2]).quotientBy P.1).evalVector A i).sum
    rw [hsum, ← Finset.mul_sum,
      ← prod_mixed_eval_eq_sum_intersectionPattern ![t₂.2] ![t₁.2] A i]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    ring

end Papers.arxiv_2404_07881
