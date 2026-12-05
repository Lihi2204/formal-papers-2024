module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin Lee, Sofía González-García,
Zheng Zhang, Haewon Jeong, "Coded Computing Meets Quantum Circuit Simulation:
Coded Parallel Tensor Network Contraction Algorithm", arXiv:2405.13946 (v1),
https://arxiv.org/abs/2405.13946v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_13946/README.md.
-/

public import Papers.arxiv_2405_13946.TensorNetwork
import Mathlib.Tactic.Ring

/-!
# Non-Adjacent Topology Slicing, Worker Realization, and Master Node Complexity

This module proves the general non-adjacent topology slicing factorization theorem for
`TensorNetworkTopology`, realizes both uncoded slice partitions and linear-combination encoded
worker networks directly as `NodeTensors` on the sliced topology `G.sliceTopology`, proves weak
and strict contraction-cost reduction under slicing, and formalizes the master-node slice encoding
versus single-edge contraction complexity comparison from `arXiv:2405.13946v1`.

## Main declarations

* `Papers.arxiv_2405_13946.TensorNetworkTopology.toFactoredSlicedNetwork`: extracts a
  `FactoredSlicedNetwork` from any `TensorNetworkTopology` along $n$ injective pairwise
  non-adjacent closed edges `sliceEdge : Fin n → EClosed`.
* `Papers.arxiv_2405_13946.TensorNetworkTopology.contract_eq_toFactoredSlicedNetwork`:
  proves that full contraction `G.contract A ω` equals the aggregated `finalContraction` of
  the factored sliced network.
* `Papers.arxiv_2405_13946.TensorNetworkTopology.linearEncodedNodeTensors` and
  `Papers.arxiv_2405_13946.TensorNetworkTopology.uncodedSliceNodeTensors`: realize encoded
  worker linear combinations and uncoded sliced partitions directly as `NodeTensors` on the
  sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)`.
* `Papers.arxiv_2405_13946.TensorNetworkTopology.sliceTopology_contract_linearEncoded` and
  `Papers.arxiv_2405_13946.TensorNetworkTopology.sliceTopology_contract_uncodedSlice`: prove
  that contracting `G.sliceTopology (Finset.univ.image sliceEdge)` on those node tensors equals
  the corresponding `EncodedWorkerNetwork.workerContraction` and `sliceContraction`, sharing the
  exact same sliced topology and `contractionCost`.
* `Papers.arxiv_2405_13946.TensorNetworkTopology.sliceTopology_contractionCost_le` and
  `Papers.arxiv_2405_13946.TensorNetworkTopology.sliceTopology_contractionCost_lt`: prove weak
  and strict contraction-cost reduction under closed-edge slicing.
* `Papers.arxiv_2405_13946.regularEdgeContractionCost`,
  `Papers.arxiv_2405_13946.regularSliceEncodingCost`, and
  `Papers.arxiv_2405_13946.regularSliceEncodingCost_lt_regularEdgeContractionCost`: master-node
  slice encoding versus single-edge contraction cost comparison $L^k < L^{m(k-1)+1}$ and the
  Projected Entangled-Pair States ($k = 4, m = 2$) specialization.

## Source correspondence

* Section II-B (`new_background.tex` lines 41–63): `TensorNetworkTopology.uncodedSliceNodeTensors`,
  `TensorNetworkTopology.sliceTopology_contract_uncodedSlice`.
* Section III & Appendices A–B (`new_system_problem.tex` lines 14–29):
  `TensorNetworkTopology.toFactoredSlicedNetwork`,
  `TensorNetworkTopology.contract_eq_toFactoredSlicedNetwork`,
  `TensorNetworkTopology.linearEncodedNodeTensors`,
  `TensorNetworkTopology.sliceTopology_contract_linearEncoded`,
  `TensorNetworkTopology.sliceTopology_contractionCost_le`,
  `TensorNetworkTopology.sliceTopology_contractionCost_lt`.
* Section IV-C (`results.tex` lines 149–152): `regularIntermediateOpenEdges`,
  `regularEdgeContractionCost`, `regularSliceEncodingCost`,
  `regularSliceEncodingCost_lt_regularEdgeContractionCost`,
  `peps_regularEdgeContractionCost`, `peps_regularSliceEncodingCost`,
  `peps_encodingCost_lt_contractionCost`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_13946

public section

/-! ### 1. Non-adjacent topology slicing factorization -/

private noncomputable def slicedEdgeEquiv {EClosed : Type*} [DecidableEq EClosed]
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge) :
    Fin n ≃ Finset.univ.image sliceEdge where
  toFun i := ⟨sliceEdge i, Finset.mem_image_of_mem sliceEdge (Finset.mem_univ i)⟩
  invFun x := (Finset.mem_image.mp x.2).choose
  left_inv i :=
    hinj (Finset.mem_image.mp (Finset.mem_image_of_mem sliceEdge (Finset.mem_univ i))).choose_spec.2
  right_inv x := Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2

private theorem slicedEdgeEquiv_symm_apply {EClosed : Type*} [DecidableEq EClosed]
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (x : Finset.univ.image sliceEdge) :
    sliceEdge ((slicedEdgeEquiv sliceEdge hinj).symm x) = x.1 :=
  (Finset.mem_image.mp x.2).choose_spec.2

private noncomputable def glueClosed {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i)))
    (γRem : G.RemClosedAssignment sliceEdge) : G.ClosedAssignment :=
  fun e ↦
    if h : e ∈ Finset.univ.image sliceEdge then
      let j := (slicedEdgeEquiv sliceEdge hinj).symm ⟨e, h⟩
      Fin.cast (congrArg G.closedDim (slicedEdgeEquiv_symm_apply sliceEdge hinj ⟨e, h⟩)) (s j)
    else
      γRem ⟨e, h⟩

private theorem glueClosed_sliceEdge {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i)))
    (γRem : G.RemClosedAssignment sliceEdge) (i : Fin n) :
    glueClosed G sliceEdge hinj s γRem (sliceEdge i) = s i := by
  have h : sliceEdge i ∈ Finset.univ.image sliceEdge :=
    Finset.mem_image_of_mem sliceEdge (Finset.mem_univ i)
  rw [glueClosed]
  split_ifs
  have hj : (slicedEdgeEquiv sliceEdge hinj).symm ⟨sliceEdge i, h⟩ = i :=
    (slicedEdgeEquiv sliceEdge hinj).left_inv i
  exact Fin.ext (by rw [Fin.val_cast, hj])

private theorem glueClosed_rem {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i)))
    (γRem : G.RemClosedAssignment sliceEdge)
    (e : TensorNetworkTopology.UnSlicedClosedEdge sliceEdge) :
    glueClosed G sliceEdge hinj s γRem e.1 = γRem e := by
  have h : e.1 ∉ Finset.univ.image sliceEdge := e.2
  rw [glueClosed]
  split_ifs
  rfl

private noncomputable def closedSplitEquiv {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge) :
    SliceIndex (fun i ↦ G.closedDim (sliceEdge i)) × G.RemClosedAssignment sliceEdge ≃
      G.ClosedAssignment where
  toFun p := glueClosed G sliceEdge hinj p.1 p.2
  invFun γ := (fun i ↦ γ (sliceEdge i), fun e ↦ γ e.1)
  left_inv := fun ⟨s, γRem⟩ ↦ Prod.ext
    (funext fun i ↦ glueClosed_sliceEdge G sliceEdge hinj s γRem i)
    (funext fun e ↦ glueClosed_rem G sliceEdge hinj s γRem e)
  right_inv γ := by
    ext e : 1
    dsimp only
    by_cases h : e ∈ Finset.univ.image sliceEdge
    · rw [glueClosed]
      split_ifs
      exact Fin.ext (by rw [Fin.val_cast, slicedEdgeEquiv_symm_apply sliceEdge hinj ⟨e, h⟩])
    · rw [glueClosed]
      split_ifs
      rfl

private noncomputable def incidentNodeEquiv {V EOpen EClosed : Type*} [Fintype V]
    [DecidableEq EClosed] (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    Fin (G.edgeMultiplicity e) ≃ G.incidentNodes e :=
  (finCongr (G.edgeMultiplicity_def e)).trans (Finset.equivFin (G.incidentNodes e)).symm

private abbrev RemNode {V EOpen EClosed : Type*}
    (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ} (sliceEdge : Fin n → EClosed) :
    Type _ :=
  {v : V // ∀ i : Fin n, sliceEdge i ∉ G.incClosed v}

private theorem unique_slicedEdge_at_node {V EOpen EClosed : Type*}
    (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    {v : V} {i j : Fin n} (hi : sliceEdge i ∈ G.incClosed v)
    (hj : sliceEdge j ∈ G.incClosed v) : i = j := by
  by_contra hij
  have h : G.AreNonAdjacent (sliceEdge i) (sliceEdge j) := hnonadj hij
  rw [TensorNetworkTopology.areNonAdjacent_def] at h
  exact h v ⟨hi, hj⟩

private theorem incidentNodeEquiv_symm_heq {V EOpen EClosed : Type*} [Fintype V]
    [DecidableEq EClosed] (G : TensorNetworkTopology V EOpen EClosed)
    {e₁ e₂ : EClosed} (he : e₁ = e₂) {v : V}
    (h₁ : v ∈ G.incidentNodes e₁) (h₂ : v ∈ G.incidentNodes e₂) :
    HEq ((incidentNodeEquiv G e₁).symm ⟨v, h₁⟩) ((incidentNodeEquiv G e₂).symm ⟨v, h₂⟩) := by
  subst he
  rfl

private noncomputable def nodeSplitEquiv {V EOpen EClosed : Type*} [Fintype V]
    [DecidableEq EClosed] (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j))) :
    (Σ i : Fin n, Fin (G.edgeMultiplicity (sliceEdge i))) ⊕ RemNode G sliceEdge ≃ V where
  toFun
    | Sum.inl ⟨i, u⟩ => (incidentNodeEquiv G (sliceEdge i) u).1
    | Sum.inr v => v.1
  invFun v :=
    if h : ∃ i : Fin n, sliceEdge i ∈ G.incClosed v then
      let i := h.choose
      Sum.inl ⟨i, (incidentNodeEquiv G (sliceEdge i)).symm
        ⟨v, (G.mem_incidentNodes (sliceEdge i) v).mpr h.choose_spec⟩⟩
    else
      Sum.inr ⟨v, not_exists.mp h⟩
  left_inv x := by
    rcases x with ⟨i, u⟩ | ⟨v, hv⟩
    · dsimp only
      set v : V := (incidentNodeEquiv G (sliceEdge i) u).1
      have hiv : sliceEdge i ∈ G.incClosed v :=
        (G.mem_incidentNodes (sliceEdge i) v).mp (incidentNodeEquiv G (sliceEdge i) u).2
      split_ifs with h
      · have hj : h.choose = i :=
          unique_slicedEdge_at_node G sliceEdge hnonadj h.choose_spec hiv
        refine congrArg Sum.inl (Sigma.ext hj ?_)
        refine (incidentNodeEquiv_symm_heq G (congrArg sliceEdge hj) _
          (incidentNodeEquiv G (sliceEdge i) u).2).trans ?_
        exact heq_of_eq ((Equiv.symm_apply_eq _).mpr rfl)
      · exact False.elim (h ⟨i, hiv⟩)
    · dsimp only
      split_ifs with h
      · exact False.elim (hv h.choose h.choose_spec)
      · rfl
  right_inv v := by
    dsimp only
    split_ifs with h
    · exact congrArg Subtype.val
        (Equiv.apply_symm_apply (incidentNodeEquiv G (sliceEdge h.choose)) _)
    · rfl

private theorem slicedEdgeAtNode_eq {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    {v : V} {i : Fin n} (hiv : sliceEdge i ∈ G.incClosed v)
    {e : EClosed} (he : e ∈ G.incClosed v) (himg : e ∈ Finset.univ.image sliceEdge) :
    (slicedEdgeEquiv sliceEdge hinj).symm ⟨e, himg⟩ = i :=
  unique_slicedEdge_at_node G sliceEdge hnonadj
    (Eq.mpr (congrArg (· ∈ G.incClosed v)
      (slicedEdgeEquiv_symm_apply sliceEdge hinj ⟨e, himg⟩)) he) hiv

private noncomputable def localSlicedClosed {V EOpen EClosed : Type*} [Fintype V]
    [DecidableEq EClosed] (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (i : Fin n) (u : Fin (G.edgeMultiplicity (sliceEdge i)))
    (s_i : Fin (G.closedDim (sliceEdge i))) (γRem : G.RemClosedAssignment sliceEdge) :
    G.LocalClosedIdx (incidentNodeEquiv G (sliceEdge i) u).1 :=
  fun e ↦
    if h : e.1 ∈ Finset.univ.image sliceEdge then
      have hiv : sliceEdge i ∈ G.incClosed (incidentNodeEquiv G (sliceEdge i) u).1 :=
        (G.mem_incidentNodes (sliceEdge i) _).mp (incidentNodeEquiv G (sliceEdge i) u).2
      have hji := slicedEdgeAtNode_eq G sliceEdge hinj hnonadj hiv e.2 h
      have hie : sliceEdge i = e.1 :=
        Eq.trans (congrArg sliceEdge hji.symm) (slicedEdgeEquiv_symm_apply sliceEdge hinj ⟨e.1, h⟩)
      Fin.cast (congrArg G.closedDim hie) s_i
    else
      γRem ⟨e.1, h⟩

private theorem localSlicedClosed_eq_restrictClosed
    {V EOpen EClosed : Type*} [Fintype V] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (i : Fin n) (u : Fin (G.edgeMultiplicity (sliceEdge i)))
    (s : SliceIndex (fun j ↦ G.closedDim (sliceEdge j)))
    (γRem : G.RemClosedAssignment sliceEdge) :
    localSlicedClosed G sliceEdge hinj hnonadj i u (s i) γRem =
      G.restrictClosed (incidentNodeEquiv G (sliceEdge i) u).1
        (glueClosed G sliceEdge hinj s γRem) := by
  ext e : 1
  dsimp only [localSlicedClosed]
  rw [G.restrictClosed_apply, glueClosed]
  split_ifs with h
  · have hiv : sliceEdge i ∈ G.incClosed (incidentNodeEquiv G (sliceEdge i) u).1 :=
      (G.mem_incidentNodes (sliceEdge i) _).mp (incidentNodeEquiv G (sliceEdge i) u).2
    exact Fin.ext (by
      rw [Fin.val_cast, Fin.val_cast, slicedEdgeAtNode_eq G sliceEdge hinj hnonadj hiv e.2 h])
  · rfl

private theorem remEdge_not_mem_image {V EOpen EClosed : Type*} [DecidableEq EClosed]
    {G : TensorNetworkTopology V EOpen EClosed} {n : ℕ} {sliceEdge : Fin n → EClosed}
    (v : RemNode G sliceEdge) {e : EClosed} (he : e ∈ G.incClosed v.1) :
    e ∉ Finset.univ.image sliceEdge := fun h ↦ by
  rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
  exact v.2 i (hi ▸ he)

private def localRemClosed {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (v : RemNode G sliceEdge)
    (γRem : G.RemClosedAssignment sliceEdge) : G.LocalClosedIdx v.1 :=
  fun e ↦ γRem ⟨e.1, remEdge_not_mem_image v e.2⟩

private theorem localRemClosed_eq_restrictClosed {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (v : RemNode G sliceEdge) (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i)))
    (γRem : G.RemClosedAssignment sliceEdge) :
    localRemClosed G sliceEdge v γRem =
      G.restrictClosed v.1 (glueClosed G sliceEdge hinj s γRem) := by
  ext e : 1
  rw [G.restrictClosed_apply]
  exact (glueClosed_rem G sliceEdge hinj s γRem ⟨e.1, remEdge_not_mem_image v e.2⟩).symm

/-- Construction of a `FactoredSlicedNetwork` from a general tensor network topology `G`,
node tensors `A`, open-edge assignment `ω`, and `n` injective pairwise non-adjacent sliced
closed edges `sliceEdge : Fin n → EClosed`. -/
noncomputable def TensorNetworkTopology.toFactoredSlicedNetwork
    {V EOpen EClosed R : Type*}
    [Fintype V] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j))) :
    FactoredSlicedNetwork n (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) (G.RemClosedAssignment sliceEdge) R where
  slicedTensor i u s_i γRem :=
    let v := incidentNodeEquiv G (sliceEdge i) u
    A v.1 (G.restrictOpen v.1 ω) (localSlicedClosed G sliceEdge hinj hnonadj i u s_i γRem)
  remainderTensor γRem :=
    ∏ v : RemNode G sliceEdge, A v.1 (G.restrictOpen v.1 ω) (localRemClosed G sliceEdge v γRem)

/-- Remainder tensor of `G.toFactoredSlicedNetwork` equals `1` when every node of `G` is incident
to at least one sliced edge. -/
theorem TensorNetworkTopology.toFactoredSlicedNetwork_remainderTensor_eq_one
    {V EOpen EClosed R : Type*} [Fintype V] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (hcover : ∀ v : V, ∃ i : Fin n, sliceEdge i ∈ G.incClosed v)
    (γRem : G.RemClosedAssignment sliceEdge) :
    (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).remainderTensor γRem = 1 := by
  dsimp only [TensorNetworkTopology.toFactoredSlicedNetwork]
  exact Finset.prod_eq_one fun v _ ↦ False.elim (let ⟨i, hi⟩ := hcover v.1; v.2 i hi)

/-- Specification of each `slicedTensor` entry in `G.toFactoredSlicedNetwork`: it evaluates `A` at
an incident node `v` of `sliceEdge i` on a local closed assignment assigning `s_i` to
`sliceEdge i`. -/
theorem TensorNetworkTopology.toFactoredSlicedNetwork_slicedTensor_spec
    {V EOpen EClosed R : Type*} [Fintype V] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (i : Fin n) (u : Fin (G.edgeMultiplicity (sliceEdge i)))
    (s_i : Fin (G.closedDim (sliceEdge i))) (γRem : G.RemClosedAssignment sliceEdge) :
    ∃ (v : V) (hiv : sliceEdge i ∈ G.incClosed v) (γLoc : G.LocalClosedIdx v),
      (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).slicedTensor i u s_i γRem =
        A v (G.restrictOpen v ω) γLoc ∧
      (γLoc ⟨sliceEdge i, hiv⟩).1 = s_i.1 := by
  let vSub := incidentNodeEquiv G (sliceEdge i) u
  have hiv : sliceEdge i ∈ G.incClosed vSub.1 := (G.mem_incidentNodes _ _).mp vSub.2
  refine ⟨vSub.1, hiv, localSlicedClosed G sliceEdge hinj hnonadj i u s_i γRem, rfl, ?_⟩
  dsimp only [localSlicedClosed]
  have hmem : sliceEdge i ∈ Finset.univ.image sliceEdge :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simp only [hmem, ↓reduceDIte, Fin.val_cast]

/-- Exact factorization theorem: full contraction `G.contract A ω` of a tensor network `G`
equals the aggregated `finalContraction` of
`G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj` obtained by slicing along `n`
pairwise non-adjacent closed edges. -/
theorem TensorNetworkTopology.contract_eq_toFactoredSlicedNetwork
    {V EOpen EClosed R : Type*}
    [Fintype V] [Fintype EClosed] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j))) :
    G.contract A ω =
      (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).finalContraction := by
  rw [FactoredSlicedNetwork.finalContraction_eq_full_sum, TensorNetworkTopology.contract_def]
  symm
  refine Fintype.sum_equiv (closedSplitEquiv G sliceEdge hinj) _ _ fun p ↦ ?_
  rcases p with ⟨s, γRem⟩
  dsimp only [TensorNetworkTopology.toFactoredSlicedNetwork, closedSplitEquiv]
  let nodeTerm : V → R := fun v ↦
    A v (G.restrictOpen v ω) (G.restrictClosed v (glueClosed G sliceEdge hinj s γRem))
  have hsliced :
      (∏ i : Fin n, ∏ u : Fin (G.edgeMultiplicity (sliceEdge i)),
        A (incidentNodeEquiv G (sliceEdge i) u).1
          (G.restrictOpen (incidentNodeEquiv G (sliceEdge i) u).1 ω)
          (localSlicedClosed G sliceEdge hinj hnonadj i u (s i) γRem)) =
      ∏ x : (Σ i : Fin n, Fin (G.edgeMultiplicity (sliceEdge i))),
        nodeTerm (nodeSplitEquiv G sliceEdge hnonadj (Sum.inl x)) := by
    symm
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
    rw [localSlicedClosed_eq_restrictClosed]
    rfl
  have hrem :
      (∏ v : RemNode G sliceEdge,
        A v.1 (G.restrictOpen v.1 ω) (localRemClosed G sliceEdge v γRem)) =
      ∏ v : RemNode G sliceEdge, nodeTerm (nodeSplitEquiv G sliceEdge hnonadj (Sum.inr v)) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [localRemClosed_eq_restrictClosed]
    rfl
  rw [hsliced, hrem,
    ← Fintype.prod_sum_type (fun z ↦ nodeTerm (nodeSplitEquiv G sliceEdge hnonadj z))]
  exact Fintype.prod_equiv (nodeSplitEquiv G sliceEdge hnonadj) _ _ fun _ ↦ rfl

/-! ### 2. Realization of uncoded and encoded workers on `G.sliceTopology` -/

private noncomputable def extendLocalSlicedClosed {V EOpen EClosed : Type*}
    [DecidableEq EClosed] (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    {v : V} {i : Fin n} (hiv : sliceEdge i ∈ G.incClosed v)
    (s_i : Fin (G.closedDim (sliceEdge i)))
    (γLoc : (G.sliceTopology (Finset.univ.image sliceEdge)).LocalClosedIdx v) :
    G.LocalClosedIdx v :=
  fun e ↦
    if h : e.1 ∈ Finset.univ.image sliceEdge then
      have hji := slicedEdgeAtNode_eq G sliceEdge hinj hnonadj hiv e.2 h
      have hie : sliceEdge i = e.1 :=
        Eq.trans (congrArg sliceEdge hji.symm) (slicedEdgeEquiv_symm_apply sliceEdge hinj ⟨e.1, h⟩)
      Fin.cast (congrArg G.closedDim hie) s_i
    else
      γLoc ⟨⟨e.1, h⟩, Finset.mem_subtype.mpr e.2⟩

private def extendLocalRemClosed {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (v : RemNode G sliceEdge)
    (γLoc : (G.sliceTopology (Finset.univ.image sliceEdge)).LocalClosedIdx v.1) :
    G.LocalClosedIdx v.1 :=
  fun e ↦ γLoc ⟨⟨e.1, remEdge_not_mem_image v e.2⟩, Finset.mem_subtype.mpr e.2⟩

/-- Node tensor family on the sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)`
obtained by replacing each node incident to `sliceEdge i` with a scalar linear combination
weighted by `coeff i u`, leaving all non-incident nodes unchanged. -/
noncomputable def TensorNetworkTopology.linearEncodedNodeTensors
    {V EOpen EClosed R : Type*} [Fintype V] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (coeff : ∀ i : Fin n, Fin (G.edgeMultiplicity (sliceEdge i)) →
      Fin (G.closedDim (sliceEdge i)) → R) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors R :=
  fun v ωLoc γLoc ↦
    if h : ∃ i : Fin n, sliceEdge i ∈ G.incClosed v then
      let i := h.choose
      let u := (incidentNodeEquiv G (sliceEdge i)).symm
        ⟨v, (G.mem_incidentNodes (sliceEdge i) v).mpr h.choose_spec⟩
      ∑ s_i : Fin (G.closedDim (sliceEdge i)),
        coeff i u s_i *
          A v ωLoc (extendLocalSlicedClosed G sliceEdge hinj hnonadj h.choose_spec s_i γLoc)
    else
      A v ωLoc (extendLocalRemClosed G sliceEdge ⟨v, not_exists.mp h⟩ γLoc)

/-- Node tensor family on the sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)`
for the uncoded sliced partition fixing each `sliceEdge i` to coordinate `s i`. -/
noncomputable def TensorNetworkTopology.uncodedSliceNodeTensors
    {V EOpen EClosed R : Type*} [Fintype V] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i))) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors R :=
  G.linearEncodedNodeTensors A sliceEdge hinj hnonadj
    (fun i _ s_i ↦ if s_i = s i then 1 else 0)

/-- Definitional expansion of `TensorNetworkTopology.uncodedSliceNodeTensors`. -/
theorem TensorNetworkTopology.uncodedSliceNodeTensors_def
    {V EOpen EClosed R : Type*} [Fintype V] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i))) :
    G.uncodedSliceNodeTensors A sliceEdge hinj hnonadj s =
      G.linearEncodedNodeTensors A sliceEdge hinj hnonadj
        (fun i _ s_i ↦ if s_i = s i then 1 else 0) := by
  rw [TensorNetworkTopology.uncodedSliceNodeTensors]

/-- Casts a global open-edge assignment `ω : G.OpenAssignment` to the identical open-edge
assignment type of `G.sliceTopology sliced`. -/
@[expose] def TensorNetworkTopology.sliceOpenAssignment
    {V EOpen EClosed : Type*} [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed)
    (ω : G.OpenAssignment) : (G.sliceTopology sliced).OpenAssignment :=
  ω

private theorem sum_coeff_mul_eq {R : Type*} [CommSemiring R] {n : ℕ} {m L : Fin n → ℕ}
    (coeff : ∀ i : Fin n, Fin (m i) → Fin (L i) → R)
    {i₁ i₂ : Fin n} (hi : i₁ = i₂) {u₁ : Fin (m i₁)} {u₂ : Fin (m i₂)} (hu : HEq u₁ u₂)
    (f₁ : Fin (L i₁) → R) (f₂ : Fin (L i₂) → R)
    (hf : ∀ (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)), k₁.1 = k₂.1 → f₁ k₁ = f₂ k₂) :
    (∑ s_i : Fin (L i₁), coeff i₁ u₁ s_i * f₁ s_i) =
      ∑ s_i : Fin (L i₂), coeff i₂ u₂ s_i * f₂ s_i := by
  subst hi
  cases hu
  exact Finset.sum_congr rfl fun s_i _ ↦ congrArg (coeff i₁ u₁ s_i * ·) (hf s_i s_i rfl)

private theorem extendLocalSlicedClosed_restrictClosed
    {V EOpen EClosed : Type*} [Fintype V] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed)
    {n : ℕ} (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    {i₁ i₂ : Fin n} {u : Fin (G.edgeMultiplicity (sliceEdge i₂))}
    (hiv₁ : sliceEdge i₁ ∈ G.incClosed (incidentNodeEquiv G (sliceEdge i₂) u).1)
    {k₁ : Fin (G.closedDim (sliceEdge i₁))} {k₂ : Fin (G.closedDim (sliceEdge i₂))}
    (hk : k₁.1 = k₂.1)
    (γRem : (G.sliceTopology (Finset.univ.image sliceEdge)).ClosedAssignment) :
    extendLocalSlicedClosed G sliceEdge hinj hnonadj hiv₁ k₁
        ((G.sliceTopology (Finset.univ.image sliceEdge)).restrictClosed _ γRem) =
      localSlicedClosed G sliceEdge hinj hnonadj i₂ u k₂ γRem :=
  funext fun _ ↦
    dite_congr rfl (fun _ ↦ Fin.ext (by rw [Fin.val_cast, Fin.val_cast, hk])) fun _ ↦ rfl

/-- Contracting the sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)` with
`G.linearEncodedNodeTensors A sliceEdge hinj hnonadj coeff` equals the `workerContraction` of the
corresponding `EncodedWorkerNetwork` built from `G.toFactoredSlicedNetwork`. -/
theorem TensorNetworkTopology.sliceTopology_contract_linearEncoded
    {V EOpen EClosed R : Type*}
    [Fintype V] [Fintype EClosed] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (coeff : ∀ i : Fin n, Fin (G.edgeMultiplicity (sliceEdge i)) →
      Fin (G.closedDim (sliceEdge i)) → R) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).contract
        (G.linearEncodedNodeTensors A sliceEdge hinj hnonadj coeff)
        (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω) =
      (EncodedWorkerNetwork.mk
        (fun i u γRem ↦ ∑ s_i : Fin (G.closedDim (sliceEdge i)),
          coeff i u s_i *
            (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).slicedTensor i u s_i γRem)
        (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).remainderTensor
      ).workerContraction := by
  rw [TensorNetworkTopology.contract_def, EncodedWorkerNetwork.workerContraction_def]
  let Gs := G.sliceTopology (Finset.univ.image sliceEdge)
  let remEquiv : Gs.ClosedAssignment ≃ G.RemClosedAssignment sliceEdge := Equiv.refl _
  refine Fintype.sum_equiv remEquiv _ _ fun γRem ↦ ?_
  dsimp only
  symm
  let nodeVal : V → R := fun v ↦
    G.linearEncodedNodeTensors A sliceEdge hinj hnonadj coeff v
      (Gs.restrictOpen v (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω))
      (Gs.restrictClosed v γRem)
  have hsliced :
      (∏ i : Fin n, ∏ u : Fin (G.edgeMultiplicity (sliceEdge i)),
        ∑ s_i : Fin (G.closedDim (sliceEdge i)),
          coeff i u s_i *
            (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).slicedTensor i u s_i
              (remEquiv γRem)) =
      ∏ x : (Σ i : Fin n, Fin (G.edgeMultiplicity (sliceEdge i))),
        nodeVal (nodeSplitEquiv G sliceEdge hnonadj (Sum.inl x)) := by
    symm
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
    change nodeVal (incidentNodeEquiv G (sliceEdge i) u).1 = _
    dsimp only [nodeVal, TensorNetworkTopology.linearEncodedNodeTensors,
      TensorNetworkTopology.toFactoredSlicedNetwork]
    set v : V := (incidentNodeEquiv G (sliceEdge i) u).1
    have hiv : sliceEdge i ∈ G.incClosed v :=
      (G.mem_incidentNodes (sliceEdge i) v).mp (incidentNodeEquiv G (sliceEdge i) u).2
    split_ifs with h
    · have hj : h.choose = i := unique_slicedEdge_at_node G sliceEdge hnonadj h.choose_spec hiv
      have hu : HEq ((incidentNodeEquiv G (sliceEdge h.choose)).symm
          ⟨v, (G.mem_incidentNodes (sliceEdge h.choose) v).mpr h.choose_spec⟩) u :=
        (incidentNodeEquiv_symm_heq G (congrArg sliceEdge hj) _
          (incidentNodeEquiv G (sliceEdge i) u).2).trans
          (heq_of_eq ((Equiv.symm_apply_eq _).mpr rfl))
      refine sum_coeff_mul_eq coeff hj hu _ _ fun k₁ k₂ hk ↦ ?_
      exact congrArg (A v _)
        (extendLocalSlicedClosed_restrictClosed G sliceEdge hinj hnonadj h.choose_spec hk γRem)
    · exact False.elim (h ⟨i, hiv⟩)
  have hrem :
      (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).remainderTensor (remEquiv γRem) =
      ∏ v : RemNode G sliceEdge, nodeVal (nodeSplitEquiv G sliceEdge hnonadj (Sum.inr v)) := by
    symm
    dsimp only [TensorNetworkTopology.toFactoredSlicedNetwork]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    change nodeVal v.1 = _
    dsimp only [nodeVal, TensorNetworkTopology.linearEncodedNodeTensors]
    split_ifs with h
    · exact False.elim (v.2 h.choose h.choose_spec)
    · rfl
  rw [hsliced, hrem,
    ← Fintype.prod_sum_type (fun z ↦ nodeVal (nodeSplitEquiv G sliceEdge hnonadj z))]
  exact Fintype.prod_equiv (nodeSplitEquiv G sliceEdge hnonadj) _ _ fun _ ↦ rfl

/-- Contracting the sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)` with
`G.uncodedSliceNodeTensors A sliceEdge hinj hnonadj s` equals the `sliceContraction` at slice `s`
of `G.toFactoredSlicedNetwork`. -/
theorem TensorNetworkTopology.sliceTopology_contract_uncodedSlice
    {V EOpen EClosed R : Type*}
    [Fintype V] [Fintype EClosed] [DecidableEq EClosed] [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i))) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).contract
        (G.uncodedSliceNodeTensors A sliceEdge hinj hnonadj s)
        (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω) =
      (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).sliceContraction s := by
  rw [TensorNetworkTopology.uncodedSliceNodeTensors_def,
    G.sliceTopology_contract_linearEncoded A ω sliceEdge hinj hnonadj,
    EncodedWorkerNetwork.workerContraction_def, FactoredSlicedNetwork.sliceContraction_def]
  simp

/-- Slicing closed edges `sliced` out of `G` yields a residual topology whose closed-assignment
contraction cost satisfies `(G.sliceTopology sliced).contractionCost ≤ G.contractionCost`
whenever every sliced edge has positive dimension. -/
theorem TensorNetworkTopology.sliceTopology_contractionCost_le
    {V EOpen EClosed : Type*} [Fintype V] [Fintype EClosed] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed)
    (hdim : ∀ e ∈ sliced, 0 < G.closedDim e) :
    (G.sliceTopology sliced).contractionCost ≤ G.contractionCost := by
  rw [TensorNetworkTopology.contractionCost_def, TensorNetworkTopology.contractionCost_def]
  refine Nat.mul_le_mul_right _ ?_
  let f : (G.sliceTopology sliced).ClosedAssignment → G.ClosedAssignment :=
    fun γ e ↦
      if he : e ∈ sliced then
        ⟨0, hdim e he⟩
      else
        Fin.cast (G.sliceTopology_closedDim sliced ⟨e, he⟩) (γ ⟨e, he⟩)
  have hf : Function.Injective f := by
    intro γ₁ γ₂ h
    ext ⟨e, he⟩
    have h0 := congrArg Fin.val (congrFun h e)
    dsimp only [f] at h0
    rw [dite_eq_right (fun hmem ↦ False.elim (he hmem)),
      dite_eq_right (fun hmem ↦ False.elim (he hmem)), Fin.val_cast, Fin.val_cast] at h0
    exact h0
  exact Fintype.card_le_of_injective f hf

/-- Slicing at least one closed edge of dimension strictly greater than `1` in a nonempty tensor
network with positive closed-edge dimensions strictly reduces the closed-assignment contraction
cost: `(G.sliceTopology sliced).contractionCost < G.contractionCost`. -/
theorem TensorNetworkTopology.sliceTopology_contractionCost_lt
    {V EOpen EClosed : Type*} [Fintype V] [Nonempty V] [Fintype EClosed] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed)
    (hpos : ∀ e : EClosed, 0 < G.closedDim e)
    (hgt : ∃ e ∈ sliced, 1 < G.closedDim e) :
    (G.sliceTopology sliced).contractionCost < G.contractionCost := by
  rcases hgt with ⟨e₀, he₀, hd₀⟩
  rw [TensorNetworkTopology.contractionCost_def, TensorNetworkTopology.contractionCost_def]
  refine Nat.mul_lt_mul_of_pos_right ?_ Fintype.card_pos
  let f : (G.sliceTopology sliced).ClosedAssignment → G.ClosedAssignment :=
    fun γ e ↦
      if he : e ∈ sliced then
        ⟨0, hpos e⟩
      else
        Fin.cast (G.sliceTopology_closedDim sliced ⟨e, he⟩) (γ ⟨e, he⟩)
  have hf : Function.Injective f := by
    intro γ₁ γ₂ h
    ext ⟨e, he⟩
    have h0 := congrArg Fin.val (congrFun h e)
    dsimp only [f] at h0
    rw [dite_eq_right (fun hmem ↦ False.elim (he hmem)),
      dite_eq_right (fun hmem ↦ False.elim (he hmem)), Fin.val_cast, Fin.val_cast] at h0
    exact h0
  have hnsurj : ¬Function.Surjective f := by
    intro hsurj
    let γAlt : G.ClosedAssignment := fun e ↦
      if h : e = e₀ then ⟨1, h ▸ hd₀⟩ else ⟨0, hpos e⟩
    obtain ⟨γ, hγ⟩ := hsurj γAlt
    have hval := congrArg Fin.val (congrFun hγ e₀)
    dsimp only [f, γAlt] at hval
    rw [dite_eq_left he₀, dite_eq_left rfl] at hval
    exact zero_ne_one hval
  exact Fintype.card_lt_of_injective_not_surjective f hf hnsurj

/-! ### 3. Master node encoding versus edge contraction complexity -/

/-- Number of open edges $m(k - 1)$ of the intermediate tensor produced when contracting a single
$m$-node closed edge in a regular tensor network where every node has degree $k$. -/
def regularIntermediateOpenEdges (m k : ℕ) : ℕ :=
  m * (k - 1)

/-- Definitional expansion of `regularIntermediateOpenEdges`. -/
theorem regularIntermediateOpenEdges_def (m k : ℕ) :
    regularIntermediateOpenEdges m k = m * (k - 1) := by
  rw [regularIntermediateOpenEdges]

/-- Arithmetic cost $L^{m(k-1)} \cdot L$ of contracting a single $m$-node closed edge of dimension
$L$ in a regular degree-$k$ tensor network. -/
def regularEdgeContractionCost (L m k : ℕ) : ℕ :=
  L ^ regularIntermediateOpenEdges m k * L

/-- Definitional expansion of `regularEdgeContractionCost`. -/
theorem regularEdgeContractionCost_def (L m k : ℕ) :
    regularEdgeContractionCost L m k = L ^ regularIntermediateOpenEdges m k * L := by
  rw [regularEdgeContractionCost]

/-- Arithmetic cost $L^{k-1} \cdot L$ of encoding one sliced tensor by forming a linear combination
of $L$ sliced subtensors, each having $k - 1$ uncontracted edges of dimension $L$. -/
def regularSliceEncodingCost (L k : ℕ) : ℕ :=
  L ^ (k - 1) * L

/-- Definitional expansion of `regularSliceEncodingCost`. -/
theorem regularSliceEncodingCost_def (L k : ℕ) :
    regularSliceEncodingCost L k = L ^ (k - 1) * L := by
  rw [regularSliceEncodingCost]

/-- In a regular degree-$k$ tensor network with $m$-node edges of dimension $L$, the single-edge
contraction cost equals $L^{m(k-1)+1}$. -/
theorem regularEdgeContractionCost_eq_pow (L m k : ℕ) :
    regularEdgeContractionCost L m k = L ^ (m * (k - 1) + 1) := by
  rw [regularEdgeContractionCost_def, regularIntermediateOpenEdges_def, ← pow_succ]

/-- In a regular degree-$k$ tensor network ($k \ge 1$) with edges of dimension $L$, the encoding
cost for a sliced tensor equals $L^k$. -/
theorem regularSliceEncodingCost_eq_pow {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    regularSliceEncodingCost L k = L ^ k := by
  rw [regularSliceEncodingCost_def, ← pow_succ, Nat.sub_add_cancel hk]

/-- For any non-trivial index dimension $L > 1$, edge multiplicity $m \ge 2$, and node degree
$k \ge 2$, the master node's per-tensor slice encoding cost $L^k$ is strictly smaller than the
single-edge contraction cost $L^{m(k-1)+1}$. -/
theorem regularSliceEncodingCost_lt_regularEdgeContractionCost
    {L m k : ℕ} (hL : 1 < L) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    regularSliceEncodingCost L k < regularEdgeContractionCost L m k := by
  rw [regularSliceEncodingCost_eq_pow (by omega), regularEdgeContractionCost_eq_pow]
  refine Nat.pow_lt_pow_right hL ?_
  have hk1 : 1 ≤ k - 1 := by omega
  have hmul : 2 * (k - 1) ≤ m * (k - 1) := Nat.mul_le_mul_right (k - 1) hm
  omega

/-- For a Projected Entangled-Pair States (PEPS) 2D-grid tensor network with node degree $k = 4$
and 2-node edges ($m = 2$) of dimension $L$, contracting a single edge has cost $L^7$. -/
@[simp]
theorem peps_regularEdgeContractionCost (L : ℕ) :
    regularEdgeContractionCost L 2 4 = L ^ 7 := by
  rw [regularEdgeContractionCost_eq_pow]

/-- For a PEPS 2D-grid tensor network with node degree $k = 4$ and edge dimension $L$, encoding
a sliced tensor has cost $L^4$. -/
@[simp]
theorem peps_regularSliceEncodingCost (L : ℕ) :
    regularSliceEncodingCost L 4 = L ^ 4 := by
  rw [regularSliceEncodingCost_eq_pow (by decide)]

/-- In the PEPS benchmark ($k = 4, m = 2$) with index dimension $L > 1$, the encoding cost $L^4$
is strictly smaller than the single-edge contraction cost $L^7$. -/
theorem peps_encodingCost_lt_contractionCost {L : ℕ} (hL : 1 < L) :
    regularSliceEncodingCost L 4 < regularEdgeContractionCost L 2 4 :=
  regularSliceEncodingCost_lt_regularEdgeContractionCost hL (by decide) (by decide)

/-- Topology-anchored intermediate open-edge count: in any tensor network `G` where a closed edge
`e` has multiplicity `m` and every node `v ∈ G.incidentNodes e` has total degree
`(G.incOpen v).card + (G.incClosed v).card = k`, contracting `e` leaves `m * (k - 1)` uncontracted
incident legs across the `m` tensors incident to `e`. -/
theorem TensorNetworkTopology.regular_intermediateOpenEdges_eq
    {V EOpen EClosed : Type*} [Fintype V] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) (m k : ℕ)
    (hm : G.edgeMultiplicity e = m)
    (hdeg : ∀ v ∈ G.incidentNodes e, (G.incOpen v).card + (G.incClosed v).card = k) :
    (∑ v ∈ G.incidentNodes e, ((G.incOpen v).card + (G.incClosed v).card - 1)) =
      regularIntermediateOpenEdges m k := by
  rw [regularIntermediateOpenEdges_def]
  calc
    (∑ v ∈ G.incidentNodes e, ((G.incOpen v).card + (G.incClosed v).card - 1))
      = ∑ _v ∈ G.incidentNodes e, (k - 1) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [hdeg v hv]
    _ = (G.incidentNodes e).card * (k - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = m * (k - 1) := by
        rw [← TensorNetworkTopology.edgeMultiplicity_def, hm]

/-- Topology-anchored sliced subtensor size: for a node `v` incident to closed edge `e` of total
degree `(G.incOpen v).card + (G.incClosed v).card = k` in a network where all incident edges of `v`
have dimension `L`, each sliced subtensor on `G.sliceTopology {e}` has `L ^ (k - 1)` entries, so
forming a linear combination of the `G.closedDim e = L` sliced subtensors takes
`regularSliceEncodingCost L k` scalar operations. -/
theorem TensorNetworkTopology.regular_slicedNode_encodingCost_eq
    {V EOpen EClosed : Type*} [DecidableEq EOpen] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (v : V) (e : EClosed)
    (he : e ∈ G.incClosed v) (L k : ℕ)
    (hdeg : (G.incOpen v).card + (G.incClosed v).card = k)
    (hopen : ∀ eo ∈ G.incOpen v, G.openDim eo = L)
    (hclosed : ∀ ec ∈ G.incClosed v, G.closedDim ec = L) :
    Fintype.card
        ((G.sliceTopology ({e} : Finset EClosed)).LocalOpenIdx v ×
          (G.sliceTopology ({e} : Finset EClosed)).LocalClosedIdx v) *
        G.closedDim e =
      regularSliceEncodingCost L k := by
  have hsubCard :
      ((G.incClosed v).subtype (· ∉ ({e} : Finset EClosed))).card = (G.incClosed v).card - 1 := by
    rw [Finset.card_subtype]
    have hfilt : (G.incClosed v).filter (· ∉ ({e} : Finset EClosed)) = (G.incClosed v).erase e := by
      ext x
      simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem he]
  have hopenCard :
      Fintype.card ((G.sliceTopology ({e} : Finset EClosed)).LocalOpenIdx v) =
        L ^ (G.incOpen v).card := by
    rw [Fintype.card_pi]
    calc
      (∏ eo : (G.sliceTopology ({e} : Finset EClosed)).incOpen v,
          Fintype.card (Fin ((G.sliceTopology ({e} : Finset EClosed)).openDim eo.1)))
        = ∏ _eo : (G.incOpen v), L := by
          refine Finset.prod_congr rfl fun eo _ ↦ ?_
          rw [Fintype.card_fin, G.sliceTopology_openDim, hopen eo.1 eo.2]
      _ = L ^ (G.incOpen v).card := by simp
  have hclosedCard :
      Fintype.card ((G.sliceTopology ({e} : Finset EClosed)).LocalClosedIdx v) =
        L ^ ((G.incClosed v).card - 1) := by
    rw [Fintype.card_pi]
    calc
      (∏ ec : (G.sliceTopology ({e} : Finset EClosed)).incClosed v,
          Fintype.card (Fin ((G.sliceTopology ({e} : Finset EClosed)).closedDim ec.1)))
        = ∏ _ec : (G.incClosed v).subtype (· ∉ ({e} : Finset EClosed)), L := by
          refine Finset.prod_congr rfl fun ec _ ↦ ?_
          rw [Fintype.card_fin, G.sliceTopology_closedDim]
          exact hclosed ec.1.1 (Finset.mem_subtype.mp ec.2)
      _ = L ^ ((G.incClosed v).card - 1) := by
          simp [hsubCard]
  have hposC : 1 ≤ (G.incClosed v).card := Finset.one_le_card.mpr ⟨e, he⟩
  rw [Fintype.card_prod, hopenCard, hclosedCard, ← pow_add, hclosed e he,
    regularSliceEncodingCost_def]
  have hexp : (G.incOpen v).card + ((G.incClosed v).card - 1) = k - 1 := by omega
  rw [hexp]

/-- Fixing or modifying open-edge dimensions without removing closed edges leaves the
closed-assignment contraction cost `G.contractionCost` unchanged (unlike slicing a closed edge of
dimension strictly greater than `1`). -/
theorem TensorNetworkTopology.contractionCost_eq_of_closedDim_eq
    {V EOpen₁ EOpen₂ EClosed : Type*} [Fintype V] [Fintype EClosed] [DecidableEq EClosed]
    (G₁ : TensorNetworkTopology V EOpen₁ EClosed)
    (G₂ : TensorNetworkTopology V EOpen₂ EClosed)
    (hclosed : G₁.closedDim = G₂.closedDim) :
    G₁.contractionCost = G₂.contractionCost := by
  rw [TensorNetworkTopology.contractionCost_def, TensorNetworkTopology.contractionCost_def,
    Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin, hclosed]

end

end Papers.arxiv_2405_13946
