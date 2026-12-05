module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03720.VRHWorkspace

/-!
# Composable `SUM`+`MEAN` QP Primitives on `fullVarRelHypergraph`

Formalizes the elementary distributed `SUM`+`MEAN` `UniEGNN` layer primitives (pointwise local
updates, `A *ᵥ`, `Aᵀ *ᵥ`, `c`, `Q *ᵥ` under symmetry, variable/constraint sums and power-sum
minima, and `.obj`-to-variable/constraint broadcasts) on `fullVarRelHypergraph` from
`arXiv:2410.03720v1` (`main.tex`, Appendix B.3) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».vrhSimulates_local`,
  `Papers.«arxiv-2410.03720».vrhSimulates_mulVecA`,
  `Papers.«arxiv-2410.03720».vrhSimulates_mulVecAT`,
  `Papers.«arxiv-2410.03720».vrhSimulates_vecC`,
  `Papers.«arxiv-2410.03720».vrhSimulates_mulVecQ`,
  `Papers.«arxiv-2410.03720».vrhSimulates_varSum`,
  `Papers.«arxiv-2410.03720».vrhSimulates_varMin`,
  `Papers.«arxiv-2410.03720».vrhSimulates_broadcastVar`,
  `Papers.«arxiv-2410.03720».vrhSimulates_conSum`,
  `Papers.«arxiv-2410.03720».vrhSimulates_conMin`,
  `Papers.«arxiv-2410.03720».vrhSimulates_broadcastCon`: distributed `SUM`+`MEAN` QP primitives.

## Source correspondence

- Appendix B.3 (`main.tex:804-875`): distributed message-passing primitives implementing
  Lines 1--11 of Algorithm `\ref{alg:CG}` and Lines 1--8 of Algorithm `\ref{alg:IPM}`.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix
open scoped Hypergraph

/-! ### Explicit `SUM`+`MEAN` QP primitives on `fullVarRelHypergraph` -/

private noncomputable def mkVRHLayer {n m K : ℕ} [NeZero n] [NeZero m]
    (φ_e : ℝ → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m)
    (φ_v : Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m →
      Fin (vrhHiddenDim n m K) → ℝ) :
    UniEGNNLayer (Fin (vrhHiddenDim n m K) → ℝ) :=
  uniEGNNSumMeanLayer
    (fun xE mE ↦ vrhPack 0 (vrhSlotW xE) 0 0 0 (φ_e (vrhSlotW xE) mE))
    (fun xV mV ↦
      let r := vrhDecodeRole (vrhSlotRole xV)
      φ_v r xV ((vrhRoleDeg n m r : ℝ) • vrhSlotScr mV))

private theorem eval_mkVRHLayer {n m K : ℕ} [NeZero n] [NeZero m]
    (φ_e : ℝ → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m)
    (φ_v : Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m →
      Fin (vrhHiddenDim n m K) → ℝ)
    (I : QPInstance n m) (ws : VRHWorkspace n m K) (scr : VRHScratch n m)
    {hE : E(fullVarRelHypergraph n m) → Fin (vrhHiddenDim n m K) → ℝ} (hEv : VRHEdgeValid I hE) :
    let H₀ := fullVarRelHypergraph n m
    let st' := (mkVRHLayer φ_e φ_v).eval H₀ (vrhVertexCode I ws scr, hE)
    VRHEdgeValid I st'.2 ∧ ∀ v : VRHVertex n m, st'.1 v =
      φ_v (vrhRole v) (vrhVertexCode I ws scr v)
        ((edgeNbrMultiset H₀ (fun e ↦ φ_e (vrhEdgeWeight I.toQCQP (e : Set _))
          ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum)) v).sum) := by
  intro H₀ st'
  have hhE' : ∀ e : E(H₀), st'.2 e = vrhPack 0 (vrhEdgeWeight I.toQCQP (e : Set _)) 0 0 0
      (φ_e (vrhEdgeWeight I.toQCQP (e : Set _))
        ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum)) := fun e ↦ by
    simp only [st', UniEGNNLayer.eval_snd, mkVRHLayer, uniEGNNSumMeanLayer_def,
      vrhEdgeValid_iff.mp hEv e]
  refine ⟨vrhEdgeValid_iff.mpr fun e ↦ by simp only [hhE' e, vrhSlotW_vrhPack], fun v ↦ ?_⟩
  have hr : vrhDecodeRole (vrhSlotRole (vrhVertexCode I ws scr v)) = vrhRole v := by
    cases v <;> simp
  have hdeg := card_edgeNbrMultiset_fullVarRelHypergraph st'.2 v
  have hpos : (edgeNbrMultiset H₀ st'.2 v).card ≠ 0 := by
    rw [hdeg]; exact (vrhRoleDeg_pos n m (vrhRole v)).ne'
  have hscr :
      (vrhRoleDeg n m (vrhRole v) : ℝ) • vrhSlotScr (multisetMean (edgeNbrMultiset H₀ st'.2 v)) =
      (edgeNbrMultiset H₀ (fun e ↦ φ_e (vrhEdgeWeight I.toQCQP (e : Set _))
        ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum)) v).sum := by
    ext j
    have hidx : 6 + 3 * K + j.1 < vrhHiddenDim n m K := by simp [vrhHiddenDim_def]
    have hmean := congrFun (card_smul_multisetMean_of_ne_zero hpos) ⟨6 + 3 * K + j.1, hidx⟩
    rw [hdeg] at hmean
    have hL : ((vrhRoleDeg n m (vrhRole v) : ℝ) •
        vrhSlotScr (multisetMean (edgeNbrMultiset H₀ st'.2 v))) j =
        (vrhRoleDeg n m (vrhRole v) : ℝ) *
          multisetMean (edgeNbrMultiset H₀ st'.2 v) ⟨6 + 3 * K + j.1, hidx⟩ := by
      rw [Pi.smul_apply, smul_eq_mul, vrhSlotScr_apply]
    have hM : (vrhRoleDeg n m (vrhRole v) : ℝ) *
        multisetMean (edgeNbrMultiset H₀ st'.2 v) ⟨6 + 3 * K + j.1, hidx⟩ =
        (edgeNbrMultiset H₀ st'.2 v).sum ⟨6 + 3 * K + j.1, hidx⟩ := by simpa using hmean
    rw [hL, hM]
    let pH : (Fin (vrhHiddenDim n m K) → ℝ) →+ ℝ :=
      Pi.evalAddMonoidHom (fun _ : Fin (vrhHiddenDim n m K) ↦ ℝ) ⟨6 + 3 * K + j.1, hidx⟩
    let pS : VRHScratch n m →+ ℝ :=
      Pi.evalAddMonoidHom (fun _ : Fin (2 * max n m + 3) ↦ ℝ) j
    change pH (edgeNbrMultiset H₀ st'.2 v).sum = pS (edgeNbrMultiset H₀ _ v).sum
    rw [pH.map_multiset_sum, pS.map_multiset_sum, edgeNbrMultiset_def, edgeNbrMultiset_def,
      Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun e _ ↦ by
      change st'.2 e ⟨6 + 3 * K + j.1, hidx⟩ = _
      rw [← vrhSlotScr_apply (st'.2 e) j, hhE' e, vrhSlotScr_vrhPack]; rfl)
  rw [show st'.1 v = φ_v (vrhDecodeRole (vrhSlotRole (vrhVertexCode I ws scr v)))
      (vrhVertexCode I ws scr v)
      ((vrhRoleDeg n m (vrhDecodeRole (vrhSlotRole (vrhVertexCode I ws scr v))) : ℝ) •
        vrhSlotScr (multisetMean (edgeNbrMultiset H₀ st'.2 v))) by
    simp only [st', UniEGNNLayer.eval_fst, mkVRHLayer, uniEGNNSumMeanLayer_def], hr, hscr]

private theorem sum_vertexNbr_triple {V G : Type*} [Fintype V] [AddCommMonoid G]
    {H : Hypergraph V} {a b c : V} (he : ({a, b, c} : Set V) ∈ E(H))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : V → G) :
    (vertexNbrMultiset H f {a, b, c}).sum = f a + f b + f c := by
  classical
  rw [vertexNbrMultiset_def, vertexNeighborhood_eq_self he, ← Finset.sum_eq_multiset_sum,
    Finset.sum_congr (by ext u; simp : _ = insert a (insert b {c} : Finset V)) fun _ _ ↦ rfl,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private theorem sum_edgeNbr_support {n m : ℕ} {ι G : Type*} [AddCommMonoid G] (s : Finset ι)
    (mkE : ι → E(fullVarRelHypergraph n m)) (f : E(fullVarRelHypergraph n m) → G)
    (v : VRHVertex n m) (hmem : ∀ a ∈ s, v ∈ (mkE a : Set _))
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, mkE a₁ = mkE a₂ → a₁ = a₂)
    (hsupp : ∀ e : E(fullVarRelHypergraph n m), v ∈ (e : Set _) → f e ≠ 0 → ∃ a ∈ s, mkE a = e) :
    (edgeNbrMultiset (fullVarRelHypergraph n m) f v).sum = ∑ a ∈ s, f (mkE a) := by
  classical
  let H₀ := fullVarRelHypergraph n m; let _ : Fintype E(H₀) := Fintype.ofFinite E(H₀)
  rw [edgeNbrMultiset_def, ← Finset.sum_eq_multiset_sum]; symm
  refine Finset.sum_bij_ne_zero (fun a _ _ ↦ mkE a)
    (fun a ha _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_hyperedgeNeighborhood_iff.mpr ⟨(mkE a).2, hmem a ha⟩⟩)
    (fun a₁ ha₁ _ a₂ ha₂ _ h ↦ hinj a₁ ha₁ a₂ ha₂ h) (fun e he hne ↦ ?_) (fun _ _ _ ↦ rfl)
  obtain ⟨a, ha, rfl⟩ :=
    hsupp e (mem_hyperedgeNeighborhood_iff.mp (Finset.mem_filter.mp he).2).2 hne
  exact ⟨a, ha, hne, rfl⟩

private noncomputable def edgeFamTag {n m K : ℕ} (s : Fin (vrhHiddenDim n m K) → ℝ) : Fin 5 :=
  let r := vrhSlotRole s
  if r 1 = 1 ∧ r 4 = 1 then 0 else if r 2 = 1 ∧ r 4 = 1 then 1 else
    if r 0 = 2 ∧ r 4 = 1 then 2 else if r 1 = 1 ∧ r 3 = 1 then 3 else 4

private def mkVO0Edge {n : ℕ} (m : ℕ) (i : Fin n) : E(fullVarRelHypergraph n m) :=
  ⟨{.var i, .degZero, .obj},
    mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
private def mkVO2Edge {n : ℕ} (m : ℕ) (i : Fin n) : E(fullVarRelHypergraph n m) :=
  ⟨{.var i, .degTwo, .obj},
    mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))⟩
private def mkVC0Edge {n m : ℕ} (k : Fin m) (i : Fin n) : E(fullVarRelHypergraph n m) :=
  ⟨{.var i, .degZero, .constraint k},
    mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inr (Or.inl (Or.inl ⟨k, i, rfl⟩)))⟩

private theorem mkVO0Edge_inj {n m : ℕ} {i₁ i₂ : Fin n}
    (h : mkVO0Edge m i₁ = mkVO0Edge m i₂) : i₁ = i₂ := by
  have hc := congrArg Subtype.val h
  have hm : (VRHVertex.var i₁ : VRHVertex n m) ∈ ({.var i₂, .degZero, .obj} : Set _) := by
    change (VRHVertex.var i₁ : VRHVertex n m) ∈ (mkVO0Edge m i₂ : Set _)
    rw [← hc]; simp [mkVO0Edge]
  simpa using hm

private theorem mkVC0Edge_inj {n m : ℕ} {k₁ k₂ : Fin m} {i₁ i₂ : Fin n}
    (h : mkVC0Edge k₁ i₁ = mkVC0Edge k₂ i₂) : k₁ = k₂ ∧ i₁ = i₂ := by
  have hc := congrArg Subtype.val h
  have hv : (VRHVertex.var i₁ : VRHVertex n m) ∈ ({.var i₂, .degZero, .constraint k₂} : Set _) := by
    change (VRHVertex.var i₁ : VRHVertex n m) ∈ (mkVC0Edge k₂ i₂ : Set _)
    rw [← hc]; simp [mkVC0Edge]
  have hk : (VRHVertex.constraint k₁ : VRHVertex n m) ∈
      ({.var i₂, .degZero, .constraint k₂} : Set _) := by
    change (VRHVertex.constraint k₁ : VRHVertex n m) ∈ (mkVC0Edge k₂ i₂ : Set _)
    rw [← hc]; simp [mkVC0Edge]
  exact ⟨by simpa using hk, by simpa using hv⟩

private theorem edgeFamTag_spec {n m K : ℕ} (I : QPInstance n m) (ws : VRHWorkspace n m K)
    (scr : VRHScratch n m) :
    let H₀ := fullVarRelHypergraph n m
    (∀ i, edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .degZero, .obj}).sum) = 0) ∧
    (∀ i, edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .degTwo, .obj}).sum) = 1) ∧
    (∀ i j, i ≠ j → edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .var j, .obj}).sum) = 2) ∧
    (∀ k i, edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .degZero, .constraint k}).sum) =
      3) ∧
    (∀ e : E(H₀),
      let t := edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum)
      (t = 0 → ∃ i, e = mkVO0Edge m i) ∧ (t = 1 → ∃ i, e = mkVO2Edge m i) ∧
      (t = 2 → ∃ i j, i ≠ j ∧ (e : Set (VRHVertex n m)) = {.var i, .var j, .obj}) ∧
      (t = 3 → ∃ k i, e = mkVC0Edge k i)) := by
  intro H₀
  have hslot : ∀ a b c : VRHVertex n m,
      vrhSlotRole (vrhVertexCode I ws scr a + vrhVertexCode I ws scr b +
        vrhVertexCode I ws scr c) =
      Pi.single (vrhRole a) 1 + Pi.single (vrhRole b) 1 + Pi.single (vrhRole c) 1 :=
    fun a b c ↦ by
      rw [vrhSlotRole_add3]
      cases a <;> cases b <;> cases c <;> simp
  have h0 : ∀ i, edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .degZero, .obj}).sum) = 0 :=
    fun i ↦ by
      rw [sum_vertexNbr_triple (mkVO0Edge m i).2 (by simp) (by simp) (by simp)]
      simp only [edgeFamTag, hslot, vrhRole_var, vrhRole_degZero, vrhRole_obj,
        Pi.add_apply]; norm_num
  have h1 : ∀ i, edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .degTwo, .obj}).sum) = 1 :=
    fun i ↦ by
      rw [sum_vertexNbr_triple (mkVO2Edge m i).2 (by simp) (by simp) (by simp)]
      simp only [edgeFamTag, hslot, vrhRole_var, vrhRole_degTwo, vrhRole_obj,
        Pi.add_apply]; norm_num
  have h2 : ∀ i j (hij : i ≠ j), edgeFamTag
      ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) {.var i, .var j, .obj}).sum) = 2 :=
    fun i j hij ↦ by
      have he : ({.var i, .var j, .obj} : Set (VRHVertex n m)) ∈ E(H₀) :=
        mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
      rw [sum_vertexNbr_triple he (by simpa using hij) (by simp) (by simp)]
      simp only [edgeFamTag, hslot, vrhRole_var, vrhRole_obj, Pi.add_apply]; norm_num
  have h3 : ∀ k i, edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr)
      {.var i, .degZero, .constraint k}).sum) = 3 := fun k i ↦ by
    rw [sum_vertexNbr_triple (mkVC0Edge k i).2 (by simp) (by simp) (by simp)]
    simp only [edgeFamTag, hslot, vrhRole_var, vrhRole_degZero, vrhRole_constraint,
      Pi.add_apply]; norm_num
  have h4 : ∀ k i, edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr)
      {.var i, .degTwo, .constraint k}).sum) = 4 := fun k i ↦ by
    have he : ({.var i, .degTwo, .constraint k} : Set (VRHVertex n m)) ∈ E(H₀) :=
      mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inr (Or.inl (Or.inr ⟨k, i, rfl⟩)))
    rw [sum_vertexNbr_triple he (by simp) (by simp) (by simp)]
    simp only [edgeFamTag, hslot, vrhRole_var, vrhRole_degTwo, vrhRole_constraint,
      Pi.add_apply]; norm_num
  have h5 : ∀ k i j (hij : i ≠ j), edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr)
      {.var i, .var j, .constraint k}).sum) = 4 := fun k i j hij ↦ by
    have he : ({.var i, .var j, .constraint k} : Set (VRHVertex n m)) ∈ E(H₀) :=
      mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr ⟨k, i, j, hij, rfl⟩))
    rw [sum_vertexNbr_triple he (by simpa using hij) (by simp) (by simp)]
    simp only [edgeFamTag, hslot, vrhRole_var, vrhRole_constraint, Pi.add_apply]; norm_num
  refine ⟨h0, h1, h2, h3, fun e ↦ ?_⟩
  have he := e.2; rw [mem_fullVarRelHypergraph_edgeSet_iff] at he
  rcases he with ((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, j, hij, h⟩) |
      ((⟨k, i, h⟩ | ⟨k, i, h⟩) | ⟨k, i, j, hij, h⟩)
  · have ht : edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum) = 0 :=
      h ▸ h0 i
    exact ⟨fun _ ↦ ⟨i, Subtype.ext h⟩, by simp [ht], by simp [ht], by simp [ht]⟩
  · have ht : edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum) = 1 :=
      h ▸ h1 i
    exact ⟨by simp [ht], fun _ ↦ ⟨i, Subtype.ext h⟩, by simp [ht], by simp [ht]⟩
  · have ht : edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum) = 2 :=
      h ▸ h2 i j hij
    exact ⟨by simp [ht], by simp [ht], fun _ ↦ ⟨i, j, hij, h⟩, by simp [ht]⟩
  · have ht : edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum) = 3 :=
      h ▸ h3 k i
    exact ⟨by simp [ht], by simp [ht], by simp [ht], fun _ ↦ ⟨k, i, Subtype.ext h⟩⟩
  · have ht : edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum) = 4 :=
      h ▸ h4 k i
    exact ⟨by simp [ht], by simp [ht], by simp [ht], by simp [ht]⟩
  · have ht : edgeFamTag ((vertexNbrMultiset H₀ (vrhVertexCode I ws scr) (e : Set _)).sum) = 4 :=
      h ▸ h5 k i j hij
    exact ⟨by simp [ht], by simp [ht], by simp [ht], by simp [ht]⟩

private def SimRaw {n m K : ℕ} (P : QPInstance n m → Prop)
    (step : QPInstance n m → VRHWorkspace n m K × VRHScratch n m →
      VRHWorkspace n m K × VRHScratch n m) : Prop :=
  ∃ layers : List (UniEGNNLayer (Fin (vrhHiddenDim n m K) → ℝ)),
    (∀ L ∈ layers, L.IsSumMean) ∧
    ∀ (I : QPInstance n m), P I → ∀ (ws : VRHWorkspace n m K) (scr : VRHScratch n m)
      (hE : E(fullVarRelHypergraph n m) → Fin (vrhHiddenDim n m K) → ℝ), VRHEdgeValid I hE →
      let st' := layers.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st)
        (vrhVertexCode I ws scr, hE)
      st'.1 = vrhVertexCode I (step I (ws, scr)).1 (step I (ws, scr)).2 ∧ VRHEdgeValid I st'.2

private theorem SimRaw.toVRHSimulates {n m K : ℕ} {P : QPInstance n m → Prop}
    {step : QPInstance n m → VRHWorkspace n m K → VRHWorkspace n m K}
    {raw : QPInstance n m → VRHWorkspace n m K × VRHScratch n m →
      VRHWorkspace n m K × VRHScratch n m}
    (h : SimRaw P raw) (heq : ∀ I ws, raw I (ws, 0) = (step I ws, 0)) : VRHSimulates P step := by
  obtain ⟨ls, hSM, hEv⟩ := h
  rw [vrhSimulates_iff]; refine ⟨ls, hSM, fun I hP ws hE hv ↦ ?_⟩
  have hr := hEv I hP ws 0 hE hv
  rw [heq I ws] at hr; simpa only [vrhEmbedVertex_def] using hr

private theorem SimRaw.append {n m K : ℕ} {P : QPInstance n m → Prop}
    {r₁ r₂ : QPInstance n m → VRHWorkspace n m K × VRHScratch n m →
      VRHWorkspace n m K × VRHScratch n m}
    (h₁ : SimRaw P r₁) (h₂ : SimRaw P r₂) : SimRaw P (fun I x ↦ r₂ I (r₁ I x)) := by
  obtain ⟨L₁, hSM₁, hEv₁⟩ := h₁; obtain ⟨L₂, hSM₂, hEv₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun L hL ↦ (List.mem_append.mp hL).elim (hSM₁ L) (hSM₂ L),
    fun I hP ws scr hE hv ↦ ?_⟩
  obtain ⟨hv₁, he₁⟩ := hEv₁ I hP ws scr hE hv
  dsimp only; rw [List.foldl_append]
  have hp : L₁.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st)
      (vrhVertexCode I ws scr, hE) =
      (vrhVertexCode I (r₁ I (ws, scr)).1 (r₁ I (ws, scr)).2,
        (L₁.foldl (fun st L ↦ L.eval (fullVarRelHypergraph n m) st)
          (vrhVertexCode I ws scr, hE)).2) := Prod.ext hv₁ rfl
  rw [hp]; exact hEv₂ I hP (r₁ I (ws, scr)).1 (r₁ I (ws, scr)).2 _ he₁

private noncomputable def vo0Inc {n m : ℕ} (p : Fin n → VRHScratch n m) :
    VRHVertex n m → VRHScratch n m
  | .var i => p i | .degZero => ∑ i, p i | .obj => ∑ i, p i | _ => 0

private noncomputable def vc0Inc {n m : ℕ} (p : Fin m → Fin n → VRHScratch n m) :
    VRHVertex n m → VRHScratch n m
  | .var i => ∑ k, p k i | .degZero => ∑ k, ∑ i, p k i | .constraint k => ∑ i, p k i | _ => 0

private theorem simRaw_vo0 {n m K : ℕ} [NeZero n] [NeZero m]
    (msg : ℝ → (Fin K → ℝ) → VRHScratch n m → (Fin K → ℝ) → VRHScratch n m)
    (upd : Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m →
      Fin (vrhHiddenDim n m K) → ℝ)
    (next : QPInstance n m → VRHWorkspace n m K × VRHScratch n m →
      VRHWorkspace n m K × VRHScratch n m)
    (hupd : ∀ I ws scr v, upd (vrhRole v) (vrhVertexCode I ws scr v)
      (vo0Inc (fun i ↦ msg (I.c i) (ws.varReg i) scr ws.objReg) v) =
        vrhVertexCode I (next I (ws, scr)).1 (next I (ws, scr)).2 v) :
    SimRaw (fun _ ↦ True) next := by
  let L := mkVRHLayer (fun w s ↦ if edgeFamTag s = 0 then
    msg w (vrhSlotVar s) (vrhSlotScr s) (vrhSlotObj s) else 0) upd
  refine ⟨[L], fun M hM ↦ by
    rw [List.mem_singleton.mp hM]; exact isSumMean_uniEGNNSumMeanLayer _ _,
    fun I _ ws scr hE hEv ↦ ?_⟩
  obtain ⟨hE', hV'⟩ := eval_mkVRHLayer _ upd I ws scr hEv
  obtain ⟨ht0, _, _, _, hinv⟩ := edgeFamTag_spec I ws scr
  let fE : E(fullVarRelHypergraph n m) → VRHScratch n m := fun e ↦
    let s := (vertexNbrMultiset (fullVarRelHypergraph n m) (vrhVertexCode I ws scr) (e : Set _)).sum
    if edgeFamTag s = 0 then
      msg (vrhEdgeWeight I.toQCQP (e : Set _)) (vrhSlotVar s) (vrhSlotScr s) (vrhSlotObj s)
    else 0
  have hfE : ∀ i : Fin n, fE (mkVO0Edge m i) = msg (I.c i) (ws.varReg i) scr ws.objReg :=
    fun i ↦ by
      dsimp only [fE]
      rw [show (mkVO0Edge m i : Set (VRHVertex n m)) = {.var i, .degZero, .obj} from rfl,
        ite_eq_left_iff.mpr fun hn ↦ absurd (ht0 i) hn,
        sum_vertexNbr_triple (mkVO0Edge m i).2 (by simp) (by simp) (by simp)]
      obtain ⟨hv, _, ho, hs⟩ := vrhSlotAdd3 (vrhVertexCode I ws scr (.var i))
        (vrhVertexCode I ws scr .degZero) (vrhVertexCode I ws scr .obj)
      rw [hv, ho, hs]; simp
  have hsupp : ∀ e, fE e ≠ 0 → ∃ i, mkVO0Edge m i = e := fun e hne ↦ by
    have hne0 : edgeFamTag ((vertexNbrMultiset (fullVarRelHypergraph n m)
        (vrhVertexCode I ws scr) (e : Set _)).sum) = 0 :=
      by_contra fun h0 ↦ hne (by dsimp only [fE]; simp [h0])
    obtain ⟨i, rfl⟩ := (hinv e).1 hne0
    exact ⟨i, rfl⟩
  dsimp only [List.foldl_cons, List.foldl_nil]; refine ⟨funext fun v ↦ ?_, hE'⟩
  rw [hV' v, ← hupd I ws scr v]; congr 1
  cases v with
  | var i =>
    rw [sum_edgeNbr_support {i} (mkVO0Edge m) fE (.var i) (by simp [mkVO0Edge]) (by simp)
      (fun e hv hne ↦ by
        obtain ⟨j, rfl⟩ := hsupp e hne
        exact ⟨j, by simp [show i = j by simpa [mkVO0Edge] using hv], rfl⟩),
      Finset.sum_singleton, hfE]; rfl
  | degZero =>
    rw [sum_edgeNbr_support Finset.univ (mkVO0Edge m) fE .degZero (by simp [mkVO0Edge])
      (fun _ _ _ _ h ↦ mkVO0Edge_inj h)
      (fun e _ hne ↦ by obtain ⟨j, rfl⟩ := hsupp e hne; exact ⟨j, Finset.mem_univ j, rfl⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ hfE i
  | degTwo =>
    simpa [vo0Inc] using sum_edgeNbr_support (∅ : Finset (Fin n)) (mkVO0Edge m) fE .degTwo
      (by simp) (by simp) (fun e hv hne ↦ by
        obtain ⟨j, rfl⟩ := hsupp e hne; simp [mkVO0Edge] at hv)
  | constraint k =>
    simpa [vo0Inc] using sum_edgeNbr_support (∅ : Finset (Fin n)) (mkVO0Edge m) fE (.constraint k)
      (by simp) (by simp) (fun e hv hne ↦ by
        obtain ⟨j, rfl⟩ := hsupp e hne; simp [mkVO0Edge] at hv)
  | obj =>
    rw [sum_edgeNbr_support Finset.univ (mkVO0Edge m) fE .obj (by simp [mkVO0Edge])
      (fun _ _ _ _ h ↦ mkVO0Edge_inj h)
      (fun e _ hne ↦ by obtain ⟨j, rfl⟩ := hsupp e hne; exact ⟨j, Finset.mem_univ j, rfl⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ hfE i

private theorem simRaw_vc0 {n m K : ℕ} [NeZero n] [NeZero m]
    (msg : ℝ → (Fin K → ℝ) → VRHScratch n m → (Fin K → ℝ) → VRHScratch n m)
    (upd : Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m →
      Fin (vrhHiddenDim n m K) → ℝ)
    (next : QPInstance n m → VRHWorkspace n m K × VRHScratch n m →
      VRHWorkspace n m K × VRHScratch n m)
    (hupd : ∀ I ws scr v, upd (vrhRole v) (vrhVertexCode I ws scr v)
      (vc0Inc (fun k i ↦ msg (-I.A k i) (ws.varReg i) scr (ws.conReg k)) v) =
        vrhVertexCode I (next I (ws, scr)).1 (next I (ws, scr)).2 v) :
    SimRaw (fun _ ↦ True) next := by
  let L := mkVRHLayer (fun w s ↦ if edgeFamTag s = 3 then
    msg w (vrhSlotVar s) (vrhSlotScr s) (vrhSlotCon s) else 0) upd
  refine ⟨[L], fun M hM ↦ by
    rw [List.mem_singleton.mp hM]; exact isSumMean_uniEGNNSumMeanLayer _ _,
    fun I _ ws scr hE hEv ↦ ?_⟩
  obtain ⟨hE', hV'⟩ := eval_mkVRHLayer _ upd I ws scr hEv
  obtain ⟨_, _, _, ht3, hinv⟩ := edgeFamTag_spec I ws scr
  let fE : E(fullVarRelHypergraph n m) → VRHScratch n m := fun e ↦
    let s := (vertexNbrMultiset (fullVarRelHypergraph n m) (vrhVertexCode I ws scr) (e : Set _)).sum
    if edgeFamTag s = 3 then
      msg (vrhEdgeWeight I.toQCQP (e : Set _)) (vrhSlotVar s) (vrhSlotScr s) (vrhSlotCon s)
    else 0
  have hfE : ∀ k i, fE (mkVC0Edge k i) = msg (-I.A k i) (ws.varReg i) scr (ws.conReg k) :=
    fun k i ↦ by
      dsimp only [fE]
      rw [show (mkVC0Edge k i : Set (VRHVertex n m)) = {.var i, .degZero, .constraint k} from rfl,
        ite_eq_left_iff.mpr fun hn ↦ absurd (ht3 k i) hn,
        sum_vertexNbr_triple (mkVC0Edge k i).2 (by simp) (by simp) (by simp)]
      obtain ⟨hv, hc, _, hs⟩ := vrhSlotAdd3 (vrhVertexCode I ws scr (.var i))
        (vrhVertexCode I ws scr .degZero) (vrhVertexCode I ws scr (.constraint k))
      rw [hv, hc, hs]; simp
  have hsupp : ∀ e, fE e ≠ 0 → ∃ k i, mkVC0Edge k i = e := fun e hne ↦ by
    have hne3 : edgeFamTag ((vertexNbrMultiset (fullVarRelHypergraph n m)
        (vrhVertexCode I ws scr) (e : Set _)).sum) = 3 :=
      by_contra fun h0 ↦ hne (by dsimp only [fE]; simp [h0])
    obtain ⟨k, i, rfl⟩ := (hinv e).2.2.2 hne3
    exact ⟨k, i, rfl⟩
  dsimp only [List.foldl_cons, List.foldl_nil]; refine ⟨funext fun v ↦ ?_, hE'⟩
  rw [hV' v, ← hupd I ws scr v]; congr 1
  cases v with
  | var i =>
    rw [sum_edgeNbr_support Finset.univ (fun k ↦ mkVC0Edge k i) fE (.var i) (by simp [mkVC0Edge])
      (fun _ _ _ _ h ↦ (mkVC0Edge_inj h).1) (fun e hv hne ↦ by
        obtain ⟨k, j, rfl⟩ := hsupp e hne
        exact ⟨k, Finset.mem_univ k, by simp [show i = j by simpa [mkVC0Edge] using hv]⟩)]
    exact Finset.sum_congr rfl fun k _ ↦ hfE k i
  | degZero =>
    rw [sum_edgeNbr_support Finset.univ (fun p : Fin m × Fin n ↦ mkVC0Edge p.1 p.2) fE .degZero
      (by simp [mkVC0Edge]) (fun _ _ _ _ h ↦ Prod.ext (mkVC0Edge_inj h).1 (mkVC0Edge_inj h).2)
      (fun e _ hne ↦ by obtain ⟨k, i, rfl⟩ := hsupp e hne; exact ⟨(k, i), Finset.mem_univ _, rfl⟩),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hfE k i
  | degTwo =>
    simpa [vc0Inc] using sum_edgeNbr_support (∅ : Finset (Fin m)) (fun k ↦ mkVC0Edge k 0) fE .degTwo
      (by simp) (by simp) (fun e hv hne ↦ by
        obtain ⟨k, j, rfl⟩ := hsupp e hne; simp [mkVC0Edge] at hv)
  | constraint k =>
    rw [sum_edgeNbr_support Finset.univ (fun i ↦ mkVC0Edge k i) fE (.constraint k)
      (by simp [mkVC0Edge]) (fun _ _ _ _ h ↦ (mkVC0Edge_inj h).2) (fun e hv hne ↦ by
        obtain ⟨k', i, rfl⟩ := hsupp e hne
        exact ⟨i, Finset.mem_univ i, by simp [show k = k' by simpa [mkVC0Edge] using hv]⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ hfE k i
  | obj =>
    simpa [vc0Inc] using sum_edgeNbr_support (∅ : Finset (Fin m)) (fun k ↦ mkVC0Edge k 0) fE .obj
      (by simp) (by simp) (fun e hv hne ↦ by
        obtain ⟨k, j, rfl⟩ := hsupp e hne; simp [mkVC0Edge] at hv)

private def setVarSlot {n m K : ℕ} (dst : Fin K) (val : VRHScratch n m → ℝ) :
    Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m → Fin (vrhHiddenDim n m K) → ℝ :=
  fun r x sc ↦ vrhPack (vrhSlotRole x) (vrhSlotW x)
    (if r = 0 then Function.update (vrhSlotVar x) dst (val sc) else vrhSlotVar x)
    (vrhSlotCon x) (vrhSlotObj x) 0

private def setConSlot {n m K : ℕ} (dst : Fin K) (val : VRHScratch n m → ℝ) :
    Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m → Fin (vrhHiddenDim n m K) → ℝ :=
  fun r x sc ↦ vrhPack (vrhSlotRole x) (vrhSlotW x) (vrhSlotVar x)
    (if r = 3 then Function.update (vrhSlotCon x) dst (val sc) else vrhSlotCon x) (vrhSlotObj x) 0

private def setObjSlot {n m K : ℕ} (dst : Fin K) (val : VRHScratch n m → ℝ) :
    Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m → Fin (vrhHiddenDim n m K) → ℝ :=
  fun r x sc ↦ vrhPack (vrhSlotRole x) (vrhSlotW x) (vrhSlotVar x) (vrhSlotCon x)
    (if r = 4 then Function.update (vrhSlotObj x) dst (val sc) else vrhSlotObj x) 0

private def setDegZeroScr {n m K : ℕ} :
    Fin 5 → (Fin (vrhHiddenDim n m K) → ℝ) → VRHScratch n m → Fin (vrhHiddenDim n m K) → ℝ :=
  fun r x sc ↦ vrhPack (vrhSlotRole x) (vrhSlotW x) (vrhSlotVar x) (vrhSlotCon x) (vrhSlotObj x)
    (if r = 1 then sc else 0)

private theorem sum_fin_inv_smul {n : ℕ} [NeZero n] {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (x : G) : (∑ _ : Fin n, ((n : ℝ)⁻¹) • x) = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- Local node update applying `fVar`, `fCon (I.b k)`, and `fObj` pointwise in 1 `SUM`+`MEAN`
step. -/
theorem vrhSimulates_local (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (fVar : (Fin K → ℝ) → Fin K → ℝ) (fCon : ℝ → (Fin K → ℝ) → Fin K → ℝ)
    (fObj : (Fin K → ℝ) → Fin K → ℝ) :
    VRHSimulates (fun _ ↦ True) (fun I (ws : VRHWorkspace n m K) ↦
      ⟨fun i ↦ fVar (ws.varReg i), fun k ↦ fCon (I.b k) (ws.conReg k), fObj ws.objReg⟩) := by
  refine (simRaw_vo0 (fun _ _ _ _ ↦ 0) (fun r x _ ↦ vrhPack (vrhSlotRole x) (vrhSlotW x)
      (if r = 0 then fVar (vrhSlotVar x) else vrhSlotVar x)
      (if r = 3 then fCon (-vrhSlotW x) (vrhSlotCon x) else vrhSlotCon x)
      (if r = 4 then fObj (vrhSlotObj x) else vrhSlotObj x) 0)
    (fun I x ↦ (⟨fun i ↦ fVar (x.1.varReg i), fun k ↦ fCon (I.b k) (x.1.conReg k),
      fObj x.1.objReg⟩, 0)) fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v <;> simp

/-- `SUM`+`MEAN` primitive computing `I.A *ᵥ (fun i ↦ ws.varReg i src)` into constraint slot
`dst`. -/
theorem vrhSimulates_mulVecA (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m] (src dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun I (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, fun k ↦ Function.update (ws.conReg k) dst ((I.A *ᵥ fun i ↦ ws.varReg i src) k),
        ws.objReg⟩) := by
  refine (simRaw_vc0 (fun w vr _ _ ↦ Pi.single vrhSIdx0 (-w * vr src))
    (setConSlot dst fun u ↦ u vrhSIdx0)
    (fun I x ↦ (⟨x.1.varReg, fun k ↦ Function.update (x.1.conReg k) dst
      ((I.A *ᵥ fun i ↦ x.1.varReg i src) k), x.1.objReg⟩, 0))
    fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v <;> simp [setConSlot, vc0Inc, mulVec, dotProduct]

/-- `SUM`+`MEAN` primitive computing `I.Aᵀ *ᵥ (fun k ↦ ws.conReg k src)` into variable slot
`dst`. -/
theorem vrhSimulates_mulVecAT (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m] (src dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun I (ws : VRHWorkspace n m K) ↦
      ⟨fun i ↦ Function.update (ws.varReg i) dst ((I.Aᵀ *ᵥ fun k ↦ ws.conReg k src) i),
        ws.conReg, ws.objReg⟩) := by
  refine (simRaw_vc0 (fun w _ _ cr ↦ Pi.single vrhSIdx0 (-w * cr src))
    (setVarSlot dst fun u ↦ u vrhSIdx0)
    (fun I x ↦ (⟨fun i ↦ Function.update (x.1.varReg i) dst
      ((I.Aᵀ *ᵥ fun k ↦ x.1.conReg k src) i), x.1.conReg, x.1.objReg⟩, 0))
    fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v <;> simp [setVarSlot, vc0Inc, mulVec, dotProduct]

/-- `SUM`+`MEAN` primitive loading linear objective coefficient `I.c i` into variable slot `dst`. -/
theorem vrhSimulates_vecC (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m] (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun I (ws : VRHWorkspace n m K) ↦
      ⟨fun i ↦ Function.update (ws.varReg i) dst (I.c i), ws.conReg, ws.objReg⟩) := by
  refine (simRaw_vo0 (fun w _ _ _ ↦ Pi.single vrhSIdx0 w) (setVarSlot dst fun u ↦ u vrhSIdx0)
    (fun I x ↦ (⟨fun i ↦ Function.update (x.1.varReg i) dst (I.c i), x.1.conReg, x.1.objReg⟩, 0))
    fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v <;> simp [setVarSlot, vo0Inc]

/-- `SUM`+`MEAN` primitive computing `I.Q *ᵥ (fun j ↦ ws.varReg j src)` into variable slot `dst`
whenever `I.Q.IsSymm`. -/
theorem vrhSimulates_mulVecQ (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m] (src dst : Fin K) :
    VRHSimulates (fun I ↦ I.Q.IsSymm) (fun I (ws : VRHWorkspace n m K) ↦
      ⟨fun i ↦ Function.update (ws.varReg i) dst ((I.Q *ᵥ fun j ↦ ws.varReg j src) i),
        ws.conReg, ws.objReg⟩) := by
  let L := mkVRHLayer (n := n) (m := m) (K := K)
    (fun w s ↦
      if edgeFamTag s = 1 then Pi.single vrhSIdx0 (2 * w * vrhSlotVar s src)
      else if edgeFamTag s = 2 then
        Pi.single vrhSIdx1 (w * vrhSlotVar s src) + Pi.single vrhSIdx2 w
      else 0)
    (fun r x sc ↦ vrhPack (vrhSlotRole x) (vrhSlotW x)
      (if r = 0 then
        Function.update (vrhSlotVar x) dst
          (sc vrhSIdx0 + sc vrhSIdx1 - vrhSlotVar x src * sc vrhSIdx2)
      else vrhSlotVar x) (vrhSlotCon x) (vrhSlotObj x) 0)
  rw [vrhSimulates_iff]
  refine ⟨[L], fun M hM ↦ by rw [List.mem_singleton.mp hM]; exact isSumMean_uniEGNNSumMeanLayer _ _,
    fun I hQ ws hE hEv ↦ ?_⟩
  obtain ⟨hE', hV'⟩ := eval_mkVRHLayer _ _ I ws 0 hEv
  obtain ⟨_, ht1, ht2, _, hinv⟩ := edgeFamTag_spec I ws 0
  dsimp only [List.foldl_cons, List.foldl_nil]; rw [vrhEmbedVertex_def, vrhEmbedVertex_def]
  refine ⟨funext fun v ↦ ?_, hE'⟩
  rw [hV' v]
  cases v with
  | degZero | degTwo | constraint _ | obj => simp
  | var i =>
    simp only [vrhRole_var, vrhVertexCode_var, ↓reduceIte, vrhSlotRole_vrhPack, vrhSlotW_vrhPack,
      vrhSlotVar_vrhPack, vrhSlotCon_vrhPack, vrhSlotObj_vrhPack]; congr 2
    let fA : E(fullVarRelHypergraph n m) → VRHScratch n m := fun e ↦
      let s := (vertexNbrMultiset (fullVarRelHypergraph n m) (vrhVertexCode I ws 0) (e : Set _)).sum
      if edgeFamTag s = 1 then
        Pi.single vrhSIdx0 (2 * vrhEdgeWeight I.toQCQP (e : Set _) * vrhSlotVar s src) else 0
    let fB : E(fullVarRelHypergraph n m) → VRHScratch n m := fun e ↦
      let s := (vertexNbrMultiset (fullVarRelHypergraph n m) (vrhVertexCode I ws 0) (e : Set _)).sum
      if edgeFamTag s = 2 then
        Pi.single vrhSIdx1 (vrhEdgeWeight I.toQCQP (e : Set _) * vrhSlotVar s src) +
          Pi.single vrhSIdx2 (vrhEdgeWeight I.toQCQP (e : Set _)) else 0
    have hsp : ∀ e : E(fullVarRelHypergraph n m),
        (let s := (vertexNbrMultiset (fullVarRelHypergraph n m)
          (vrhVertexCode I ws 0) (e : Set _)).sum
         if edgeFamTag s = 1 then
           Pi.single vrhSIdx0 (2 * vrhEdgeWeight I.toQCQP (e : Set _) * vrhSlotVar s src)
         else if edgeFamTag s = 2 then
           Pi.single vrhSIdx1 (vrhEdgeWeight I.toQCQP (e : Set _) * vrhSlotVar s src) +
           Pi.single vrhSIdx2 (vrhEdgeWeight I.toQCQP (e : Set _)) else 0) =
          fA e + fB e := fun e ↦ by
      dsimp only [fA, fB]
      by_cases h1 : edgeFamTag
          ((vertexNbrMultiset (fullVarRelHypergraph n m)
            (vrhVertexCode I ws 0) (e : Set _)).sum) = 1
      · simp [h1]
      · simp [h1]
    have hms_add :
        (edgeNbrMultiset (fullVarRelHypergraph n m) (fun e ↦ fA e + fB e) (.var i)).sum =
        (edgeNbrMultiset (fullVarRelHypergraph n m) fA (.var i)).sum +
          (edgeNbrMultiset (fullVarRelHypergraph n m) fB (.var i)).sum := by
      rw [edgeNbrMultiset_def, edgeNbrMultiset_def, edgeNbrMultiset_def,
        ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum,
        ← Finset.sum_eq_multiset_sum, Finset.sum_add_distrib]
    have hsum_sp : (edgeNbrMultiset (fullVarRelHypergraph n m)
        (fun e ↦
          if edgeFamTag (vertexNbrMultiset (fullVarRelHypergraph n m)
              (vrhVertexCode I ws 0) (e : Set _)).sum = 1 then
            Pi.single vrhSIdx0 (2 * vrhEdgeWeight I.toQCQP (e : Set _) *
              vrhSlotVar (vertexNbrMultiset (fullVarRelHypergraph n m)
                (vrhVertexCode I ws 0) (e : Set _)).sum src)
          else if edgeFamTag (vertexNbrMultiset (fullVarRelHypergraph n m)
              (vrhVertexCode I ws 0) (e : Set _)).sum = 2 then
            Pi.single vrhSIdx1 (vrhEdgeWeight I.toQCQP (e : Set _) *
              vrhSlotVar (vertexNbrMultiset (fullVarRelHypergraph n m)
                (vrhVertexCode I ws 0) (e : Set _)).sum src) +
            Pi.single vrhSIdx2 (vrhEdgeWeight I.toQCQP (e : Set _)) else 0)
        (.var i)).sum =
        (edgeNbrMultiset (fullVarRelHypergraph n m) fA (.var i)).sum +
          (edgeNbrMultiset (fullVarRelHypergraph n m) fB (.var i)).sum := by
      rw [← hms_add]; exact congrArg (fun g ↦ (edgeNbrMultiset _ g (.var i)).sum) (funext hsp)
    have hSumA : (edgeNbrMultiset (fullVarRelHypergraph n m) fA (.var i)).sum =
        Pi.single vrhSIdx0 (I.Q i i * ws.varReg i src) := by
      rw [sum_edgeNbr_support {i} (mkVO2Edge m) fA (.var i) (by simp [mkVO2Edge]) (by simp)
        (fun e hv hne ↦ by
          have hne1 : edgeFamTag ((vertexNbrMultiset (fullVarRelHypergraph n m)
              (vrhVertexCode I ws 0) (e : Set _)).sum) = 1 :=
            by_contra fun h0 ↦ hne (by dsimp only [fA]; simp [h0])
          obtain ⟨j, rfl⟩ := (hinv e).2.1 hne1
          exact ⟨j, by simp [show i = j by simpa [mkVO2Edge] using hv], rfl⟩),
        Finset.sum_singleton]
      dsimp only [fA]
      rw [show (mkVO2Edge m i : Set (VRHVertex n m)) = {.var i, .degTwo, .obj} from rfl,
        ite_eq_left_iff.mpr fun hn ↦ absurd (ht1 i) hn,
        sum_vertexNbr_triple (mkVO2Edge m i).2 (by simp) (by simp) (by simp)]
      obtain ⟨hv, _, _, _⟩ := vrhSlotAdd3 (vrhVertexCode I ws 0 (.var i))
        (vrhVertexCode I ws 0 .degTwo) (vrhVertexCode I ws 0 .obj)
      rw [hv]; simp
    let mkVOB : Fin n → E(fullVarRelHypergraph n m) := fun j ↦
      if hij : i ≠ j then ⟨{.var i, .var j, .obj},
        mem_fullVarRelHypergraph_edgeSet_iff.mpr (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))⟩
      else mkVO0Edge m i
    have hSumB : (edgeNbrMultiset (fullVarRelHypergraph n m) fB (.var i)).sum =
        ∑ j ∈ Finset.univ.erase i,
          (Pi.single vrhSIdx1 (I.Q i j * (ws.varReg i src + ws.varReg j src)) +
            Pi.single vrhSIdx2 (I.Q i j)) := by
      rw [sum_edgeNbr_support (Finset.univ.erase i) mkVOB fB (.var i)
        (fun j hj ↦ by simp [mkVOB, (Finset.mem_erase.mp hj).1.symm])
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_erase.mp hj₁).1.symm; have h2 := (Finset.mem_erase.mp hj₂).1.symm
          have hm : (VRHVertex.var j₁ : VRHVertex n m) ∈ ({.var i, .var j₂, .obj} : Set _) := by
            have hc := congrArg Subtype.val h; dsimp only [mkVOB] at hc
            split_ifs at hc; dsimp only at hc
            change (VRHVertex.var j₁ : VRHVertex n m) ∈
                ({VRHVertex.var i, VRHVertex.var j₂, VRHVertex.obj} : Set (VRHVertex n m))
            rw [← hc]; simp
          rcases hm with h' | h' | h'
          · exact absurd (VRHVertex.var.inj h').symm h1
          · exact VRHVertex.var.inj h'
          · cases h') (fun e hv hne ↦ by
          have hne2 : edgeFamTag ((vertexNbrMultiset (fullVarRelHypergraph n m)
              (vrhVertexCode I ws 0) (e : Set _)).sum) = 2 :=
            by_contra fun h0 ↦ hne (by dsimp only [fB]; simp [h0])
          obtain ⟨a, b, hab, heq⟩ := (hinv e).2.2.1 hne2
          rw [heq] at hv; rcases hv with hia | hib | hio
          · cases hia; exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩,
              Subtype.ext (by simp [mkVOB, hab, heq])⟩
          · cases hib; exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩,
              Subtype.ext (by
                dsimp only [mkVOB]; split_ifs with ha
                · rw [heq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                · exact absurd hab.symm ha)⟩
          · cases hio)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hmk : (mkVOB j : Set (VRHVertex n m)) = {.var i, .var j, .obj} := by simp [mkVOB, hij]
      dsimp only [fB]; rw [hmk, ite_eq_left_iff.mpr fun hn ↦ absurd (ht2 i j hij) hn]
      rw [sum_vertexNbr_triple (hmk ▸ (mkVOB j).2) (by simpa using hij) (by simp) (by simp)]
      obtain ⟨hv, _, _, _⟩ := vrhSlotAdd3 (vrhVertexCode I ws 0 (.var i))
        (vrhVertexCode I ws 0 (.var j)) (vrhVertexCode I ws 0 .obj)
      rw [hv]; simp only [vrhEdgeWeight_vo_bilinear I.toQCQP hij, QPInstance.toQCQP_Q0,
        Matrix.smul_apply, smul_eq_mul, vrhVertexCode_var, vrhVertexCode_obj, vrhSlotVar_vrhPack,
        Pi.add_apply, Pi.zero_apply, add_zero]
      rw [show (1 / 2 : ℝ) * I.Q i j + 1 / 2 * I.Q j i = I.Q i j by linarith [hQ.apply j i]]
    rw [hsum_sp, hSumA, hSumB]
    have hc01 : (vrhSIdx0 : Fin (2 * max n m + 3)) ≠ vrhSIdx1 := vrhSIdx_ne.1
    have hc02 : (vrhSIdx0 : Fin (2 * max n m + 3)) ≠ vrhSIdx2 := vrhSIdx_ne.2.1
    have hc12 : (vrhSIdx1 : Fin (2 * max n m + 3)) ≠ vrhSIdx2 := vrhSIdx_ne.2.2
    simp only [Finset.sum_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hc01, Pi.single_eq_of_ne hc02, Pi.single_eq_of_ne hc01.symm,
      Pi.single_eq_of_ne hc12, Pi.single_eq_of_ne hc02.symm, Pi.single_eq_of_ne hc12.symm,
      add_zero, zero_add, Finset.sum_const_zero]
    rw [add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j _ ↦ show I.Q i j * (ws.varReg i src + ws.varReg j src) -
        ws.varReg i src * I.Q i j = I.Q i j * ws.varReg j src by ring,
      Finset.add_sum_erase Finset.univ (fun j ↦ I.Q i j * ws.varReg j src) (Finset.mem_univ i)]
    simp [mulVec, dotProduct]

/-- `SUM`+`MEAN` primitive summing `f (ws.varReg i)` across all variables into `.obj` slot `dst`. -/
theorem vrhSimulates_varSum (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (f : (Fin K → ℝ) → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, ws.conReg, Function.update ws.objReg dst (∑ i : Fin n, f (ws.varReg i))⟩) := by
  refine (simRaw_vo0 (fun _ vr _ _ ↦ Pi.single vrhSIdx0 (f vr))
    (setObjSlot dst fun u ↦ u vrhSIdx0) (fun _ x ↦ (⟨x.1.varReg, x.1.conReg,
      Function.update x.1.objReg dst (∑ i : Fin n, f (x.1.varReg i))⟩, 0))
    fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v <;> simp [setObjSlot, vo0Inc]

/-- `SUM`+`MEAN` primitive computing `min_i f (ws.varReg i)` via power sums into `.obj` slot
`dst`. -/
theorem vrhSimulates_varMin (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (f : (Fin K → ℝ) → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, ws.conReg,
        Function.update ws.objReg dst
          (Finset.univ.inf' Finset.univ_nonempty fun i ↦ f (ws.varReg i))⟩) := by
  refine (simRaw_vo0 (fun _ vr _ _ j ↦ if (j : ℕ) < 2 * n + 1 then (f vr) ^ (j : ℕ) else 0)
    (setObjSlot dst fun u ↦ decodeMultisetInf n fun k ↦ u ⟨k.1, by omega⟩)
    (fun _ x ↦ (⟨x.1.varReg, x.1.conReg, Function.update x.1.objReg dst
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ f (x.1.varReg i))⟩, 0))
    fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v with
  | var _ | degZero | degTwo | constraint _ => simp [setObjSlot]
  | obj =>
    simp only [setObjSlot, vrhRole_obj, vrhVertexCode_obj, ↓reduceIte, vo0Inc,
      vrhSlotRole_vrhPack, vrhSlotW_vrhPack, vrhSlotVar_vrhPack, vrhSlotCon_vrhPack,
      vrhSlotObj_vrhPack]
    have hpow : (fun k : Fin (2 * n + 1) ↦ (∑ i : Fin n, fun j : Fin (2 * max n m + 3) ↦
        if (j : ℕ) < 2 * n + 1 then (f (ws.varReg i)) ^ (j : ℕ) else 0) ⟨k.1, by omega⟩) =
        fun k : Fin (2 * n + 1) ↦ ∑ i ∈ Finset.univ, (f (ws.varReg i)) ^ (k : ℕ) := by
      ext k; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [k.2]
    congr 2; rw [hpow, decodeMultisetInf_pow_sum Finset.univ Finset.univ_nonempty (by simp)]

/-- `SUM`+`MEAN` broadcast copying `f ws.objReg` from `.obj` into slot `dst` of every `.var i`. -/
theorem vrhSimulates_broadcastVar (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (f : (Fin K → ℝ) → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨fun i ↦ Function.update (ws.varReg i) dst (f ws.objReg), ws.conReg, ws.objReg⟩) := by
  refine (simRaw_vo0 (fun _ _ _ or_ ↦ Pi.single vrhSIdx0 (f or_))
    (setVarSlot dst fun u ↦ u vrhSIdx0)
    (fun _ x ↦ (⟨fun i ↦ Function.update (x.1.varReg i) dst (f x.1.objReg),
      x.1.conReg, x.1.objReg⟩, 0)) fun I ws scr v ↦ ?_).toVRHSimulates fun _ _ ↦ rfl
  cases v <;> simp [setVarSlot, vo0Inc]

private theorem vrhSimulates_vc0_to_obj (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (emit : (Fin K → ℝ) → VRHScratch n m) (readout : VRHScratch n m → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, ws.conReg,
        Function.update ws.objReg dst (readout (∑ k : Fin m, emit (ws.conReg k)))⟩) := by
  have s1 := simRaw_vc0 (n := n) (m := m) (K := K) (fun _ _ _ cr ↦ ((n : ℝ)⁻¹) • emit cr)
    setDegZeroScr (fun _ x ↦ (x.1, ∑ k : Fin m, emit (x.1.conReg k))) fun I ws scr v ↦ by
      cases v with
      | degZero =>
        simp only [setDegZeroScr, vrhRole_degZero, vrhVertexCode_degZero, ↓reduceIte, vc0Inc,
          vrhSlotRole_vrhPack, vrhSlotW_vrhPack, vrhSlotVar_vrhPack, vrhSlotCon_vrhPack,
          vrhSlotObj_vrhPack]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ sum_fin_inv_smul (n := n) (emit (ws.conReg k))
      | _ => simp [setDegZeroScr]
  have s2 := simRaw_vo0 (n := n) (m := m) (K := K) (fun _ _ sc _ ↦ ((n : ℝ)⁻¹) • sc)
    (setObjSlot dst readout)
    (fun _ x ↦ (⟨x.1.varReg, x.1.conReg, Function.update x.1.objReg dst (readout x.2)⟩, 0))
    fun I ws scr v ↦ by
      cases v with
      | obj =>
        simp only [setObjSlot, vrhRole_obj, vrhVertexCode_obj, ↓reduceIte, vo0Inc,
          vrhSlotRole_vrhPack, vrhSlotW_vrhPack, vrhSlotVar_vrhPack, vrhSlotCon_vrhPack,
          vrhSlotObj_vrhPack]
        rw [sum_fin_inv_smul (n := n) scr]
      | _ => simp [setObjSlot]
  exact (s1.append s2).toVRHSimulates fun _ _ ↦ rfl

/-- `SUM`+`MEAN` primitive summing `g (ws.conReg k)` across constraints into `.obj` slot `dst`. -/
theorem vrhSimulates_conSum (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (g : (Fin K → ℝ) → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, ws.conReg, Function.update ws.objReg dst (∑ k : Fin m, g (ws.conReg k))⟩) :=
  (vrhSimulates_vc0_to_obj n m (fun cr ↦ Pi.single vrhSIdx0 (g cr)) (fun u ↦ u vrhSIdx0) dst).congr
    fun _ _ ws ↦ by simp

/-- `SUM`+`MEAN` primitive computing `min_k g (ws.conReg k)` via power sums into `.obj` slot
`dst`. -/
theorem vrhSimulates_conMin (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (g : (Fin K → ℝ) → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, ws.conReg,
        Function.update ws.objReg dst
          (Finset.univ.inf' Finset.univ_nonempty fun k ↦ g (ws.conReg k))⟩) := by
  refine (vrhSimulates_vc0_to_obj n m
    (fun cr j ↦ if (j : ℕ) < 2 * m + 1 then (g cr) ^ (j : ℕ) else 0)
    (fun u ↦ decodeMultisetInf m fun r ↦ u ⟨r.1, by omega⟩) dst).congr fun _ _ ws ↦ ?_
  have hpow : (fun r : Fin (2 * m + 1) ↦ (∑ k : Fin m, fun j : Fin (2 * max n m + 3) ↦
      if (j : ℕ) < 2 * m + 1 then (g (ws.conReg k)) ^ (j : ℕ) else 0) ⟨r.1, by omega⟩) =
      fun r : Fin (2 * m + 1) ↦ ∑ k ∈ Finset.univ, (g (ws.conReg k)) ^ (r : ℕ) := by
    ext r; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r.2]
  rw [hpow, decodeMultisetInf_pow_sum Finset.univ Finset.univ_nonempty (by simp)]

/-- `SUM`+`MEAN` broadcast copying `f ws.objReg` from `.obj` into slot `dst` of `.constraint k`. -/
theorem vrhSimulates_broadcastCon (n m : ℕ) {K : ℕ} [NeZero n] [NeZero m]
    (f : (Fin K → ℝ) → ℝ) (dst : Fin K) :
    VRHSimulates (fun _ ↦ True) (fun _ (ws : VRHWorkspace n m K) ↦
      ⟨ws.varReg, fun k ↦ Function.update (ws.conReg k) dst (f ws.objReg), ws.objReg⟩) := by
  have s1 := simRaw_vo0 (n := n) (m := m) (K := K)
    (fun _ _ _ or_ ↦ ((n : ℝ)⁻¹) • (Pi.single vrhSIdx0 (f or_) : VRHScratch n m)) setDegZeroScr
    (fun _ x ↦ (x.1, (Pi.single vrhSIdx0 (f x.1.objReg) : VRHScratch n m))) fun I ws scr v ↦ by
      cases v with
      | degZero =>
        simp only [setDegZeroScr, vrhRole_degZero, vrhVertexCode_degZero, ↓reduceIte, vo0Inc,
          vrhSlotRole_vrhPack, vrhSlotW_vrhPack, vrhSlotVar_vrhPack, vrhSlotCon_vrhPack,
          vrhSlotObj_vrhPack]
        congr 1; exact sum_fin_inv_smul (n := n) (Pi.single vrhSIdx0 (f ws.objReg) : VRHScratch n m)
      | _ => simp [setDegZeroScr]
  have s2 := simRaw_vc0 (n := n) (m := m) (K := K) (fun _ _ sc _ ↦ ((n : ℝ)⁻¹) • sc)
    (setConSlot dst fun u ↦ u vrhSIdx0)
    (fun _ x ↦ (⟨x.1.varReg, fun k ↦ Function.update (x.1.conReg k) dst (x.2 vrhSIdx0),
      x.1.objReg⟩, 0)) fun I ws scr v ↦ by
      cases v with
      | constraint k =>
        simp only [setConSlot, vrhRole_constraint, vrhVertexCode_constraint, ↓reduceIte, vc0Inc,
          vrhSlotRole_vrhPack, vrhSlotW_vrhPack, vrhSlotVar_vrhPack, vrhSlotCon_vrhPack,
          vrhSlotObj_vrhPack]
        rw [sum_fin_inv_smul (n := n) scr]
      | _ => simp [setConSlot]
  exact (s1.append s2).toVRHSimulates fun _ _ ↦ by simp

end Papers.arxiv_2410_03720
