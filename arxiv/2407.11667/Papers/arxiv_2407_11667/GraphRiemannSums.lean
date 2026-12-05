module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2407_11667.DiscreteKernels
public import Papers.arxiv_2407_11667.KernelFourier

import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Connected-Graph Lattice Riemann Sums and Tree Factorizations

This module proves the tree edge-difference measure-preserving factorization
`graphSpatialIntegral_isTree`, the multi-dimensional lattice Riemann-sum convergence theorem
`tendsto_connectedGraph_sum_div` and its injective embedding variant
`tendsto_connectedGraph_embedding_sum_div`, and their specializations to single-edge, triangle,
five-edge double-triangle, and quadrangle graphs under standard Lean axioms (`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».graphSpatialIntegral_isTree`,
  `Papers.«arxiv-2407.11667».tendsto_connectedGraph_sum_div`,
  `Papers.«arxiv-2407.11667».tendsto_connectedGraph_embedding_sum_div`.
- `Papers.«arxiv-2407.11667».graphSpatialIntegral_singleEdge`,
  `Papers.«arxiv-2407.11667».graphSpatialIntegral_triangle`,
  `Papers.«arxiv-2407.11667».doubleTriangleGraph`, `Papers.«arxiv-2407.11667».doubleTriangleMult`,
  `Papers.«arxiv-2407.11667».graphSpatialIntegral_doubleTriangle`,
  `Papers.«arxiv-2407.11667».graphSpatialIntegral_quadrangle`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 4, `(4.7)–(4.16)`: `graphSpatialIntegral_isTree`, `tendsto_connectedGraph_sum_div`,
  `tendsto_connectedGraph_embedding_sum_div`, `graphSpatialIntegral_singleEdge`.
- Section 5, `(5.10), (5.14)`: `graphSpatialIntegral_triangle`.
- Section 6, `(6.26)`: `graphSpatialIntegral_quadrangle`.
- Section 7.3, `(2.25)`: `doubleTriangleGraph`, `graphSpatialIntegral_doubleTriangle`.
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory Filter Topology Set Function
open scoped BigOperators ENNReal

/-! #### 3(c). Tree Edge-Difference Measure-Preserving Engine & Lattice Riemann-Sum Limit -/

private def extZero {W : Type*} [DecidableEq W] (r₀ : W)
    (x : {w : W // w ≠ r₀} → ℝ) (w : W) : ℝ :=
  if h : w = r₀ then 0 else x ⟨w, h⟩

private def skewShear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Φ' : α ≃ᵐ β) (c : α → ℝ) (hc : Measurable c) : (α × ℝ) ≃ᵐ (β × ℝ) where
  toFun p := (Φ' p.1, p.2 - c p.1)
  invFun q := (Φ'.symm q.1, q.2 + c (Φ'.symm q.1))
  left_inv p := by simp
  right_inv q := by simp
  measurable_toFun := (Φ'.measurable.comp measurable_fst).prodMk
    (measurable_snd.sub (hc.comp measurable_fst))
  measurable_invFun := (Φ'.symm.measurable.comp measurable_fst).prodMk
    (measurable_snd.add (hc.comp (Φ'.symm.measurable.comp measurable_fst)))

private lemma exists_edgeDiff_measurePreserving :
    ∀ (N : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (T : SimpleGraph W) [DecidableRel T.Adj], T.IsTree → (r₀ : W) →
      Fintype.card W = N + 1 →
      ∃ (u v : T.edgeFinset → W) (Φ : ({w : W // w ≠ r₀} → ℝ) ≃ᵐ (T.edgeFinset → ℝ)),
        (∀ e : T.edgeFinset, (e : Sym2 W) = s(u e, v e)) ∧
        (∀ x (e : T.edgeFinset), Φ x e = extZero r₀ x (u e) - extZero r₀ x (v e)) ∧
        MeasurePreserving Φ volume volume
  | 0, W, _, _, T, _, _, r₀, hcard => by
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hEmptyW : IsEmpty {w : W // w ≠ r₀} := ⟨fun w ↦ w.2 (Subsingleton.elim w.1 r₀)⟩
    have hEmptyE : IsEmpty T.edgeFinset := ⟨fun e ↦ by
      have he := SimpleGraph.mem_edgeFinset.mp e.2
      rw [← Sym2.mk_fst_out_snd_out e.1, SimpleGraph.mem_edgeSet] at he
      exact T.ne_of_adj he (Subsingleton.elim _ _)⟩
    have hmp1 := volume_preserving_pi_empty (fun _ : {w : W // w ≠ r₀} ↦ ℝ)
    have hmp2 := volume_preserving_pi_empty (fun _ : T.edgeFinset ↦ ℝ)
    let Φ : ({w : W // w ≠ r₀} → ℝ) ≃ᵐ (T.edgeFinset → ℝ) :=
      (MeasurableEquiv.ofUniqueOfUnique ({w : W // w ≠ r₀} → ℝ) Unit).trans
        (MeasurableEquiv.ofUniqueOfUnique (T.edgeFinset → ℝ) Unit).symm
    refine ⟨fun e ↦ False.elim (hEmptyE.false e), fun e ↦ False.elim (hEmptyE.false e), Φ,
      fun e ↦ False.elim (hEmptyE.false e), fun _ e ↦ False.elim (hEmptyE.false e), ?_⟩
    simpa only [Φ, MeasurableEquiv.coe_trans] using hmp2.symm.comp hmp1
  | N + 1, W, _, _, T, _, hT, r₀, hcard => by
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l₁, l₂, hlne, hl₁, hl₂⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨w₀, hw₀_ne, hw₀⟩ : ∃ w₀ : W, w₀ ≠ r₀ ∧ T.degree w₀ = 1 := by
      by_cases h1 : l₁ = r₀
      · exact ⟨l₂, h1 ▸ hlne.symm, hl₂⟩
      · exact ⟨l₁, h1, hl₁⟩
    obtain ⟨p₀, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw₀
    let W' : Type := ↑({w₀}ᶜ : Set W)
    let T' : SimpleGraph W' := T.induce {w₀}ᶜ
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hw₀,
       hT.isAcyclic.comap (SimpleGraph.Embedding.induce {w₀}ᶜ : T' ↪g T).toHom
         Subtype.coe_injective⟩
    let r₀' : W' := ⟨r₀, hw₀_ne.symm⟩
    have hcard_W' : Fintype.card W' = N + 1 := by
      have hW' : Fintype.card W' = Fintype.card {x : W // ¬x = w₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)
      have hc := Fintype.card_subtype_compl (α := W) (fun x ↦ x = w₀)
      have huniq1 : Fintype.card {x : W // x = w₀} = 1 := Fintype.card_unique
      omega
    obtain ⟨u', v', Φ', huv', hΦ', hmp'⟩ :=
      exists_edgeDiff_measurePreserving N T' hT' r₀' hcard_W'
    obtain ⟨hedges, hnot_mem⟩ := edgeFinset_erase_leaf_eq_map T hadj huniq
    let emb : W' ↪ W := Embedding.subtype (· ∈ ({w₀}ᶜ : Set W))
    let e₀ : T.edgeFinset := ⟨s(w₀, p₀), hedges ▸ Finset.mem_insert_self _ _⟩
    have hpreE : ∀ e : T.edgeFinset, e ≠ e₀ → ∃ e' : T'.edgeFinset, (e'.1.map emb) = e.1 := by
      intro e he
      have hm : e.1 ∈ insert s(w₀, p₀)
          ((T.induce {w₀}ᶜ).edgeFinset.map (Embedding.subtype (· ∈ ({w₀}ᶜ : Set W))).sym2Map) :=
        hedges ▸ e.2
      rw [Finset.mem_insert] at hm
      rcases hm with h0 | hmap
      · exact absurd (Subtype.ext h0) he
      · obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hmap; exact ⟨⟨e', he'⟩, hEq⟩
    let u : T.edgeFinset → W := fun e ↦ if h : e = e₀ then w₀ else (u' (hpreE e h).choose).1
    let v : T.edgeFinset → W := fun e ↦ if h : e = e₀ then p₀ else (v' (hpreE e h).choose).1
    have huv : ∀ e : T.edgeFinset, (e : Sym2 W) = s(u e, v e) := fun e ↦ by
      dsimp only [u, v]; split_ifs with h
      · rw [h]
      · exact (hpreE e h).choose_spec.symm.trans
          (congrArg (Sym2.map emb) (huv' (hpreE e h).choose))
    let w₀' : {w : W // w ≠ r₀} := ⟨w₀, hw₀_ne⟩
    let eDomSub : {w : {w : W // w ≠ r₀} // ¬w = w₀'} ≃ {w' : W' // w' ≠ r₀'} :=
      { toFun := fun w ↦
          ⟨⟨w.1.1, fun h ↦ w.2 (Subtype.ext h)⟩, fun h ↦ w.1.2 (congrArg Subtype.val h)⟩
        invFun := fun w' ↦
          ⟨⟨w'.1.1, fun h ↦ w'.2 (Subtype.ext h)⟩, fun h ↦ w'.1.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let invE : T'.edgeFinset → {e : T.edgeFinset // ¬e = e₀} := fun e' ↦
      ⟨⟨e'.1.map emb, hedges ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ e'.2)⟩,
        fun h ↦ hnot_mem (by
          have h1 : e'.1.map emb = s(w₀, p₀) := Subtype.ext_iff.mp h
          rw [← h1]; exact Finset.mem_map_of_mem _ e'.2)⟩
    let eEdgeSub : {e : T.edgeFinset // ¬e = e₀} ≃ T'.edgeFinset :=
      { toFun := fun e ↦ (hpreE e.1 e.2).choose
        invFun := invE
        left_inv := fun e ↦ Subtype.ext (Subtype.ext (hpreE e.1 e.2).choose_spec)
        right_inv := fun e' ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective
          (hpreE (invE e').1 (invE e').2).choose_spec) }
    let eDom1 : ({w : W // w ≠ r₀} → ℝ) ≃ᵐ
        (({w : {w : W // w ≠ r₀} // w = w₀'} → ℝ) × ({w : {w : W // w ≠ r₀} // ¬w = w₀'} → ℝ)) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun w ↦ w = w₀')
    let eDom2 :
        (({w : {w : W // w ≠ r₀} // w = w₀'} → ℝ) × ({w : {w : W // w ≠ r₀} // ¬w = w₀'} → ℝ)) ≃ᵐ
        (ℝ × ({w' : W' // w' ≠ r₀'} → ℝ)) :=
      MeasurableEquiv.prodCongr
        (MeasurableEquiv.funUnique _ ℝ)
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eDomSub)
    let eDom : ({w : W // w ≠ r₀} → ℝ) ≃ᵐ (({w' : W' // w' ≠ r₀'} → ℝ) × ℝ) :=
      (eDom1.trans eDom2).trans MeasurableEquiv.prodComm
    let eCod1 : (ℝ × (T'.edgeFinset → ℝ)) ≃ᵐ
        (({e : T.edgeFinset // e = e₀} → ℝ) × ({e : T.edgeFinset // ¬e = e₀} → ℝ)) :=
      MeasurableEquiv.prodCongr
        (MeasurableEquiv.funUnique {e : T.edgeFinset // e = e₀} ℝ).symm
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eEdgeSub.symm)
    let eCod2 :
        (({e : T.edgeFinset // e = e₀} → ℝ) × ({e : T.edgeFinset // ¬e = e₀} → ℝ)) ≃ᵐ
        (T.edgeFinset → ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun e ↦ e = e₀)).symm
    let eCod : (T'.edgeFinset → ℝ) × ℝ ≃ᵐ (T.edgeFinset → ℝ) :=
      (MeasurableEquiv.prodComm.trans eCod1).trans eCod2
    let c : ({w' : W' // w' ≠ r₀'} → ℝ) → ℝ := fun x' ↦ extZero r₀' x' ⟨p₀, hadj.ne'⟩
    have hc_meas : Measurable c := by
      dsimp [c, extZero]; split_ifs
      · exact measurable_const
      · exact measurable_pi_apply _
    let Φ : ({w : W // w ≠ r₀} → ℝ) ≃ᵐ (T.edgeFinset → ℝ) :=
      (eDom.trans (skewShear Φ' c hc_meas)).trans eCod
    have hmp_dom1 : MeasurePreserving eDom1 volume (volume.prod volume) := by
      have h := volume_preserving_piEquivPiSubtypeProd (fun _ : {w : W // w ≠ r₀} ↦ ℝ)
        (fun w ↦ w = w₀')
      rw [Measure.volume_eq_prod] at h
      convert h
    have hmp_dom2 : MeasurePreserving eDom2 (volume.prod volume) (volume.prod volume) :=
      (volume_preserving_funUnique {w : {w : W // w ≠ r₀} // w = w₀'} ℝ).prod
        (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eDomSub)
    have hmp_dom : MeasurePreserving eDom volume volume := by
      have h : MeasurePreserving (Prod.swap ∘ eDom2 ∘ eDom1) volume (volume.prod volume) :=
        Measure.measurePreserving_swap.comp (hmp_dom2.comp hmp_dom1)
      rw [← Measure.volume_eq_prod] at h
      exact h
    have hmp_shear : MeasurePreserving (skewShear Φ' c hc_meas) volume volume :=
      hmp'.skew_product (measurable_snd.sub (hc_meas.comp measurable_fst))
        (ae_of_all _ fun x' ↦ (measurePreserving_sub_right volume (c x')).map_eq)
    have hmp_cod1 : MeasurePreserving eCod1 (volume.prod volume) (volume.prod volume) :=
      (volume_preserving_funUnique {e : T.edgeFinset // e = e₀} ℝ).symm.prod
        (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eEdgeSub.symm)
    have hmp_cod2 : MeasurePreserving eCod2 (volume.prod volume) volume := by
      have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : T.edgeFinset ↦ ℝ)
        (fun e ↦ e = e₀)).symm
      rw [Measure.volume_eq_prod] at h
      convert h
    have hmp_cod : MeasurePreserving eCod volume volume := by
      have h : MeasurePreserving (eCod2 ∘ eCod1 ∘ Prod.swap) (volume.prod volume) volume :=
        hmp_cod2.comp (hmp_cod1.comp Measure.measurePreserving_swap)
      rw [← Measure.volume_eq_prod] at h
      exact h
    have hmp : MeasurePreserving Φ volume volume := by
      simpa only [Φ, MeasurableEquiv.coe_trans] using hmp_cod.comp (hmp_shear.comp hmp_dom)
    refine ⟨u, v, Φ, huv, fun x e ↦ ?_, hmp⟩
    have hext : ∀ w' : W', extZero r₀ x w'.1 =
        extZero r₀' (fun z ↦ x ⟨z.1.1, fun h ↦ z.2 (Subtype.ext h)⟩) w' := fun w' ↦ by
      dsimp [extZero]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Subtype.ext h1) h2
      · exact absurd (congrArg Subtype.val h2) h1
      · rfl
    have heDom1 : ∀ z : {w' : W' // w' ≠ r₀'},
        (eDom x).1 z = x ⟨z.1.1, fun h ↦ z.2 (Subtype.ext h)⟩ := fun z ↦ by
      dsimp [eDom, eDom2, eDom1]
      rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply]
      dsimp [MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr]
      rw [MeasurableEquiv.piEquivPiSubtypeProd_apply]
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eDomSub]
    have heDom_ext : ∀ w' : W', extZero r₀' (eDom x).1 w' = extZero r₀ x w'.1 := fun w' ↦ by
      rw [hext w']; dsimp [extZero]; split_ifs
      · rfl
      · exact heDom1 _
    have hΦ_apply : ∀ z e, Φ z e = eCod (skewShear Φ' c hc_meas (eDom z)) e := fun _ _ ↦ rfl
    have hskew1 : ∀ p, (skewShear Φ' c hc_meas p).1 = Φ' p.1 := fun _ ↦ rfl
    have hskew2 : ∀ p, (skewShear Φ' c hc_meas p).2 = p.2 - c p.1 := fun _ ↦ rfl
    by_cases he : e = e₀
    · subst he
      have heCod0 : ∀ p : (T'.edgeFinset → ℝ) × ℝ, eCod p e₀ = p.2 := fun p ↦ by
        dsimp [eCod, eCod2, eCod1]
        rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        dsimp [MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr, MeasurableEquiv.funUnique,
          MeasurableEquiv.piUnique]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      have heDom2 : (eDom x).2 = x w₀' := by
        dsimp [eDom, eDom2, eDom1]
        rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply]
        dsimp [MeasurableEquiv.prodComm, MeasurableEquiv.prodCongr]
        rw [MeasurableEquiv.piEquivPiSubtypeProd_apply]
        exact congrArg x (default : {w // w = w₀'}).2
      rw [hΦ_apply, heCod0, hskew2, heDom2]
      dsimp [u, v, c]
      rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true rfl)]
      rw [heDom_ext ⟨p₀, hadj.ne'⟩]
      dsimp [extZero]; rw [dite_eq_right (fun h ↦ absurd h hw₀_ne)]
    · have heCodE : ∀ p : (T'.edgeFinset → ℝ) × ℝ,
          eCod p e = p.1 (eEdgeSub ⟨e, he⟩) := fun p ↦ by
        dsimp [eCod, eCod2, eCod1]
        rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        dsimp only
        rw [dite_eq_right (fun h ↦ absurd h he)]
        change (eCod1 (p.2, p.1)).2 ⟨e, he⟩ = p.1 (eEdgeSub ⟨e, he⟩)
        dsimp [eCod1, MeasurableEquiv.prodCongr]
        change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eEdgeSub.symm p.1) ⟨e, he⟩ = _
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
        simp [Equiv.symm_symm]
      rw [hΦ_apply, heCodE, hskew1, hΦ' _ (eEdgeSub ⟨e, he⟩)]
      dsimp [u, v]
      rw [dite_eq_right (fun h ↦ absurd h he), dite_eq_right (fun h ↦ absurd h he)]
      rw [heDom_ext, heDom_ext]; rfl

private lemma exists_edgeDiff_measurePreserving_fin {V : ℕ}
    (T : SimpleGraph (Fin (V + 1))) [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ (u v : T.edgeFinset → Fin (V + 1)) (Φ : (Fin V → ℝ) ≃ᵐ (T.edgeFinset → ℝ)),
      (∀ e : T.edgeFinset, (e : Sym2 (Fin (V + 1))) = s(u e, v e)) ∧
      (∀ x (e : T.edgeFinset),
        Φ x e = Fin.cons (α := fun _ ↦ ℝ) 0 x (u e) - Fin.cons (α := fun _ ↦ ℝ) 0 x (v e)) ∧
      MeasurePreserving Φ volume volume := by
  obtain ⟨u, v, Φ₀, huv, hΦ₀, hmp₀⟩ :=
    exists_edgeDiff_measurePreserving V T hT 0 (Fintype.card_fin (V + 1))
  let eFin : Fin V ≃ {w : Fin (V + 1) // w ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun w ↦ w.1.pred w.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun w ↦ Subtype.ext (Fin.succ_pred w.1 w.2) }
  let ePi : (Fin V → ℝ) ≃ᵐ ({w : Fin (V + 1) // w ≠ 0} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin
  refine ⟨u, v, ePi.trans Φ₀, huv, fun x e ↦ ?_,
    hmp₀.comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eFin)⟩
  rw [MeasurableEquiv.trans_apply, hΦ₀]
  have hcons : ∀ w : Fin (V + 1), extZero 0 (ePi x) w = Fin.cons (α := fun _ ↦ ℝ) 0 x w :=
    fun w ↦ by
      dsimp [extZero, ePi]; split_ifs with hw
      · subst hw; simp
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hw
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
        change x (eFin.symm ⟨i.succ, hw⟩) = _
        simp [eFin]
  rw [hcons (u e), hcons (v e)]

/-- Exact factorization of `graphSpatialIntegral` on a tree `T`:
`graphSpatialIntegral α ψ T mult = ∏ e ∈ T.edgeFinset, profileMomentAlpha α ψ (mult e)`. -/
theorem graphSpatialIntegral_isTree {V : ℕ} (α : ℝ) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (T : SimpleGraph (Fin (V + 1))) [instF : Fintype T.edgeSet] (hT : T.IsTree)
    (mult : Sym2 (Fin (V + 1)) → ℕ)
    (_hmom : ∀ e ∈ T.edgeSet, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ) :
    graphSpatialIntegral α ψ T mult =
      ∏ e ∈ T.edgeFinset, profileMomentAlpha α ψ (mult e) := by
  classical
  let decT : DecidableRel T.Adj := Classical.decRel T.Adj
  let instF' : Fintype T.edgeSet := @SimpleGraph.fintypeEdgeSet _ T inferInstance decT
  have hEdge : @SimpleGraph.edgeFinset _ T instF = @SimpleGraph.edgeFinset _ T instF' :=
    congrArg (@SimpleGraph.edgeFinset _ T) (Subsingleton.elim _ _)
  rw [graphSpatialIntegral_def, hEdge]
  obtain ⟨u, v, Φ, huv, hΦ, hmp⟩ := @exists_edgeDiff_measurePreserving_fin V T decT hT
  have hrew : (fun x : Fin V → ℝ ↦
        ∏ e ∈ @SimpleGraph.edgeFinset _ T instF',
          sym2RealEdgeKernel α ψ (mult e) (Fin.cons 0 x) e) =
      (fun y : (@SimpleGraph.edgeFinset _ T instF') → ℝ ↦
        ∏ e, edgeKernel α ψ (mult e.1) (y e)) ∘ ⇑Φ := by
    ext x; dsimp [Function.comp]
    rw [← Finset.prod_coe_sort (@SimpleGraph.edgeFinset _ T instF')]
    refine Fintype.prod_congr _ _ fun e ↦ ?_
    rw [huv e, sym2RealEdgeKernel_mk_even α hψ.even, hΦ x e]
  have hcomp :
      (∫ x : Fin V → ℝ, ∏ e ∈ @SimpleGraph.edgeFinset _ T instF',
        sym2RealEdgeKernel α ψ (mult e) (Fin.cons 0 x) e) =
      ∫ y : (@SimpleGraph.edgeFinset _ T instF') → ℝ,
        ∏ e, edgeKernel α ψ (mult e.1) (y e) := by
    rw [hrew]
    exact hmp.integral_comp'
      (fun y : (@SimpleGraph.edgeFinset _ T instF') → ℝ ↦ ∏ e, edgeKernel α ψ (mult e.1) (y e))
  rw [hcomp]
  rw [integral_fintype_prod_volume_eq_prod
    (E := fun _ : (@SimpleGraph.edgeFinset _ T instF') ↦ ℝ)
    (fun (e : (@SimpleGraph.edgeFinset _ T instF')) (t : ℝ) ↦ edgeKernel α ψ (mult e.1) t)]
  exact (Finset.prod_coe_sort (@SimpleGraph.edgeFinset _ T instF')
    (fun e ↦ profileMomentAlpha α ψ (mult e))).trans (by rw [← hEdge])

private lemma thickMajorant_data {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    ∃ D : ℝ → ℝ, Integrable D ∧
      ∀ s t : ℝ, |s - t| ≤ 2 → |edgeKernel α ψ m s| ≤ D t := by
  obtain ⟨hnn, heven, _, hint, ⟨M, hMpos, hM⟩, ⟨x₀, _, hanti⟩⟩ :=
    edgeKernel_abs_properties hψ hmom
  let D : ℝ → ℝ := fun t ↦ M * (Set.Icc (-(x₀ + 2)) (x₀ + 2)).indicator (fun _ ↦ 1) t +
    edgeKernel |α| ψ m (t - 2) + edgeKernel |α| ψ m (t + 2)
  have hD_int : Integrable D := by
    have h1 : Integrable (fun t : ℝ ↦
        M * (Set.Icc (-(x₀ + 2)) (x₀ + 2)).indicator (fun _ ↦ 1) t) :=
      (IntegrableOn.integrable_indicator
        (integrableOn_const (μ := volume) (C := (1 : ℝ)) isCompact_Icc.measure_lt_top.ne)
        measurableSet_Icc).const_mul M
    exact (h1.add (hint.comp_sub_right 2)).add (hint.comp_add_right 2)
  refine ⟨D, hD_int, fun s t hst ↦ ?_⟩
  have h_le : |edgeKernel α ψ m s| ≤ edgeKernel |α| ψ m s :=
    abs_edgeKernel_le_abs α ψ m s
  have h_abs : |s - t| ≤ 2 ↔ t - 2 ≤ s ∧ s ≤ t + 2 :=
    abs_sub_le_iff.trans (by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
  obtain ⟨hst1, hst2⟩ := h_abs.mp hst
  rcases le_or_gt |t| (x₀ + 2) with ht | ht
  · have hmem : t ∈ Set.Icc (-(x₀ + 2)) (x₀ + 2) := abs_le.mp ht
    have h1 : edgeKernel |α| ψ m s ≤ M := hM s
    have h2 : 0 ≤ edgeKernel |α| ψ m (t - 2) := hnn _
    have h3 : 0 ≤ edgeKernel |α| ψ m (t + 2) := hnn _
    dsimp [D]; rw [Set.indicator_of_mem hmem, mul_one]; linarith
  · rcases lt_or_ge 0 t with ht0 | ht0
    · have ht2 : x₀ ≤ t - 2 := by rw [abs_of_pos ht0] at ht; linarith
      have hsx : x₀ ≤ s := ht2.trans hst1
      have h1 : edgeKernel |α| ψ m s ≤ edgeKernel |α| ψ m (t - 2) :=
        hanti ht2 hsx hst1
      have h2 : 0 ≤ M * (Set.Icc (-(x₀ + 2)) (x₀ + 2)).indicator (fun _ ↦ 1) t :=
        mul_nonneg hMpos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h3 : 0 ≤ edgeKernel |α| ψ m (t + 2) := hnn _
      dsimp [D]; linarith
    · have ht2 : x₀ ≤ -(t + 2) := by rw [abs_of_nonpos ht0] at ht; linarith
      have hsx : x₀ ≤ -s := by linarith
      have h1 : edgeKernel |α| ψ m s ≤ edgeKernel |α| ψ m (t + 2) := by
        rw [← heven s, ← heven (t + 2)]
        exact hanti ht2 hsx (by linarith)
      have h2 : 0 ≤ M * (Set.Icc (-(x₀ + 2)) (x₀ + 2)).indicator (fun _ ↦ 1) t :=
        mul_nonneg hMpos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h3 : 0 ≤ edgeKernel |α| ψ m (t - 2) := hnn _
      dsimp [D]; linarith

/-- Connected-graph lattice Riemann-sum convergence for unrestricted vertex sums. -/
theorem tendsto_connectedGraph_sum_div {V : ℕ}
    (G : SimpleGraph (Fin (V + 1))) [Fintype G.edgeSet] (hG : G.Connected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (mult : Sym2 (Fin (V + 1)) → ℕ)
    (hmom : ∀ e ∈ G.edgeSet, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ((2 * (n i : ℝ) + 1) * (R i) ^ V)⁻¹ *
      ∑ s : (Fin (V + 1) → Set.Icc (-(n i : ℤ)) (n i)),
        ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e)
      l (𝓝 (graphSpatialIntegral α ψ G mult)) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hTsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hTG he
  obtain ⟨u, v, Φ, huv, hΦ, hmp⟩ := exists_edgeDiff_measurePreserving_fin T hT
  have hD : ∀ e : T.edgeFinset, ∃ D : ℝ → ℝ, Integrable D ∧
      ∀ s t : ℝ, |s - t| ≤ 2 → |edgeKernel α ψ (mult e.1) s| ≤ D t := fun e ↦
    thickMajorant_data hψ (hmom e.1 (SimpleGraph.mem_edgeFinset.mp (hTsub e.2)))
  choose D hD_int hD_le using hD
  let M : Sym2 (Fin (V + 1)) → ℝ := fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose
  have hMpos : ∀ e, 0 < M e := fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose_spec.1
  have hM : ∀ e x, |edgeKernel α ψ (mult e) x| ≤ M e :=
    fun e ↦ (exists_abs_edgeKernel_le α ψ (mult e)).choose_spec.2
  let C_out : ℝ := ∏ e ∈ G.edgeFinset \ T.edgeFinset, M e
  let Dom : (Fin V → ℝ) → ℝ := fun x ↦ C_out * ∏ e : T.edgeFinset, D e (Φ x e)
  have hDom_int : Integrable Dom := by
    have hprod_int : Integrable (fun y : T.edgeFinset → ℝ ↦ ∏ e : T.edgeFinset, D e (y e)) :=
      Integrable.fintype_prod (fun e ↦ hD_int e)
    exact (hmp.integrable_comp_of_integrable hprod_int).const_mul C_out
  let dR : ℝ → (Fin V → ℝ) → (Fin V → ℤ) := fun r x j ↦ ⌊r * x j⌋
  let cube : (Fin V → ℤ) → ℝ → Set (Fin V → ℝ) := fun d r ↦
    Set.pi Set.univ fun j ↦ Set.Ico ((d j : ℝ) / r) (((d j : ℝ) + 1) / r)
  let validCount : ℕ → (Fin V → ℤ) → ℕ := fun m d ↦
    ((Finset.Icc (-(m : ℤ)) m).filter
      (fun s₀ ↦ ∀ j : Fin V, s₀ + d j ∈ Finset.Icc (-(m : ℤ)) m)).card
  let edgeProd : (Fin V → ℤ) → ℝ → ℝ := fun d r ↦
    ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) r (Fin.cons 0 d) e
  let F : ℕ → ℝ → (Fin V → ℝ) → ℝ := fun m r x ↦
    ((validCount m (dR r x) : ℝ) / (2 * (m : ℝ) + 1)) * edgeProd (dR r x) r
  have hcube_mem : ∀ {r : ℝ} (hr : 0 < r) (d : Fin V → ℤ) (x : Fin V → ℝ),
      x ∈ cube d r ↔ dR r x = d := fun {r} hr d x ↦ by
    simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, dR, funext_iff,
      Int.floor_eq_iff]
    refine forall_congr' fun j ↦ ?_
    rw [div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm (x j) r]
  have hcube_meas : ∀ (d : Fin V → ℤ) (r : ℝ), MeasurableSet (cube d r) :=
    fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcube_vol : ∀ {r : ℝ} (hr : 0 < r) (d : Fin V → ℤ),
      volume.real (cube d r) = (r ^ V)⁻¹ := fun {r} hr d ↦ by
    dsimp only [Measure.real, cube]
    rw [volume_pi_pi]
    have hsub : ∀ j : Fin V, (((d j : ℝ) + 1) / r - (d j : ℝ) / r) = r⁻¹ := fun j ↦ by
      field_simp; ring
    simp_rw [Real.volume_Ico, hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), ENNReal.toReal_ofReal (by positivity), inv_pow]
  have hF_rep : ∀ (m : ℕ) {r : ℝ} (hr : 0 < r) (x : Fin V → ℝ),
      F m r x = ∑ d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))),
        (cube (fun j ↦ (d j : ℤ)) r).indicator (fun _ ↦
          ((validCount m (fun j ↦ (d j : ℤ)) : ℝ) / (2 * (m : ℝ) + 1)) *
            edgeProd (fun j ↦ (d j : ℤ)) r) x := by
    intro m r hr x
    by_cases hd : ∀ j : Fin V, dR r x j ∈ Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))
    · let d₀ : Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)) := fun j ↦ ⟨dR r x j, hd j⟩
      rw [Finset.sum_eq_single d₀]
      · rw [Set.indicator_of_mem ((hcube_mem hr _ x).mpr rfl)]
      · intro d _ hne
        rw [Set.indicator_of_notMem]
        intro hx
        exact hne (funext fun j ↦ Subtype.ext ((congrFun ((hcube_mem hr _ x).mp hx) j).symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hd
      obtain ⟨j₀, hj₀⟩ := hd
      have hvc0 : validCount m (dR r x) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s₀ hs₀ hforall
        have h1 := Finset.mem_Icc.mp hs₀
        have h2 := Finset.mem_Icc.mp (hforall j₀)
        exact hj₀ ⟨by omega, by omega⟩
      have hzero : F m r x = 0 := by simp [F, hvc0]
      rw [hzero, Eq.comm, Finset.sum_eq_zero]
      intro d _
      rw [Set.indicator_of_notMem]
      intro hx
      exact hj₀ (by rw [congrFun ((hcube_mem hr _ x).mp hx) j₀]; exact (d j₀).2)
  have hF_meas : ∀ (m : ℕ) {r : ℝ} (hr : 0 < r), AEStronglyMeasurable (F m r) volume := by
    intro m r hr
    rw [show F m r = _ from funext (hF_rep m hr)]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun d _ ↦
      aestronglyMeasurable_const.indicator (hcube_meas _ _)
  have hF_int_eq : ∀ (m : ℕ) {r : ℝ} (hr : 0 < r),
      (∫ x : Fin V → ℝ, F m r x) = ((2 * (m : ℝ) + 1) * r ^ V)⁻¹ *
        ∑ s : (Fin (V + 1) → Set.Icc (-(m : ℤ)) m),
          ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) r (fun w ↦ (s w : ℤ)) e := by
    intro m r hr
    rw [show F m r = _ from funext (hF_rep m hr), integral_finsetSum]
    · simp_rw [integral_indicator (hcube_meas _ _), setIntegral_const, smul_eq_mul, hcube_vol hr]
      have hsum_d :
          (∑ d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))),
            (r ^ V)⁻¹ * (((validCount m (fun j ↦ (d j : ℤ)) : ℝ) / (2 * (m : ℝ) + 1)) *
              edgeProd (fun j ↦ (d j : ℤ)) r)) =
          ((2 * (m : ℝ) + 1) * r ^ V)⁻¹ *
            ∑ d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))),
              (validCount m (fun j ↦ (d j : ℤ)) : ℝ) * edgeProd (fun j ↦ (d j : ℤ)) r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [hsum_d]; congr 1
      have hswap :
          (∑ d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))),
            (validCount m (fun j ↦ (d j : ℤ)) : ℝ) * edgeProd (fun j ↦ (d j : ℤ)) r) =
          ∑ s₀ ∈ Finset.Icc (-(m : ℤ)) m,
            ∑ d ∈ Finset.univ.filter (fun d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))) ↦
                ∀ j : Fin V, s₀ + (d j : ℤ) ∈ Finset.Icc (-(m : ℤ)) m),
              edgeProd (fun j ↦ (d j : ℤ)) r := by
        simp_rw [validCount, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul,
          one_mul]
        rw [← Finset.sum_comm']
        intro s₀ d; simp
      rw [hswap]
      let eS : (Fin (V + 1) → Set.Icc (-(m : ℤ)) m) ≃
          Σ s₀ : Finset.Icc (-(m : ℤ)) m,
            {d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))) //
              ∀ j : Fin V, s₀.1 + (d j : ℤ) ∈ Finset.Icc (-(m : ℤ)) m} :=
        { toFun := fun s ↦ ⟨⟨(s 0 : ℤ), Finset.mem_Icc.mpr (s 0).2⟩,
            ⟨fun j ↦ ⟨(s j.succ : ℤ) - (s 0 : ℤ), by
              have h0 := Set.mem_Icc.mp (s 0).2; have hj := Set.mem_Icc.mp (s j.succ).2
              exact ⟨by omega, by omega⟩⟩,
             fun j ↦ by simp only [add_sub_cancel]; exact Finset.mem_Icc.mpr (s j.succ).2⟩⟩
          invFun := fun ⟨s₀, ⟨d, hd⟩⟩ ↦ Fin.cons ⟨s₀.1, Finset.mem_Icc.mp s₀.2⟩
            fun j ↦ ⟨s₀.1 + (d j : ℤ), Finset.mem_Icc.mp (hd j)⟩
          left_inv := fun s ↦ by
            ext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp
          right_inv := fun ⟨s₀, ⟨d, hd⟩⟩ ↦ by
            ext1
            · simp
            · apply eq_of_heq
              refine heq_of_eqRec_eq (by simp) ?_
              ext j; simp }
      rw [← Equiv.sum_comp eS.symm, Fintype.sum_sigma,
        ← Finset.sum_coe_sort (Finset.Icc (-(m : ℤ)) m)]
      refine Fintype.sum_congr _ _ fun ⟨s₀, hs₀⟩ ↦ ?_
      have hsub_sum :
          (∑ d : {d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))) //
              ∀ j : Fin V, s₀ + (d j : ℤ) ∈ Finset.Icc (-(m : ℤ)) m},
            ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) r
              (fun w ↦ ((eS.symm ⟨⟨s₀, hs₀⟩, d⟩ w : Set.Icc (-(m : ℤ)) m) : ℤ)) e) =
          ∑ d ∈ Finset.univ.filter (fun d : (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))) ↦
              ∀ j : Fin V, s₀ + (d j : ℤ) ∈ Finset.Icc (-(m : ℤ)) m),
            edgeProd (fun j ↦ (d j : ℤ)) r := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun d :
              (Fin V → Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))) ↦
            ∀ j : Fin V, s₀ + (d j : ℤ) ∈ Finset.Icc (-(m : ℤ)) m))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ ↦ by simp)) _ _ fun d ↦ ?_
        dsimp [edgeProd]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [← Sym2.mk_fst_out_snd_out e, sym2EdgeKernel_mk, sym2EdgeKernel_mk]
        congr 2
        have hdiff : ∀ a b : Fin (V + 1),
            ((eS.symm ⟨⟨s₀, hs₀⟩, d⟩ a : Set.Icc (-(m : ℤ)) m) : ℤ) -
            ((eS.symm ⟨⟨s₀, hs₀⟩, d⟩ b : Set.Icc (-(m : ℤ)) m) : ℤ) =
            Fin.cons (α := fun _ ↦ ℤ) 0 (fun j ↦ (d.1 j : ℤ)) a -
              Fin.cons (α := fun _ ↦ ℤ) 0 (fun j ↦ (d.1 j : ℤ)) b := by
          intro a b
          refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
            simp [eS]
        have hd0 := hdiff e.out.1 e.out.2
        have hd_real : ((((eS.symm ⟨⟨s₀, hs₀⟩, d⟩ e.out.1 : Set.Icc (-(m : ℤ)) m) : ℤ) : ℝ) -
            (((eS.symm ⟨⟨s₀, hs₀⟩, d⟩ e.out.2 : Set.Icc (-(m : ℤ)) m) : ℤ) : ℝ)) =
            (Fin.cons (α := fun _ ↦ ℤ) 0 (fun j ↦ (d.1 j : ℤ)) e.out.1 : ℝ) -
            (Fin.cons (α := fun _ ↦ ℤ) 0 (fun j ↦ (d.1 j : ℤ)) e.out.2 : ℝ) := by
          exact_mod_cast hd0
        rw [hd_real]; rfl
      exact hsub_sum.symm
    · intro d _
      refine IntegrableOn.integrable_indicator ?_ (hcube_meas _ _)
      refine integrableOn_const (μ := volume) (hs := ?_)
      have hvol : volume (cube (fun j ↦ (d j : ℤ)) r) < ∞ := by
        dsimp only [cube]; rw [volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      exact hvol.ne
  have hF_bound : ∀ (m : ℕ) {r : ℝ} (hr : 1 ≤ r) (x : Fin V → ℝ), ‖F m r x‖ ≤ Dom x := by
    intro m r hr x
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    rw [Real.norm_eq_abs, abs_mul]
    have hvc_le : |((validCount m (dR r x) : ℝ) / (2 * (m : ℝ) + 1))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      have hcard_le : validCount m (dR r x) ≤ (Finset.Icc (-(m : ℤ)) m).card :=
        Finset.card_filter_le _ _
      rw [Int.card_Icc] at hcard_le
      have h2 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
      rw [h2] at hcard_le
      exact_mod_cast hcard_le
    have hep_le : |edgeProd (dR r x) r| ≤ Dom x := by
      dsimp [edgeProd, Dom]
      rw [Finset.abs_prod, ← Finset.union_sdiff_of_subset hTsub,
        Finset.prod_union disjoint_sdiff_self_right, mul_comm]
      have hC_nn : 0 ≤ C_out := Finset.prod_nonneg fun e _ ↦ (hMpos e).le
      refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hC_nn
      · dsimp only [C_out]; gcongr with e _
        conv_lhs => rw [← Sym2.mk_fst_out_snd_out e, sym2EdgeKernel_mk, Sym2.mk_fst_out_snd_out]
        exact hM e _
      · rw [← Finset.prod_attach T.edgeFinset
            (fun e ↦ |sym2EdgeKernel α ψ (mult e) r (Fin.cons 0 (dR r x)) e|)]
        gcongr with e _
        conv_lhs => rw [huv e, sym2EdgeKernel_mk, ← huv e]
        rw [show |((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (u e) : ℤ) : ℝ) -
            ((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (v e) : ℤ) : ℝ)| / r =
          |(((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (u e) : ℤ) : ℝ) -
            ((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (v e) : ℤ) : ℝ)) / r|
          by rw [abs_div, abs_of_pos hrpos], edgeKernel_abs hψ.even]
        have hclose : ∀ w : Fin (V + 1),
            |((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) w : ℤ) : ℝ) / r -
              Fin.cons (α := fun _ ↦ ℝ) 0 x w| ≤ 1 := fun w ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) w
          · simp only [Fin.cons_zero, Int.cast_zero, zero_div, sub_self, abs_zero, zero_le_one]
          · simp only [Fin.cons_succ, dR]
            have h1 : (⌊r * x j⌋ : ℝ) ≤ r * x j := Int.floor_le _
            have h2 : r * x j < (⌊r * x j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
            have hd1 : (⌊r * x j⌋ : ℝ) / r - x j ≤ 0 := by
              rw [sub_nonpos, div_le_iff₀ hrpos]; linarith
            have hd2 : -1 ≤ (⌊r * x j⌋ : ℝ) / r - x j := by
              have : -(1 : ℝ) ≤ -(1 / r) := neg_le_neg (div_le_self zero_le_one hr)
              have : -(1 / r) < (⌊r * x j⌋ : ℝ) / r - x j := by
                rw [lt_sub_iff_add_lt, neg_add_eq_sub, sub_lt_iff_lt_add, ← add_div,
                  lt_div_iff₀ hrpos]; linarith
              linarith
            exact abs_le.mpr ⟨hd2, hd1.trans zero_le_one⟩
        have hdiff_close : |(((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (u e) : ℤ) : ℝ) -
              ((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (v e) : ℤ) : ℝ)) / r -
              (Fin.cons (α := fun _ ↦ ℝ) 0 x (u e) -
                Fin.cons (α := fun _ ↦ ℝ) 0 x (v e))| ≤ 2 := by
          have heq : (((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (u e) : ℤ) : ℝ) -
                ((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (v e) : ℤ) : ℝ)) / r -
                (Fin.cons (α := fun _ ↦ ℝ) 0 x (u e) -
                  Fin.cons (α := fun _ ↦ ℝ) 0 x (v e)) =
              (((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (u e) : ℤ) : ℝ) / r -
                  Fin.cons (α := fun _ ↦ ℝ) 0 x (u e)) -
                (((Fin.cons (α := fun _ ↦ ℤ) 0 (dR r x) (v e) : ℤ) : ℝ) / r -
                  Fin.cons (α := fun _ ↦ ℝ) 0 x (v e)) := by ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith [hclose (u e), hclose (v e)])
        rw [← hΦ x e] at hdiff_close
        exact hD_le e _ _ hdiff_close
    calc |((validCount m (dR r x) : ℝ) / (2 * (m : ℝ) + 1))| * |edgeProd (dR r x) r|
        ≤ 1 * Dom x := mul_le_mul hvc_le hep_le (abs_nonneg _) zero_le_one
      _ = Dom x := one_mul _
  let L_base : Filter (ℕ × ℝ) :=
    Filter.comap (fun p : ℕ × ℝ ↦ ((p.1, p.2), p.2 / (p.1 : ℝ))) ((atTop ×ˢ atTop) ×ˢ 𝓝 0)
  have hL_tend : Tendsto (fun i ↦ (n i, R i)) l L_base :=
    tendsto_comap_iff.mpr ((hn.prodMk hR).prodMk hRN)
  have hL_n : Tendsto (fun p : ℕ × ℝ ↦ p.1) L_base atTop :=
    tendsto_fst.comp (tendsto_fst.comp tendsto_comap)
  have hL_R : Tendsto (fun p : ℕ × ℝ ↦ p.2) L_base atTop :=
    tendsto_snd.comp (tendsto_fst.comp tendsto_comap)
  have hL_RN : Tendsto (fun p : ℕ × ℝ ↦ p.2 / (p.1 : ℝ)) L_base (𝓝 0) :=
    tendsto_snd.comp tendsto_comap
  have hL_F : Tendsto (fun p : ℕ × ℝ ↦ ∫ x : Fin V → ℝ, F p.1 p.2 x) L_base
      (𝓝 (graphSpatialIntegral α ψ G mult)) := by
    rw [graphSpatialIntegral_def]
    refine tendsto_integral_filter_of_dominated_convergence Dom ?_ ?_ hDom_int ?_
    · filter_upwards [hL_R (eventually_ge_atTop 1)] with p hp1
      exact hF_meas p.1 (zero_lt_one.trans_le hp1)
    · filter_upwards [hL_R (eventually_ge_atTop 1)] with p hp1
      exact Eventually.of_forall fun x ↦ hF_bound p.1 hp1 x
    · refine Eventually.of_forall fun x ↦ ?_
      have hvc_lim : Tendsto (fun p : ℕ × ℝ ↦ (validCount p.1 (dR p.2 x) : ℝ) / (2 * (p.1 : ℝ) + 1))
          L_base (𝓝 1) := by
        let B : ℝ := ∑ j : Fin V, |x j| + 1
        have hBpos : 0 < B := by positivity
        have hlow_ev : ∀ᶠ p : ℕ × ℝ in L_base,
            1 - 2 * (p.2 * B + 1) / (2 * (p.1 : ℝ) + 1) ≤
              (validCount p.1 (dR p.2 x) : ℝ) / (2 * (p.1 : ℝ) + 1) ∧
            (validCount p.1 (dR p.2 x) : ℝ) / (2 * (p.1 : ℝ) + 1) ≤ 1 := by
          have hev1 : ∀ᶠ p : ℕ × ℝ in L_base, 1 ≤ p.2 := hL_R (eventually_ge_atTop 1)
          have hev2 : ∀ᶠ p : ℕ × ℝ in L_base, p.2 / (p.1 : ℝ) < (2 * B)⁻¹ :=
            hL_RN (gt_mem_nhds (inv_pos.mpr (by positivity)))
          have hev3 : ∀ᶠ p : ℕ × ℝ in L_base, (4 : ℕ) ≤ p.1 := hL_n (eventually_ge_atTop 4)
          filter_upwards [hev1, hev2, hev3] with p hp1 hp2 hp4
          have hp1_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by omega)
          have hd_bound : ∀ j : Fin V, |(dR p.2 x j : ℝ)| ≤ p.2 * B := fun j ↦ by
            have h1 : (⌊p.2 * x j⌋ : ℝ) ≤ p.2 * x j := Int.floor_le _
            have h2 : p.2 * x j - 1 < (⌊p.2 * x j⌋ : ℝ) := by
              linarith [Int.lt_floor_add_one (p.2 * x j)]
            have hxB : |x j| ≤ B - 1 := by
              have hle : |x j| ≤ ∑ k : Fin V, |x k| :=
                Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)
              dsimp [B]; linarith
            have hab : |(⌊p.2 * x j⌋ : ℝ)| ≤ p.2 * |x j| + 1 := abs_le.mpr
              ⟨by nlinarith [neg_abs_le (x j), zero_lt_one.trans_le hp1],
               by nlinarith [le_abs_self (x j), zero_lt_one.trans_le hp1]⟩
            calc |(dR p.2 x j : ℝ)| ≤ p.2 * |x j| + 1 := hab
              _ ≤ p.2 * (B - 1) + 1 := by gcongr
              _ ≤ p.2 * B := by nlinarith
          let K : ℕ := ⌈p.2 * B⌉₊
          have hK_le : (K : ℝ) < p.2 * B + 1 := Nat.ceil_lt_add_one (by positivity)
          have hKp : (K : ℝ) ≤ p.1 := by
            have hRB : p.2 * B < (p.1 : ℝ) / 2 := by
              rw [lt_div_iff₀ (by norm_num), mul_assoc]
              rw [div_lt_iff₀ hp1_pos] at hp2
              have h2B : 0 < 2 * B := by positivity
              have : p.2 * (2 * B) < p.1 := by
                calc p.2 * (2 * B) = 2 * B * p.2 := by ring
                  _ < 2 * B * ((2 * B)⁻¹ * p.1) := mul_lt_mul_of_pos_left hp2 h2B
                  _ = p.1 := by field_simp
              linarith
            have h4r : (4 : ℝ) ≤ p.1 := by exact_mod_cast hp4
            linarith
          have hK_nat : K ≤ p.1 := Nat.cast_le.mp hKp
          have hsub : Finset.Icc (-((p.1 - K : ℕ) : ℤ)) ((p.1 - K : ℕ) : ℤ) ⊆
              (Finset.Icc (-(p.1 : ℤ)) p.1).filter
                (fun s₀ ↦ ∀ j : Fin V, s₀ + dR p.2 x j ∈ Finset.Icc (-(p.1 : ℤ)) p.1) := by
            intro s₀ hs₀
            rw [Finset.mem_Icc] at hs₀
            have hK_ceil : ∀ j : Fin V, |(dR p.2 x j)| ≤ (K : ℤ) := fun j ↦ by
              have := (hd_bound j).trans (Nat.le_ceil (p.2 * B))
              exact_mod_cast this
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, fun j ↦ Finset.mem_Icc.mpr ?_⟩
            have hj := abs_le.mp (hK_ceil j)
            omega
          have hcard_ge : 2 * (p.1 - K : ℕ) + 1 ≤ validCount p.1 (dR p.2 x) := by
            have h1 := Finset.card_le_card hsub
            rw [Int.card_Icc] at h1
            have h2 :
                (((p.1 - K : ℕ) : ℤ) + 1 - -((p.1 - K : ℕ) : ℤ)).toNat = 2 * (p.1 - K) + 1 := by
              omega
            rw [h2] at h1; exact h1
          have hcard_le : validCount p.1 (dR p.2 x) ≤ 2 * p.1 + 1 := by
            have h1 := Finset.card_filter_le (Finset.Icc (-(p.1 : ℤ)) p.1)
              (fun s₀ ↦ ∀ j : Fin V, s₀ + dR p.2 x j ∈ Finset.Icc (-(p.1 : ℤ)) p.1)
            rw [Int.card_Icc] at h1
            have h2 : ((p.1 : ℤ) + 1 - -(p.1 : ℤ)).toNat = 2 * p.1 + 1 := by omega
            rwa [h2] at h1
          constructor
          · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
            have hK_real : (2 * ((p.1 - K : ℕ) : ℝ) + 1) ≤ (validCount p.1 (dR p.2 x) : ℝ) := by
              exact_mod_cast hcard_ge
            have hcast_sub : ((p.1 - K : ℕ) : ℝ) = (p.1 : ℝ) - (K : ℝ) := Nat.cast_sub hK_nat
            rw [hcast_sub] at hK_real
            nlinarith
          · rw [div_le_one (by positivity)]; exact_mod_cast hcard_le
        have h_err : Tendsto (fun p : ℕ × ℝ ↦ 1 - 2 * (p.2 * B + 1) / (2 * (p.1 : ℝ) + 1))
            L_base (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          have hnum : Tendsto (fun p : ℕ × ℝ ↦ 2 * (p.2 / (p.1 : ℝ) * B + 1 / (p.1 : ℝ)))
              L_base (𝓝 (2 * (0 * B + 0))) :=
            tendsto_const_nhds.mul ((hL_RN.mul tendsto_const_nhds).add
              (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL_n)))
          have hden : Tendsto (fun p : ℕ × ℝ ↦ 2 + 1 / (p.1 : ℝ)) L_base (𝓝 (2 + 0)) :=
            tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL_n))
          have hdiv : Tendsto (fun p : ℕ × ℝ ↦ 2 * (p.2 * B + 1) / (2 * (p.1 : ℝ) + 1))
              L_base (𝓝 (2 * (0 * B + 0) / (2 + 0))) := by
            refine (hnum.div hden (by norm_num)).congr' ?_
            filter_upwards [hL_n (eventually_ge_atTop 1)] with p hp1
            have hp_pos : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hp1)
            change (2 * (p.2 / (p.1 : ℝ) * B + 1 / (p.1 : ℝ))) / (2 + 1 / (p.1 : ℝ)) = _
            field_simp
          simpa using hdiv
        rw [sub_zero] at h_err
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_err tendsto_const_nhds
          (hlow_ev.mono fun _ h ↦ h.1) (hlow_ev.mono fun _ h ↦ h.2)
      have hep_lim : Tendsto (fun p : ℕ × ℝ ↦ edgeProd (dR p.2 x) p.2) L_base
          (𝓝 (∏ e ∈ G.edgeFinset, sym2RealEdgeKernel α ψ (mult e) (Fin.cons 0 x) e)) := by
        refine tendsto_finsetProd G.edgeFinset fun e _ ↦ ?_
        rw [← Sym2.mk_fst_out_snd_out e]
        simp_rw [sym2EdgeKernel_mk, sym2RealEdgeKernel_mk, Sym2.mk_fst_out_snd_out]
        refine (continuous_edgeKernel hψ.continuous α (mult e)).continuousAt.tendsto.comp ?_
        have hcoord : ∀ w : Fin (V + 1),
            Tendsto (fun p : ℕ × ℝ ↦
                ((Fin.cons (α := fun _ ↦ ℤ) 0 (dR p.2 x) w : ℤ) : ℝ) / p.2)
              L_base (𝓝 (Fin.cons (α := fun _ ↦ ℝ) 0 x w)) := fun w ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) w
          · simp only [Fin.cons_zero, Int.cast_zero, zero_div]; exact tendsto_const_nhds
          · have hclose : ∀ᶠ p : ℕ × ℝ in L_base,
                x j - 1 / p.2 ≤ ((dR p.2 x j : ℤ) : ℝ) / p.2 ∧
                ((dR p.2 x j : ℤ) : ℝ) / p.2 ≤ x j := by
              filter_upwards [hL_R (eventually_ge_atTop 1)] with p hp1
              have hp_pos : 0 < p.2 := zero_lt_one.trans_le hp1
              constructor
              · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp_pos, mul_comm]
                linarith [Int.lt_floor_add_one (p.2 * x j)]
              · rw [div_le_iff₀ hp_pos, mul_comm]; exact Int.floor_le (p.2 * x j)
            have hlow : Tendsto (fun p : ℕ × ℝ ↦ x j - 1 / p.2) L_base (𝓝 (x j - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hL_R)
            rw [sub_zero] at hlow
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
              (hclose.mono fun _ h ↦ h.1) (hclose.mono fun _ h ↦ h.2)
        have hdiff := (Continuous.continuousAt continuous_abs).tendsto.comp
          ((hcoord e.out.1).sub (hcoord e.out.2))
        refine hdiff.congr' ?_
        filter_upwards [hL_R (eventually_ge_atTop 1)] with p hp1
        dsimp [Function.comp]
        rw [← sub_div, abs_div, abs_of_pos (zero_lt_one.trans_le hp1)]
      simpa using hvc_lim.mul hep_lim
  exact (hL_F.comp hL_tend).congr' (by
    filter_upwards [hR (eventually_ge_atTop 1)] with i hi1
    exact hF_int_eq (n i) (zero_lt_one.trans_le hi1))

/-- Connected-graph lattice Riemann-sum convergence for injective vertex embeddings `Fin (V + 1) ↪
Set.Icc (-n) n`. -/
theorem tendsto_connectedGraph_embedding_sum_div {V : ℕ}
    (G : SimpleGraph (Fin (V + 1))) [Fintype G.edgeSet] (hG : G.Connected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (mult : Sym2 (Fin (V + 1)) → ℕ)
    (hmom : ∀ e ∈ G.edgeSet, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ((2 * (n i : ℝ) + 1) * (R i) ^ V)⁻¹ *
      ∑ s : (Fin (V + 1) ↪ Set.Icc (-(n i : ℤ)) (n i)),
        ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e)
      l (𝓝 (graphSpatialIntegral α ψ G mult)) := by
  classical
  have hunr := tendsto_connectedGraph_sum_div G hG hψ mult hmom hn hR hRN
  have hdiff_zero : Tendsto (fun i ↦
      ((2 * (n i : ℝ) + 1) * (R i) ^ V)⁻¹ *
        (∑ s : (Fin (V + 1) → Set.Icc (-(n i : ℤ)) (n i)),
          ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e -
         ∑ s : (Fin (V + 1) ↪ Set.Icc (-(n i : ℤ)) (n i)),
          ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e))
      l (𝓝 0) := by
    cases V with
    | zero =>
      refine tendsto_const_nhds.congr (fun i ↦ ?_)
      let e0 : (Fin 1 ↪ Set.Icc (-(n i : ℤ)) (n i)) ≃ (Fin 1 → Set.Icc (-(n i : ℤ)) (n i)) :=
        { toFun := fun f ↦ f
          invFun := fun f ↦ ⟨f, fun _ _ _ ↦ Subsingleton.elim _ _⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have heq : (∑ s : Fin 1 → Set.Icc (-(n i : ℤ)) (n i),
            ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e) =
          ∑ s : Fin 1 ↪ Set.Icc (-(n i : ℤ)) (n i),
            ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e :=
        (Fintype.sum_equiv e0 _ _ (fun _ ↦ rfl)).symm
      rw [heq, sub_self, mul_zero]
    | succ V' =>
      obtain ⟨C, _, hC⟩ := exists_sum_nonInj_connectedGraph_abs_edgeKernel_le G hG hψ mult hmom
      have hbound : ∀ᶠ i in l,
          ‖((2 * (n i : ℝ) + 1) * (R i) ^ (V' + 1))⁻¹ *
            (∑ s : (Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i)),
              ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e -
             ∑ s : (Fin (V' + 2) ↪ Set.Icc (-(n i : ℤ)) (n i)),
              ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e)‖ ≤
            C / R i := by
        filter_upwards [hR (eventually_ge_atTop 1)] with i hi1
        have hi_pos : 0 < R i := zero_lt_one.trans_le hi1
        have hsplit :
            (∑ s : (Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i)),
              ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e) -
            (∑ s : (Fin (V' + 2) ↪ Set.Icc (-(n i : ℤ)) (n i)),
              ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) ↦
                ¬Function.Injective s),
              ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e := by
          let eInj : (Fin (V' + 2) ↪ Set.Icc (-(n i : ℤ)) (n i)) ≃
              {s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) // Function.Injective s} :=
            { toFun := fun f ↦ ⟨f, f.injective⟩
              invFun := fun s ↦ ⟨s.1, s.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have heq : (∑ s : Fin (V' + 2) ↪ Set.Icc (-(n i : ℤ)) (n i),
                ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e) =
              ∑ s : {s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) // Function.Injective s},
                ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s.1 v : ℤ)) e :=
            Fintype.sum_equiv eInj _ _ (fun _ ↦ rfl)
          have hsub : (∑ s : {s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) //
                Function.Injective s},
                ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s.1 v : ℤ)) e) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) ↦
                  Function.Injective s),
                ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e := by
            rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s : Fin (V' + 2) →
              Set.Icc (-(n i : ℤ)) (n i) ↦ Function.Injective s))]
            refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ ↦ ?_)) _ _ (fun _ ↦ rfl)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum_add := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) ↦ Function.Injective s)
            (fun s ↦ ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e)
          rw [heq, hsub]; linarith
        rw [hsplit, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        have habs_sum :
            |∑ s ∈ Finset.univ.filter (fun s : Fin (V' + 2) → Set.Icc (-(n i : ℤ)) (n i) ↦
                ¬Function.Injective s),
              ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (R i) (fun v ↦ (s v : ℤ)) e| ≤
            C * (2 * (n i : ℝ) + 1) * (R i) ^ V' :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by
            simpa only [Finset.abs_prod] using hC (n i) hi1)
        calc ((2 * (n i : ℝ) + 1) * (R i) ^ (V' + 1))⁻¹ * |∑ s ∈ _, _|
            ≤ ((2 * (n i : ℝ) + 1) * (R i) ^ (V' + 1))⁻¹ * (C * (2 * (n i : ℝ) + 1) * (R i) ^ V') :=
              mul_le_mul_of_nonneg_left habs_sum (by positivity)
          _ = C / R i := by
              have h1 : (2 * (n i : ℝ) + 1) ≠ 0 := by positivity
              have h2 : R i ≠ 0 := hi_pos.ne'
              rw [pow_succ]; field_simp
      have hCR : Tendsto (fun i ↦ C / R i) l (𝓝 0) :=
        tendsto_const_nhds.div_atTop hR
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCR
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  have hsub := hunr.sub hdiff_zero
  rw [sub_zero] at hsub
  exact hsub.congr fun i ↦ by ring

/-! #### 3(d). Specializations to single-edge, triangle, double-triangle, and quadrangle graphs -/

private lemma integral_finTwo_eq {f : ℝ → ℝ → ℝ}
    (hf : Integrable (fun x : Fin 2 → ℝ ↦ f (x 0) (x 1))) :
    (∫ x : Fin 2 → ℝ, f (x 0) (x 1)) = ∫ x₀ : ℝ, ∫ x₁ : ℝ, f x₀ x₁ := by
  have hf_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) (volume.prod volume) :=
    ((volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.integrable_comp_of_integrable hf).congr
      (Eventually.of_forall fun p ↦ by simp)
  rw [← (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.integral_comp']
  have h1 : (∫ x : ℝ × ℝ, f ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm x 0)
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm x 1)) =
      ∫ p : ℝ × ℝ, f p.1 p.2 ∂volume.prod volume :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by simp)
  rw [h1, integral_prod _ hf_prod]

private lemma integral_finThree_eq {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Integrable (fun x : Fin 3 → ℝ ↦ f (x 0) (x 1) (x 2))) :
    (∫ x : Fin 3 → ℝ, f (x 0) (x 1) (x 2)) = ∫ x₀ : ℝ, ∫ x₁ : ℝ, ∫ x₂ : ℝ, f x₀ x₁ x₂ := by
  let e1 : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))).comp
      (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0)
  have h0 : ∀ p : ℝ × ℝ × ℝ, (e.symm p) 0 = p.1 := fun p ↦ rfl
  have h1c : ∀ p : ℝ × ℝ × ℝ, (e.symm p) 1 = p.2.1 := fun p ↦ by
    dsimp [e, e1, e2]; rfl
  have h2c : ∀ p : ℝ × ℝ × ℝ, (e.symm p) 2 = p.2.2 := fun p ↦ by
    dsimp [e, e1, e2]; rfl
  have hf_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ f p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume)) :=
    (hmp.symm.integrable_comp_of_integrable hf).congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp]; rw [h0, h1c, h2c])
  rw [← hmp.symm.integral_comp']
  have h1 : (∫ p : ℝ × (ℝ × ℝ), f ((e.symm p) 0) ((e.symm p) 1) ((e.symm p) 2)
      ∂volume.prod (volume.prod volume)) =
      ∫ p : ℝ × (ℝ × ℝ), f p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only; rw [h0, h1c, h2c])
  rw [h1, integral_prod _ hf_prod]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_prod_iff hf_prod.aestronglyMeasurable).mp hf_prod |>.1] with x₀ hx₀
  exact integral_prod _ hx₀

private lemma integrable_finThree_triple {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {m₁ m₂ m₃ : ℕ}
    (hm₁ : α = 0 ∨ m₁ = 0 ∨ HasAllProfileMoments ψ)
    (hm₂ : α = 0 ∨ m₂ = 0 ∨ HasAllProfileMoments ψ)
    (hm₃ : α = 0 ∨ m₃ = 0 ∨ HasAllProfileMoments ψ) :
    Integrable (fun x : Fin 3 → ℝ ↦
      |edgeKernel α ψ m₁ (-x 0)| *
        |edgeKernel α ψ m₂ (x 0 - x 1)| * |edgeKernel α ψ m₃ (x 2)|) := by
  have hi1 := (integrable_edgeKernel_of_cases hψ hm₁).norm
  have hi2 := (integrable_edgeKernel_of_cases hψ hm₂).norm
  have hi3 := (integrable_edgeKernel_of_cases hψ hm₃).norm
  have hprod : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
      |edgeKernel α ψ m₁ p.1.1| * |edgeKernel α ψ m₂ p.1.2| * |edgeKernel α ψ m₃ p.2|)
      ((volume.prod volume).prod volume) := (hi1.mul_prod hi2).mul_prod hi3
  let S : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p ↦ ((-p.1.1, p.1.1 - p.1.2), p.2)
  have hS12 : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).skew_product (measurable_fst.sub measurable_snd)
      (ae_of_all _ fun x₀ ↦ by
        have h : MeasurePreserving (fun y : ℝ ↦ x₀ - y) volume volume :=
          (measurePreserving_add_left volume x₀).comp (Measure.measurePreserving_neg volume)
        exact h.map_eq)
  have hS : MeasurePreserving S
      ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
    hS12.prod (MeasurePreserving.id volume)
  let e1 : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  let e3 : (Fin 3 → ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) :=
    (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)).trans
      MeasurableEquiv.prodAssoc.symm
  have hmp3 : MeasurePreserving e3 volume ((volume.prod volume).prod volume) :=
    (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm.comp
      (((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))).comp
        (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0))
  have he3_eq : ∀ x : Fin 3 → ℝ, e3 x = ((x 0, x 1), x 2) := fun x ↦ by
    dsimp [e3, e1, e2]; rfl
  exact ((hS.comp hmp3).integrable_comp_of_integrable hprod).congr
    (Eventually.of_forall fun x ↦ by dsimp [Function.comp]; rw [he3_eq])

/-- Specialization of `graphSpatialIntegral` to a single edge on 2 vertices. -/
theorem graphSpatialIntegral_singleEdge (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (m : ℕ) :
    graphSpatialIntegral α ψ (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ m) =
      profileMomentAlpha α ψ m := by
  have he : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; rcases e with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [Sym2.eq_swap]
  rw [graphSpatialIntegral_def, he, profileMomentAlpha_def]
  simp_rw [Finset.prod_singleton, sym2RealEdgeKernel_mk_even α hψ]
  have hrew : (fun x : Fin 1 → ℝ ↦ edgeKernel α ψ m
      (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 1)) =
      fun x : Fin 1 → ℝ ↦ edgeKernel α ψ m (x 0) := by
    ext x; change edgeKernel α ψ m (0 - x 0) = _; simp [edgeKernel_neg hψ]
  rw [hrew, ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun t : ℝ ↦ edgeKernel α ψ m t)]
  rfl

private lemma cycleGraph3_edgeFinset :
    (SimpleGraph.cycleGraph 3).edgeFinset = {s(0, 1), s(1, 2), s(0, 2)} := by
  ext e; rcases e with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> decide

/-- Specialization of `graphSpatialIntegral` to a 3-cycle (`SimpleGraph.cycleGraph 3`). -/
theorem graphSpatialIntegral_triangle {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (k : ℕ)
    (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    graphSpatialIntegral α ψ (SimpleGraph.cycleGraph 3) (fun _ ↦ k) =
      triangleSpatialIntegral α ψ k := by
  rw [graphSpatialIntegral_def, cycleGraph3_edgeFinset]
  have h1 : s(0, 1) ∉ ({s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  have h2 : s(1, 2) ∉ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  simp_rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton,
    sym2RealEdgeKernel_mk_even α hψ.even]
  have hrew : (fun x : Fin 2 → ℝ ↦
      edgeKernel α ψ k (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 1) *
        (edgeKernel α ψ k (Fin.cons (α := fun _ ↦ ℝ) 0 x 1 - Fin.cons (α := fun _ ↦ ℝ) 0 x 2) *
          edgeKernel α ψ k
            (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 2))) =
      fun x : Fin 2 → ℝ ↦ edgeKernel α ψ k (-(x 0)) * edgeKernel α ψ k (x 0 - x 1) *
        edgeKernel α ψ k (x 1) := by
    ext x
    change edgeKernel α ψ k (0 - x 0) *
      (edgeKernel α ψ k (x 0 - x 1) * edgeKernel α ψ k (0 - x 1)) = _
    simp [edgeKernel_neg hψ.even]; ring
  rw [hrew]
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le α ψ k
  have hint := integrable_edgeKernel_of_cases hψ hmom
  have hc := continuous_edgeKernel hψ.continuous α k
  have hf_int : Integrable (fun x : Fin 2 → ℝ ↦
      edgeKernel α ψ k (-(x 0)) * edgeKernel α ψ k (x 0 - x 1) * edgeKernel α ψ k (x 1)) := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ |edgeKernel α ψ k (-p.1)| * |edgeKernel α ψ k p.2|)
        (volume.prod volume) := hint.comp_neg.norm.mul_prod hint.norm
    have hmp := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
    have hae : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦
        edgeKernel α ψ k (-(x 0)) * edgeKernel α ψ k (x 0 - x 1) * edgeKernel α ψ k (x 1))
        volume :=
      (((hc.comp (continuous_apply 0).neg).mul
        (hc.comp ((continuous_apply 0).sub (continuous_apply 1)))).mul
          (hc.comp (continuous_apply 1))).aestronglyMeasurable
    refine ((hmp.integrable_comp_of_integrable hprod).const_mul M).mono' hae
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |edgeKernel α ψ k (-x 0)| * |edgeKernel α ψ k (x 0 - x 1)| * |edgeKernel α ψ k (x 1)|
        ≤ |edgeKernel α ψ k (-x 0)| * M * |edgeKernel α ψ k (x 1)| := by gcongr; exact hM _
      _ = M * (|edgeKernel α ψ k (-x 0)| * |edgeKernel α ψ k (x 1)|) := by ring
  rw [integral_finTwo_eq (f := fun x₀ x₁ ↦ edgeKernel α ψ k (-x₀) *
    edgeKernel α ψ k (x₀ - x₁) * edgeKernel α ψ k x₁) hf_int, triangleSpatialIntegral_def]

/-- The 5-edge double-triangle graph on 4 vertices obtained by removing the diagonal `s(0, 2)`
from `K₄`. -/
def doubleTriangleGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel doubleTriangleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 2)))

/-- `doubleTriangleGraph` is connected. -/
theorem doubleTriangleGraph_connected : doubleTriangleGraph.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  have h0 : ∀ w : Fin 4, doubleTriangleGraph.Reachable 0 w := by
    intro w; fin_cases w
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨by decide, by decide⟩
    · exact (SimpleGraph.Adj.reachable (G := doubleTriangleGraph) ⟨by decide, by decide⟩).trans
        (SimpleGraph.Adj.reachable ⟨by decide, by decide⟩ : doubleTriangleGraph.Reachable 1 2)
    · exact SimpleGraph.Adj.reachable ⟨by decide, by decide⟩
  exact (h0 u).symm.trans (h0 v)

/-- Edge multiplicity assignment on `doubleTriangleGraph`: multiplicity `2` on the shared central
edge `s(1, 3)` and `1` on the four outer edges. -/
def doubleTriangleMult (e : Sym2 (Fin 4)) : ℕ :=
  if e = s(1, 3) then 2 else 1

/-- Definitional unfolding of `doubleTriangleMult`. -/
theorem doubleTriangleMult_def (e : Sym2 (Fin 4)) :
    doubleTriangleMult e = if e = s(1, 3) then 2 else 1 := rfl

private lemma doubleTriangleGraph_edgeFinset :
    doubleTriangleGraph.edgeFinset = {s(0, 1), s(1, 2), s(1, 3), s(2, 3), s(0, 3)} := by
  ext e; rcases e with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> decide

/-- Specialization of `graphSpatialIntegral` to `doubleTriangleGraph` and `doubleTriangleMult`. -/
theorem graphSpatialIntegral_doubleTriangle {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    graphSpatialIntegral α ψ doubleTriangleGraph doubleTriangleMult =
      doubleTriangleSpatialIntegral α ψ := by
  have hm1 : α = 0 ∨ 1 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hm2 : α = 0 ∨ 2 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  rw [graphSpatialIntegral_def, doubleTriangleGraph_edgeFinset,
    doubleTriangleSpatialIntegral_eq_tripleIntegral hψ hmom]
  have h1 : s(0, 1) ∉ ({s(1, 2), s(1, 3), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h2 : s(1, 2) ∉ ({s(1, 3), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h3 : s(1, 3) ∉ ({s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h4 : s(2, 3) ∉ ({s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  simp_rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
    Finset.prod_insert h4, Finset.prod_singleton, sym2RealEdgeKernel_mk_even α hψ.even]
  have hm_eq : doubleTriangleMult s(0, 1) = 1 ∧ doubleTriangleMult s(1, 2) = 1 ∧
      doubleTriangleMult s(1, 3) = 2 ∧ doubleTriangleMult s(2, 3) = 1 ∧
      doubleTriangleMult s(0, 3) = 1 := by decide
  obtain ⟨e01, e12, e13, e23, e03⟩ := hm_eq
  rw [e01, e12, e13, e23, e03]
  have hrew : (fun x : Fin 3 → ℝ ↦ edgeKernel α ψ 1
      (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 1) *
      (edgeKernel α ψ 1 (Fin.cons (α := fun _ ↦ ℝ) 0 x 1 - Fin.cons (α := fun _ ↦ ℝ) 0 x 2) *
        (edgeKernel α ψ 2 (Fin.cons (α := fun _ ↦ ℝ) 0 x 1 - Fin.cons (α := fun _ ↦ ℝ) 0 x 3) *
          (edgeKernel α ψ 1 (Fin.cons (α := fun _ ↦ ℝ) 0 x 2 - Fin.cons (α := fun _ ↦ ℝ) 0 x 3) *
            edgeKernel α ψ 1
              (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 3))))) =
      fun x : Fin 3 → ℝ ↦ edgeKernel α ψ 1 (-(x 0)) * edgeKernel α ψ 1 (x 0 - x 1) *
        edgeKernel α ψ 2 (x 0 - x 2) * edgeKernel α ψ 1 (x 1 - x 2) * edgeKernel α ψ 1 (x 2) := by
    ext x
    change edgeKernel α ψ 1 (0 - x 0) * (edgeKernel α ψ 1 (x 0 - x 1) *
      (edgeKernel α ψ 2 (x 0 - x 2) * (edgeKernel α ψ 1 (x 1 - x 2) *
        edgeKernel α ψ 1 (0 - x 2)))) = _
    simp [edgeKernel_neg hψ.even]; ring
  rw [hrew]
  obtain ⟨M1, hM10, hM1⟩ := exists_abs_edgeKernel_le α ψ 1
  obtain ⟨M2, hM20, hM2⟩ := exists_abs_edgeKernel_le α ψ 2
  have hc1 := continuous_edgeKernel hψ.continuous α 1
  have hc2 := continuous_edgeKernel hψ.continuous α 2
  have hf_int : Integrable (fun x : Fin 3 → ℝ ↦
      edgeKernel α ψ 1 (-x 0) * edgeKernel α ψ 1 (x 0 - x 1) * edgeKernel α ψ 2 (x 0 - x 2) *
        edgeKernel α ψ 1 (x 1 - x 2) * edgeKernel α ψ 1 (x 2)) := by
    refine ((integrable_finThree_triple hψ hm1 hm1 hm1).const_mul (M2 * M1)).mono'
      ((((((hc1.comp (continuous_apply 0).neg).mul
        (hc1.comp ((continuous_apply 0).sub (continuous_apply 1)))).mul
          (hc2.comp ((continuous_apply 0).sub (continuous_apply 2)))).mul
            (hc1.comp ((continuous_apply 1).sub (continuous_apply 2)))).mul
              (hc1.comp (continuous_apply 2))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [abs_mul]
    have h12 := mul_le_mul (hM2 (x 0 - x 2)) (hM1 (x 1 - x 2)) (abs_nonneg _) hM20.le
    calc |edgeKernel α ψ 1 (-x 0)| * |edgeKernel α ψ 1 (x 0 - x 1)| *
          |edgeKernel α ψ 2 (x 0 - x 2)| *
          |edgeKernel α ψ 1 (x 1 - x 2)| * |edgeKernel α ψ 1 (x 2)|
        = (|edgeKernel α ψ 2 (x 0 - x 2)| * |edgeKernel α ψ 1 (x 1 - x 2)|) *
          (|edgeKernel α ψ 1 (-x 0)| * |edgeKernel α ψ 1 (x 0 - x 1)| *
            |edgeKernel α ψ 1 (x 2)|) := by
          ring
      _ ≤ (M2 * M1) *
          (|edgeKernel α ψ 1 (-x 0)| * |edgeKernel α ψ 1 (x 0 - x 1)| *
            |edgeKernel α ψ 1 (x 2)|) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
  exact integral_finThree_eq (f := fun x₀ x₁ x₂ ↦
    edgeKernel α ψ 1 (-x₀) * edgeKernel α ψ 1 (x₀ - x₁) * edgeKernel α ψ 2 (x₀ - x₂) *
      edgeKernel α ψ 1 (x₁ - x₂) * edgeKernel α ψ 1 x₂) hf_int

private lemma cycleGraph4_edgeFinset :
    (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(0, 3)} := by
  ext e; rcases e with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> decide

/-- Specialization of `graphSpatialIntegral` to a 4-cycle (`SimpleGraph.cycleGraph 4`). -/
theorem graphSpatialIntegral_quadrangle {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    graphSpatialIntegral 0 ψ (SimpleGraph.cycleGraph 4) (fun _ ↦ 0) =
      quadrangleSpatialIntegral ψ := by
  rw [graphSpatialIntegral_def, cycleGraph4_edgeFinset, quadrangleSpatialIntegral_def]
  have h1 : s(0, 1) ∉ ({s(1, 2), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h2 : s(1, 2) ∉ ({s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  have h3 : s(2, 3) ∉ ({s(0, 3)} : Finset (Sym2 (Fin 4))) := by decide
  simp_rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
    Finset.prod_singleton, sym2RealEdgeKernel_mk_even 0 hψ.even]
  have hrew : (fun x : Fin 3 → ℝ ↦ edgeKernel 0 ψ 0
      (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 1) *
      (edgeKernel 0 ψ 0 (Fin.cons (α := fun _ ↦ ℝ) 0 x 1 - Fin.cons (α := fun _ ↦ ℝ) 0 x 2) *
        (edgeKernel 0 ψ 0 (Fin.cons (α := fun _ ↦ ℝ) 0 x 2 - Fin.cons (α := fun _ ↦ ℝ) 0 x 3) *
          edgeKernel 0 ψ 0
            (Fin.cons (α := fun _ ↦ ℝ) 0 x 0 - Fin.cons (α := fun _ ↦ ℝ) 0 x 3)))) =
      fun x : Fin 3 → ℝ ↦ edgeKernel 0 ψ 0 (-(x 0)) * edgeKernel 0 ψ 0 (x 0 - x 1) *
        edgeKernel 0 ψ 0 (x 1 - x 2) * edgeKernel 0 ψ 0 (x 2) := by
    ext x
    change edgeKernel 0 ψ 0 (0 - x 0) * (edgeKernel 0 ψ 0 (x 0 - x 1) *
      (edgeKernel 0 ψ 0 (x 1 - x 2) * edgeKernel 0 ψ 0 (0 - x 2))) = _
    simp [edgeKernel_neg hψ.even]; ring
  rw [hrew]
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le 0 ψ 0
  have hc0 := continuous_edgeKernel hψ.continuous 0 0
  have hf_int : Integrable (fun x : Fin 3 → ℝ ↦
      edgeKernel 0 ψ 0 (-x 0) * edgeKernel 0 ψ 0 (x 0 - x 1) *
        edgeKernel 0 ψ 0 (x 1 - x 2) * edgeKernel 0 ψ 0 (x 2)) := by
    refine ((integrable_finThree_triple hψ (m₁ := 0) (m₂ := 0) (m₃ := 0)
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).const_mul M).mono'
      (((((hc0.comp (continuous_apply 0).neg).mul
        (hc0.comp ((continuous_apply 0).sub (continuous_apply 1)))).mul
          (hc0.comp ((continuous_apply 1).sub (continuous_apply 2)))).mul
            (hc0.comp (continuous_apply 2))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [abs_mul]
    calc |edgeKernel 0 ψ 0 (-x 0)| * |edgeKernel 0 ψ 0 (x 0 - x 1)| *
          |edgeKernel 0 ψ 0 (x 1 - x 2)| * |edgeKernel 0 ψ 0 (x 2)|
        = |edgeKernel 0 ψ 0 (x 1 - x 2)| *
          (|edgeKernel 0 ψ 0 (-x 0)| * |edgeKernel 0 ψ 0 (x 0 - x 1)| *
            |edgeKernel 0 ψ 0 (x 2)|) := by
          ring
      _ ≤ M * (|edgeKernel 0 ψ 0 (-x 0)| * |edgeKernel 0 ψ 0 (x 0 - x 1)| *
          |edgeKernel 0 ψ 0 (x 2)|) :=
          mul_le_mul_of_nonneg_right (hM _) (by positivity)
  exact integral_finThree_eq (f := fun x₀ x₁ x₂ ↦
    edgeKernel 0 ψ 0 (-x₀) * edgeKernel 0 ψ 0 (x₀ - x₁) *
      edgeKernel 0 ψ 0 (x₁ - x₂) * edgeKernel 0 ψ 0 x₂) hf_int

end Papers.arxiv_2407_11667
