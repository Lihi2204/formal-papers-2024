module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01682.CutsAndUnderlying

import Papers.arxiv_2410_01682.TwoCutExcess
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concluding Remarks: Cut-Surplus Conjectures and Lifting Reductions (Section 6)

This module formalizes Section 6 (*Concluding remarks*, lines 601–619) of Eero Räty and István
Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under standard Lean axioms:

1. The Räty–Tomon induced degree-only `3`-multigraph cut-surplus conjecture
   (`RatyTomonDegreeSurplusConjecture`), together with its definition, full-vertex specialization
   (`ratyTomonDegreeSurplusConjecture_self`), and finite-model / universe-polymorphic
   equivalences (`ratyTomonDegreeSurplusConjecture_iff_fin`,
   `ratyTomonDegreeSurplusConjecture_iff_forall_type`).
2. Bridges connecting `TauCeti.UniformHypergraph.CFKSCutSurplusConjecture` and
   `TauCeti.UniformHypergraph.LinearCutSurplusConjecture` to `MultiHypergraph` formulations
   (`cfksCutSurplusConjecture_iff_toMultiHypergraph`,
   `linearCutSurplusConjecture_iff_maxPairCodegree_le_one`,
   `cfks_linear_bound_of_linearCutSurplusConjecture`).
3. Iterated `underlying` lifting of `m ^ α` (`0 ≤ α`) surplus lower bounds from `3`-uniform to
   `r`-uniform multi-hypergraphs (`exists_const_surplus_self_ge_rpow_of_three_uniform`,
   `exists_const_surplus_pred_ge_rpow_of_three_uniform`) and the deduction from
   `RatyTomonDegreeSurplusConjecture` to the `m ^ (2 / 3)` surplus bound for `r ≥ 3` and
   `k ∈ {r - 1, r}` (`exists_const_surplus_three_ge_rpow_two_thirds_of_ratyTomon`,
   `cfks_rk_of_ratyTomonDegreeSurplusConjecture`).

## Main declarations

- `Papers.arxiv_2410_01682.RatyTomonDegreeSurplusConjecture`,
  `Papers.arxiv_2410_01682.ratyTomonDegreeSurplusConjecture_def`,
  `Papers.arxiv_2410_01682.ratyTomonDegreeSurplusConjecture_iff`,
  `Papers.arxiv_2410_01682.ratyTomonDegreeSurplusConjecture_self`,
  `Papers.arxiv_2410_01682.ratyTomonDegreeSurplusConjecture_iff_fin`,
  `Papers.arxiv_2410_01682.ratyTomonDegreeSurplusConjecture_iff_forall_type`
- `Papers.arxiv_2410_01682.cfksCutSurplusConjecture_iff_toMultiHypergraph`,
  `Papers.arxiv_2410_01682.linearCutSurplusConjecture_iff_maxPairCodegree_le_one`,
  `Papers.arxiv_2410_01682.cfks_linear_bound_of_linearCutSurplusConjecture`
- `Papers.arxiv_2410_01682.exists_const_surplus_self_ge_rpow_of_three_uniform`,
  `Papers.arxiv_2410_01682.exists_const_surplus_pred_ge_rpow_of_three_uniform`,
  `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_rpow_two_thirds_of_ratyTomon`,
  `Papers.arxiv_2410_01682.cfks_rk_of_ratyTomonDegreeSurplusConjecture`

## Source correspondence

- `main.tex`, Section 6 (*Concluding remarks*, lines 601–619):
  - Line 603 (`CFKS` `k ∈ {r - 1, r}` reduction):
    `exists_const_surplus_self_ge_rpow_of_three_uniform`,
    `exists_const_surplus_pred_ge_rpow_of_three_uniform`,
    `exists_const_surplus_three_ge_rpow_two_thirds_of_ratyTomon`,
    `cfks_rk_of_ratyTomonDegreeSurplusConjecture`.
  - First unnumbered conjecture (lines 605–607): `RatyTomonDegreeSurplusConjecture`,
    `ratyTomonDegreeSurplusConjecture_self`, `ratyTomonDegreeSurplusConjecture_iff_fin`,
    `ratyTomonDegreeSurplusConjecture_iff_forall_type`.
  - Second unnumbered conjecture (lines 611–613):
    `TauCeti.UniformHypergraph.CFKSCutSurplusConjecture`,
    `cfksCutSurplusConjecture_iff_toMultiHypergraph`.
  - Third unnumbered conjecture (lines 617–619):
    `TauCeti.UniformHypergraph.LinearCutSurplusConjecture`,
    `linearCutSurplusConjecture_iff_maxPairCodegree_le_one`,
    `cfks_linear_bound_of_linearCutSurplusConjecture`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_01682

section ConcludingRemarks

/-- Conjecture of Räty and Tomon that there exists `C > 0` such that every `3`-uniform
multi-hypergraph `H` and `S ⊆ H.verts` satisfy
`C * (#(H.induce S).edges / √(H.induce S).maxDegree) ≤ H.surplus 3 3`. -/
@[expose]
def RatyTomonDegreeSurplusConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} (H : MultiHypergraph V E), H.IsUniform 3 →
    ∀ S : Finset V, S ⊆ H.verts →
      C * ((#(H.induce S).edges : ℝ) / Real.sqrt ((H.induce S).maxDegree : ℝ)) ≤ H.surplus 3 3

lemma ratyTomonDegreeSurplusConjecture_def :
    RatyTomonDegreeSurplusConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} (H : MultiHypergraph V E), H.IsUniform 3 →
        ∀ S : Finset V, S ⊆ H.verts →
          C * ((#(H.induce S).edges : ℝ) / Real.sqrt ((H.induce S).maxDegree : ℝ)) ≤
            H.surplus 3 3) := rfl

lemma ratyTomonDegreeSurplusConjecture_iff :
    RatyTomonDegreeSurplusConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} (H : MultiHypergraph V E), H.IsUniform 3 →
        ∀ S : Finset V, S ⊆ H.verts →
          C * ((#(H.induce S).edges : ℝ) / Real.sqrt ((H.induce S).maxDegree : ℝ)) ≤
            H.surplus 3 3 := Iff.rfl

/-- Full-vertex specialization (`S = H.verts`) of `RatyTomonDegreeSurplusConjecture`. -/
theorem ratyTomonDegreeSurplusConjecture_self (h : RatyTomonDegreeSurplusConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} (H : MultiHypergraph V E), H.IsUniform 3 →
      C * ((#H.edges : ℝ) / Real.sqrt (H.maxDegree : ℝ)) ≤ H.surplus 3 3 :=
  let ⟨C, hC, hb⟩ := h
  ⟨C, hC, fun H hH ↦ by simpa [H.induce_verts_self] using hb H hH H.verts Finset.Subset.rfl⟩

private noncomputable def pushMultiHypergraph {V E V' E' : Type*} (H : MultiHypergraph V E)
    (ιV : H.verts ↪ V') (ιE : H.edges ↪ E') : MultiHypergraph V' E' where
  verts := Finset.univ.map ιV
  edges := Finset.univ.map ιE
  inc e' :=
    @dite _ (∃ e : H.edges, ιE e = e') (Classical.propDecidable _)
      (fun h ↦ (@Finset.filter H.verts (fun v ↦ v.1 ∈ H.inc h.choose.1)
        (Classical.decPred _) H.verts.attach).map ιV)
      (fun _ ↦ ∅)
  inc_subset_verts e' he' v' hv' := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he'
    split_ifs at hv' with hex
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv'
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
    · exact absurd ⟨e, rfl⟩ hex
  inc_eq_empty_of_notMem e' he' := by
    split_ifs with hex
    · obtain ⟨e, rfl⟩ := hex
      exact absurd (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩) he'
    · rfl

private lemma pushMultiHypergraph_mem_inc {V E V' E' : Type*} (H : MultiHypergraph V E)
    (ιV : H.verts ↪ V') (ιE : H.edges ↪ E') (e : H.edges) (v' : V') :
    v' ∈ (pushMultiHypergraph H ιV ιE).inc (ιE e) ↔
      ∃ v : H.verts, v.1 ∈ H.inc e.1 ∧ ιV v = v' := by
  dsimp only [pushMultiHypergraph]
  split_ifs with hex
  · rw [ιE.injective hex.choose_spec, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
  · exact absurd ⟨e, rfl⟩ hex

private lemma pushMultiHypergraph_card_inc {V E V' E' : Type*} (H : MultiHypergraph V E)
    (ιV : H.verts ↪ V') (ιE : H.edges ↪ E') (e : H.edges) :
    #((pushMultiHypergraph H ιV ιE).inc (ιE e)) = #(H.inc e.1) := by
  classical
  refine Finset.card_bij (fun v' hv' ↦ ((pushMultiHypergraph_mem_inc H ιV ιE e v').mp hv').choose.1)
    (fun v' hv' ↦ ((pushMultiHypergraph_mem_inc H ιV ιE e v').mp hv').choose_spec.1)
    (fun v₁' hv₁' v₂' hv₂' hEq ↦ ?_)
    (fun v hv ↦ ⟨ιV ⟨v, H.inc_subset_verts e.2 hv⟩,
      (pushMultiHypergraph_mem_inc H ιV ιE e _).mpr ⟨⟨v, H.inc_subset_verts e.2 hv⟩, hv, rfl⟩,
      ?_⟩)
  · have h₁ := ((pushMultiHypergraph_mem_inc H ιV ιE e v₁').mp hv₁').choose_spec.2
    have h₂ := ((pushMultiHypergraph_mem_inc H ιV ιE e v₂').mp hv₂').choose_spec.2
    rw [← h₁, ← h₂, Subtype.ext hEq]
  · exact congrArg Subtype.val (ιV.injective
      ((pushMultiHypergraph_mem_inc H ιV ιE e _).mp (by
        exact (pushMultiHypergraph_mem_inc H ιV ιE e _).mpr
          ⟨⟨v, H.inc_subset_verts e.2 hv⟩, hv, rfl⟩)).choose_spec.2)

private lemma pushMultiHypergraph_kCutCard_eq {V E V' E' : Type*} (H : MultiHypergraph V E)
    (ιV : H.verts ↪ V') (ιE : H.edges ↪ E') {k : ℕ} {c : V → Fin k} {c' : V' → Fin k}
    (hcol : ∀ v : H.verts, c' (ιV v) = c v.1) :
    H.kCutCard k c = (pushMultiHypergraph H ιV ιE).kCutCard k c' := by
  classical
  let H' := pushMultiHypergraph H ιV ιE
  rw [MultiHypergraph.kCutCard_def, MultiHypergraph.kCutCard_def]
  refine Finset.card_bij
    (fun e he ↦ ιE ⟨e, H.kCutEdges_subset_edges k c he⟩)
    (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ hEq ↦ congrArg Subtype.val (ιE.injective hEq))
    (fun e' he' ↦ ?_)
  · rw [MultiHypergraph.mem_kCutEdges_iff] at he ⊢
    refine ⟨Finset.mem_map.mpr ⟨⟨e, he.1⟩, Finset.mem_univ _, rfl⟩, fun i ↦ ?_⟩
    obtain ⟨v, hv, hcv⟩ := he.2 i
    have hvV : v ∈ H.verts := H.inc_subset_verts he.1 hv
    exact ⟨ιV ⟨v, hvV⟩, (pushMultiHypergraph_mem_inc H ιV ιE ⟨e, he.1⟩ _).mpr ⟨⟨v, hvV⟩, hv, rfl⟩,
      (hcol ⟨v, hvV⟩).trans hcv⟩
  · rw [MultiHypergraph.mem_kCutEdges_iff] at he'
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he'.1
    refine ⟨e.1, MultiHypergraph.mem_kCutEdges_iff.mpr ⟨e.2, fun i ↦ ?_⟩, rfl⟩
    obtain ⟨v', hv', hcv'⟩ := he'.2 i
    obtain ⟨v, hv, rfl⟩ := (pushMultiHypergraph_mem_inc H ιV ιE e v').mp hv'
    exact ⟨v.1, hv, (hcol v).symm.trans hcv'⟩

private lemma pushMultiHypergraph_invariants {V E V' E' : Type*} (H : MultiHypergraph V E)
    (ιV : H.verts ↪ V') (ιE : H.edges ↪ E') :
    let H' := pushMultiHypergraph H ιV ιE
    (∀ r : ℕ, H'.IsUniform r ↔ H.IsUniform r) ∧
      (∀ {r k : ℕ}, 0 < k → H'.surplus r k = H.surplus r k) ∧
      ∀ S : Finset V, S ⊆ H.verts →
        ∃ S' : Finset V', S' ⊆ H'.verts ∧
          #(H'.induce S').edges = #(H.induce S).edges ∧
          (H'.induce S').maxDegree = (H.induce S).maxDegree := by
  classical
  intro H'
  have hunif : ∀ r : ℕ, H'.IsUniform r ↔ H.IsUniform r := fun r ↦ by
    simp only [MultiHypergraph.isUniform_iff]
    constructor
    · intro h e he
      have hcard := h (ιE ⟨e, he⟩) (Finset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
      rwa [pushMultiHypergraph_card_inc H ιV ιE ⟨e, he⟩] at hcard
    · intro h e' he'
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he'
      rw [pushMultiHypergraph_card_inc H ιV ιE e]
      exact h e.1 e.2
  have hsurp : ∀ {r k : ℕ}, 0 < k → H'.surplus r k = H.surplus r k := fun {r k} hk ↦ by
    have hedges : #H'.edges = #H.edges := by
      change #(Finset.univ.map ιE) = #H.edges
      rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
    have hmax : H'.maxKCut k = H.maxKCut k := by
      refine le_antisymm ((H'.maxKCut_le_iff hk).mpr fun c' ↦ ?_)
        ((H.maxKCut_le_iff hk).mpr fun c ↦ ?_)
      · let c : V → Fin k := fun v ↦ if hv : v ∈ H.verts then c' (ιV ⟨v, hv⟩) else ⟨0, hk⟩
        have hcol : ∀ v : H.verts, c' (ιV v) = c v.1 := fun v ↦ by simp [c, v.2]
        rw [← pushMultiHypergraph_kCutCard_eq H ιV ιE hcol]
        exact H.kCutCard_le_maxKCut k c
      · let c' : V' → Fin k := fun v' ↦
          if h : ∃ v : H.verts, ιV v = v' then c h.choose.1 else ⟨0, hk⟩
        have hcol : ∀ v : H.verts, c' (ιV v) = c v.1 := fun v ↦ by
          dsimp only [c']
          split_ifs with hex
          · rw [ιV.injective hex.choose_spec]
          · exact absurd ⟨v, rfl⟩ hex
        rw [pushMultiHypergraph_kCutCard_eq H ιV ιE hcol]
        exact H'.kCutCard_le_maxKCut k c'
    rw [MultiHypergraph.surplus_def, MultiHypergraph.surplus_def, hmax, hedges]
  have hind : ∀ S : Finset V, S ⊆ H.verts →
      ∃ S' : Finset V', S' ⊆ H'.verts ∧
        #(H'.induce S').edges = #(H.induce S).edges ∧
        (H'.induce S').maxDegree = (H.induce S).maxDegree := fun S hS ↦ by
    let S' : Finset V' := (H.verts.attach.filter fun v : H.verts ↦ v.1 ∈ S).map ιV
    have hS' : S' ⊆ H'.verts := fun v' hv' ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hv'
      exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have hmemS' : ∀ v : H.verts, ιV v ∈ S' ↔ v.1 ∈ S := fun v ↦ by
      simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨w, hw, hEq⟩ ↦ ιV.injective hEq ▸ hw, fun hvS ↦ ⟨v, hvS, rfl⟩⟩
    have hinc_sub : ∀ e : H.edges, H'.inc (ιE e) ⊆ S' ↔ H.inc e.1 ⊆ S := fun e ↦ by
      constructor
      · intro hsub v hv
        exact (hmemS' ⟨v, H.inc_subset_verts e.2 hv⟩).mp
          (hsub ((pushMultiHypergraph_mem_inc H ιV ιE e _).mpr
            ⟨⟨v, H.inc_subset_verts e.2 hv⟩, hv, rfl⟩))
      · intro hsub v' hv'
        obtain ⟨v, hv, rfl⟩ := (pushMultiHypergraph_mem_inc H ιV ιE e v').mp hv'
        exact (hmemS' v).mpr (hsub hv)
    have hcard_e : #(H'.induce S').edges = #(H.induce S).edges := by
      refine (Finset.card_bij
        (fun e he ↦ ιE ⟨e, (MultiHypergraph.mem_induce_edges_iff.mp he).1⟩)
        (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ hEq ↦ congrArg Subtype.val (ιE.injective hEq))
        (fun e' he' ↦ ?_)).symm
      · obtain ⟨heH, hsub⟩ := MultiHypergraph.mem_induce_edges_iff.mp he
        exact MultiHypergraph.mem_induce_edges_iff.mpr
          ⟨Finset.mem_map.mpr ⟨⟨e, heH⟩, Finset.mem_univ _, rfl⟩,
            (hinc_sub ⟨e, heH⟩).mpr hsub⟩
      · obtain ⟨he'H, hsub'⟩ := MultiHypergraph.mem_induce_edges_iff.mp he'
        obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he'H
        exact ⟨e.1, MultiHypergraph.mem_induce_edges_iff.mpr ⟨e.2, (hinc_sub e).mp hsub'⟩, rfl⟩
    have hdeg_eq : ∀ v : H.verts, (H'.induce S').degree (ιV v) = (H.induce S).degree v.1 :=
      fun v ↦ by
        rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def]
        refine (Finset.card_bij
          (fun e he ↦ ιE ⟨e, (MultiHypergraph.mem_induce_edges_iff.mp
            (MultiHypergraph.mem_incEdges_iff.mp he).1).1⟩)
          (fun e he ↦ ?_)
          (fun e₁ _ e₂ _ hEq ↦ congrArg Subtype.val (ιE.injective hEq))
          (fun e' he' ↦ ?_)).symm
        · obtain ⟨he_ind, hv_inc⟩ := MultiHypergraph.mem_incEdges_iff.mp he
          obtain ⟨heH, hsub⟩ := MultiHypergraph.mem_induce_edges_iff.mp he_ind
          rw [MultiHypergraph.induce_inc_of_mem he_ind] at hv_inc
          have he' : ιE ⟨e, heH⟩ ∈ (H'.induce S').edges :=
            MultiHypergraph.mem_induce_edges_iff.mpr
              ⟨Finset.mem_map.mpr ⟨⟨e, heH⟩, Finset.mem_univ _, rfl⟩,
                (hinc_sub ⟨e, heH⟩).mpr hsub⟩
          exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he', by
            rw [MultiHypergraph.induce_inc_of_mem he']
            exact (pushMultiHypergraph_mem_inc H ιV ιE ⟨e, heH⟩ _).mpr ⟨v, hv_inc, rfl⟩⟩
        · obtain ⟨he'_ind, hv'_inc⟩ := MultiHypergraph.mem_incEdges_iff.mp he'
          obtain ⟨he'H, hsub'⟩ := MultiHypergraph.mem_induce_edges_iff.mp he'_ind
          obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he'H
          rw [MultiHypergraph.induce_inc_of_mem he'_ind] at hv'_inc
          obtain ⟨w, hw, hwEq⟩ := (pushMultiHypergraph_mem_inc H ιV ιE e _).mp hv'_inc
          obtain rfl : w = v := ιV.injective hwEq
          have he_ind : e.1 ∈ (H.induce S).edges :=
            MultiHypergraph.mem_induce_edges_iff.mpr ⟨e.2, (hinc_sub e).mp hsub'⟩
          exact ⟨e.1, MultiHypergraph.mem_incEdges_iff.mpr ⟨he_ind, by
            rwa [MultiHypergraph.induce_inc_of_mem he_ind]⟩, rfl⟩
    have hmaxDeg : (H'.induce S').maxDegree = (H.induce S).maxDegree := by
      refine le_antisymm (MultiHypergraph.maxDegree_le_iff.mpr fun v' hv' ↦ ?_)
        (MultiHypergraph.maxDegree_le_iff.mpr fun v hv ↦ ?_)
      · obtain ⟨hv'H, _⟩ := MultiHypergraph.mem_induce_verts_iff.mp hv'
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hv'H
        rw [hdeg_eq v]
        exact (H.induce S).degree_le_maxDegree v.1
      · have hvV : v ∈ H.verts := (MultiHypergraph.mem_induce_verts_iff.mp hv).1
        rw [← hdeg_eq ⟨v, hvV⟩]
        exact (H'.induce S').degree_le_maxDegree _
    exact ⟨S', hS', hcard_e, hmaxDeg⟩
  exact ⟨hunif, hsurp, hind⟩

/-- Equivalence of `RatyTomonDegreeSurplusConjecture` with quantification over finite vertex
and edge-index types `Fin n` and `Fin m`. -/
theorem ratyTomonDegreeSurplusConjecture_iff_fin :
    RatyTomonDegreeSurplusConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (H : MultiHypergraph (Fin n) (Fin m)), H.IsUniform 3 →
        ∀ S : Finset (Fin n), S ⊆ H.verts →
          C * ((#(H.induce S).edges : ℝ) / Real.sqrt ((H.induce S).maxDegree : ℝ)) ≤
            H.surplus 3 3 := by
  refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun n m H hH S hS ↦ hb H hH S hS⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun {V E} H hH S hS ↦ ?_⟩⟩
  classical
  have hinv := pushMultiHypergraph_invariants H H.verts.equivFin.toEmbedding
    H.edges.equivFin.toEmbedding
  obtain ⟨S', hS', hcard_e, hmaxDeg⟩ := hinv.2.2 S hS
  have hb' := hb #H.verts #H.edges _ ((hinv.1 3).mpr hH) S' hS'
  rw [hinv.2.1 (by decide : 0 < 3), hcard_e, hmaxDeg] at hb'
  exact hb'

/-- Universe-polymorphic equivalence of `RatyTomonDegreeSurplusConjecture`. -/
theorem ratyTomonDegreeSurplusConjecture_iff_forall_type.{u, v} :
    RatyTomonDegreeSurplusConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform 3 →
        ∀ S : Finset V, S ⊆ H.verts →
          C * ((#(H.induce S).edges : ℝ) / Real.sqrt ((H.induce S).maxDegree : ℝ)) ≤
            H.surplus 3 3 := by
  rw [ratyTomonDegreeSurplusConjecture_iff_fin]
  refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun {V E} H hH S hS ↦ ?_⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun n m H hH S hS ↦ ?_⟩⟩
  · classical
    have hinv := pushMultiHypergraph_invariants H H.verts.equivFin.toEmbedding
      H.edges.equivFin.toEmbedding
    obtain ⟨S', hS', hcard_e, hmaxDeg⟩ := hinv.2.2 S hS
    have hb' := hb #H.verts #H.edges _ ((hinv.1 3).mpr hH) S' hS'
    rw [hinv.2.1 (by decide : 0 < 3), hcard_e, hmaxDeg] at hb'
    exact hb'
  · classical
    let ιV : H.verts ↪ ULift.{u} (Fin n) :=
      (Function.Embedding.subtype _).trans Equiv.ulift.symm.toEmbedding
    let ιE : H.edges ↪ ULift.{v} (Fin m) :=
      (Function.Embedding.subtype _).trans Equiv.ulift.symm.toEmbedding
    have hinv := pushMultiHypergraph_invariants H ιV ιE
    obtain ⟨S', hS', hcard_e, hmaxDeg⟩ := hinv.2.2 S hS
    have hb' := hb _ ((hinv.1 3).mpr hH) S' hS'
    rw [hinv.2.1 (by decide : 0 < 3), hcard_e, hmaxDeg] at hb'
    exact hb'

/-- Multi-hypergraph formulation of `TauCeti.UniformHypergraph.CFKSCutSurplusConjecture`. -/
theorem cfksCutSurplusConjecture_iff_toMultiHypergraph.{u} :
    TauCeti.UniformHypergraph.CFKSCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬ (r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V),
          C * (#H.toMultiHypergraph.edges : ℝ) ^ ((2 : ℝ) / 3) ≤
            H.toMultiHypergraph.surplus r k := by
  rw [TauCeti.UniformHypergraph.cfksCutSurplusConjecture_iff_forall_type.{u}]
  exact forall_congr' fun r ↦ imp_congr_right fun _ ↦ forall_congr' fun k ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun C ↦ and_congr_right fun _ ↦
        ⟨fun h V H ↦ by simpa [H.toMultiHypergraph_edges, H.surplus_def] using h H,
         fun h V H ↦ by simpa [H.toMultiHypergraph_edges, H.surplus_def] using h H⟩

/-- Pair-codegree multi-hypergraph formulation of
`TauCeti.UniformHypergraph.LinearCutSurplusConjecture`. -/
theorem linearCutSurplusConjecture_iff_maxPairCodegree_le_one.{u} :
    TauCeti.UniformHypergraph.LinearCutSurplusConjecture ↔
      ∀ r ≥ 3, ∀ k, 2 ≤ k → k ≤ r → ¬ (r = 3 ∧ k = 2) →
        ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V),
          H.toMultiHypergraph.maxPairCodegree ≤ 1 →
            C * (#H.toMultiHypergraph.edges : ℝ) ^ ((3 : ℝ) / 4) ≤
              H.toMultiHypergraph.surplus r k := by
  rw [TauCeti.UniformHypergraph.linearCutSurplusConjecture_iff_forall_type.{u}]
  refine forall_congr' fun r ↦ imp_congr_right fun _ ↦ forall_congr' fun k ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun C ↦ and_congr_right fun _ ↦
        ⟨fun h V H hlin ↦ by
           simpa [H.toMultiHypergraph_edges, ← H.surplus_def] using
             h H (H.isLinear_iff_maxPairCodegree_le_one.mpr hlin),
         fun h V H hlin ↦ by
           simpa [H.toMultiHypergraph_edges, H.surplus_def] using
             h H (H.isLinear_iff_maxPairCodegree_le_one.mp hlin)⟩

/-- `TauCeti.UniformHypergraph.LinearCutSurplusConjecture` implies the `m ^ (2 / 3)` lower bound
across all linear `r`-uniform hypergraphs (`r ≥ 3`, `2 ≤ k ≤ r`, `(r, k) ≠ (3, 2)`). -/
theorem cfks_linear_bound_of_linearCutSurplusConjecture.{u}
    (hLin : TauCeti.UniformHypergraph.LinearCutSurplusConjecture)
    {r k : ℕ} (hr : 3 ≤ r) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hne : ¬ (r = 3 ∧ k = 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} (H : TauCeti.UniformHypergraph r V),
      H.IsLinear → C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus k := by
  obtain ⟨C, hC, hb⟩ :=
    (TauCeti.UniformHypergraph.linearCutSurplusConjecture_iff_forall_type.{u}.mp hLin)
      r hr k hk2 hkr hne
  refine ⟨C, hC, fun {V} H hHlin ↦ ?_⟩
  by_cases hm : #H.edges = 0
  · rw [hm, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact H.surplus_nonneg (by omega)
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.pos_of_ne_zero hm) (by norm_num)) hC.le).trans (hb H hHlin)

/-- Iterated `underlying` lifting of `m ^ α` (`0 ≤ α`) lower bounds from `3`-uniform to `r`-uniform
multi-hypergraphs (`r ≥ 3`). -/
theorem exists_const_surplus_self_ge_rpow_of_three_uniform.{u} {α C₃ : ℝ} (hα : 0 ≤ α)
    (hC₃ : 0 < C₃)
    (h3 : ∀ {V E : Type u} (G : MultiHypergraph V E), G.IsUniform 3 →
      C₃ * (#G.edges : ℝ) ^ α ≤ G.surplus 3 3)
    {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type u} (H : MultiHypergraph V E), H.IsUniform r →
      C * (#H.edges : ℝ) ^ α ≤ H.surplus r r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  induction m with
  | zero => exact ⟨C₃, hC₃, fun H hH ↦ h3 H hH⟩
  | succ m ih =>
    obtain ⟨Cm, hCm, hbm⟩ := ih (by omega)
    refine ⟨Cm / (4 * ((m + 4 : ℕ) : ℝ)), by positivity, fun {V E} H hH ↦ ?_⟩
    simp only [show m + 1 + 3 = m + 4 by omega] at hH ⊢
    have hstep1 : Cm * (#H.edges : ℝ) ^ α ≤ (H.underlying (m + 3)).surplus (m + 3) (m + 3) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_edges_le_underlying_pred (r := m + 4) (by omega) hH)) hα)
        hCm.le).trans (hbm (H.underlying (m + 3)) (H.isUniform_underlying (m + 3)))
    have hstep2 := surplus_underlying_le_four_mul_r_mul_surplus (r := m + 4) (by omega) hH
    rw [show m + 4 - 1 = m + 3 by omega] at hstep2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((m + 4 : ℕ) : ℝ))]
    linarith [hstep1, hstep2]

/-- Companion `(r - 1)`-cut surplus lifting for `r ≥ 4` (`(r, r - 1) ≠ (3, 2)`). -/
theorem exists_const_surplus_pred_ge_rpow_of_three_uniform.{u} {α C₃ : ℝ} (hα : 0 ≤ α)
    (hC₃ : 0 < C₃)
    (h3 : ∀ {V E : Type u} (G : MultiHypergraph V E), G.IsUniform 3 →
      C₃ * (#G.edges : ℝ) ^ α ≤ G.surplus 3 3)
    {r : ℕ} (hr : 4 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type u} (H : MultiHypergraph V E), H.IsUniform r →
      C * (#H.edges : ℝ) ^ α ≤ H.surplus r (r - 1) := by
  obtain ⟨Cr, hCr, hbr⟩ :=
    exists_const_surplus_self_ge_rpow_of_three_uniform hα hC₃ h3 (r := r - 1) (by omega)
  refine ⟨Cr / 2, by positivity, fun {V E} H hH ↦ ?_⟩
  have h1 : Cr * (#H.edges : ℝ) ^ α ≤ (H.underlying (r - 1)).surplus (r - 1) (r - 1) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (card_edges_le_underlying_pred (by omega) hH)) hα) hCr.le).trans
      (hbr (H.underlying (r - 1)) (H.isUniform_underlying (r - 1)))
  linarith [surplus_underlying_pred_eq_two_mul_surplus (by omega) hH]

private lemma card_filter_degree_gt_mul_le {V E : Type*} {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) {Δ : ℝ} :
    (#(G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)) : ℝ) * Δ ≤ 2 * (#G.edges : ℝ) := by
  classical
  let T := G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)
  have hsum_T : (#T : ℝ) * Δ ≤ ∑ v ∈ T, (G.degree v : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ le_of_lt (Finset.mem_filter.mp hv).2
  have hsum_V : ∑ v ∈ T, (G.degree v : ℝ) ≤ ∑ v ∈ G.verts, (G.degree v : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have htot : ∑ v ∈ G.verts, (G.degree v : ℝ) = 2 * (#G.edges : ℝ) := by
    have hnat : ∑ v ∈ G.verts, G.degree v = 2 * #G.edges := by
      rw [G.sum_degree_eq_sum_card_inc, Finset.sum_congr rfl fun e he ↦ hG e he,
        Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  exact hsum_T.trans (hsum_V.trans_eq htot)

private lemma surplus_two_ge_cutCard_sub {V E : Type*} {G : MultiHypergraph V E} (T : Finset V) :
    (#(G.cutEdges T) : ℝ) - (1 / 2 : ℝ) * (#G.edges : ℝ) ≤ G.surplus 2 2 := by
  classical
  rw [MultiHypergraph.surplus_def]
  have hstirl : ((Nat.stirlingSecond 2 2 : ℝ) * (Nat.factorial 2 : ℝ) / ((2 : ℕ) : ℝ) ^ 2) =
      1 / 2 := by
    simp [Nat.stirlingSecond]; norm_num
  rw [hstirl]
  let c : V → Fin 2 := fun v ↦ if v ∈ T then 0 else 1
  have hsub : G.cutEdges T ⊆ G.kCutEdges 2 c := fun e he ↦ by
    obtain ⟨heG, ⟨u, hu, huT⟩, ⟨v, hv, hvT⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp he
    refine MultiHypergraph.mem_kCutEdges_iff.mpr ⟨heG, Fin.forall_fin_two.mpr
      ⟨⟨u, hu, by simp [c, huT]⟩, ⟨v, hv, by simp [c, hvT]⟩⟩⟩
  have hle : (#(G.cutEdges T) : ℝ) ≤ (G.maxKCut 2 : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (G.kCutCard_le_maxKCut 2 c)
  linarith

private lemma induce_edges_cutEdges_partition {V E : Type*} [DecidableEq V]
    {G : MultiHypergraph V E} (hG : G.IsUniform 2) (T : Finset V) :
    #(G.induce (G.verts \ T)).edges + #(G.induce T).edges + #(G.cutEdges T) = #G.edges := by
  classical
  let S := G.verts \ T
  have hunion : (G.induce S).edges ∪ (G.induce T).edges ∪ G.cutEdges T = G.edges := by
    ext e
    simp only [Finset.mem_union, MultiHypergraph.mem_induce_edges_iff,
      MultiHypergraph.mem_cutEdges_iff]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · by_cases hT : ∃ u ∈ G.inc e, u ∈ T
      · by_cases hnotT : ∃ v ∈ G.inc e, v ∉ T
        · exact Or.inr ⟨he, hT, hnotT⟩
        · push Not at hnotT
          exact Or.inl (Or.inr ⟨he, hnotT⟩)
      · push Not at hT
        exact Or.inl (Or.inl ⟨he, fun v hv ↦ Finset.mem_sdiff.mpr ⟨G.inc_subset_verts he hv,
          fun hvT ↦ hT v hv hvT⟩⟩)
  have hdisjST : Disjoint (G.induce S).edges (G.induce T).edges :=
    Finset.disjoint_left.mpr fun e hS hT ↦ by
      obtain ⟨heG, hincS⟩ := MultiHypergraph.mem_induce_edges_iff.mp hS
      obtain ⟨_, hincT⟩ := MultiHypergraph.mem_induce_edges_iff.mp hT
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hG e heG]; decide : 0 < #(G.inc e))
      exact (Finset.mem_sdiff.mp (hincS hv)).2 (hincT hv)
  have hdisjC : Disjoint ((G.induce S).edges ∪ (G.induce T).edges) (G.cutEdges T) :=
    Finset.disjoint_left.mpr fun e hST hC ↦ by
      obtain ⟨_, ⟨u, hu, huT⟩, ⟨v, hv, hvT⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp hC
      rcases Finset.mem_union.mp hST with hS | hT
      · exact (Finset.mem_sdiff.mp ((MultiHypergraph.mem_induce_edges_iff.mp hS).2 hu)).2 huT
      · exact hvT ((MultiHypergraph.mem_induce_edges_iff.mp hT).2 hv)
  rw [← hunion, Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjST]

private lemma two_mul_card_underlying_induce_edges_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} (hH : H.IsUniform 3) (T : Finset V) :
    let G := H.underlying 2
    let S := G.verts \ T
    2 * #(G.induce S).edges ≤ 6 * #(H.induce S).edges + #(G.cutEdges T) := by
  classical
  intro G S
  let E₂ : Finset E := H.edges.filter fun e ↦ #(H.inc e ∩ S) = 2
  have hsplit : (G.induce S).edges =
      ((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges) ∪
        ((G.induce S).edges.filter fun p ↦ p.1 ∈ E₂) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hp' := MultiHypergraph.mem_induce_edges_iff.mp hp
    have hpG := MultiHypergraph.mem_underlying_edges_iff.mp hp'.1
    rw [MultiHypergraph.underlying_inc_of_mem hp'.1] at hp'
    have h2_le : 2 ≤ #(H.inc p.1 ∩ S) :=
      hpG.2.2 ▸ Finset.card_le_card (Finset.subset_inter hpG.2.1 hp'.2)
    have hle_3 : #(H.inc p.1 ∩ S) ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hH p.1 hpG.1)
    rcases Nat.lt_or_eq_of_le hle_3 with hlt | h3
    · exact Or.inr ⟨hp, Finset.mem_filter.mpr ⟨hpG.1, by omega⟩⟩
    · refine Or.inl ⟨hp, MultiHypergraph.mem_induce_edges_iff.mpr ⟨hpG.1, fun v hv ↦ ?_⟩⟩
      have heq : H.inc p.1 ∩ S = H.inc p.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hH p.1 hpG.1])
      exact (Finset.mem_inter.mp (heq ▸ hv)).2
  have hcase3 : #((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges) ≤
      3 * #(H.induce S).edges := by
    let F (e : E) : Finset (E × Finset V) :=
      ((H.inc e).powersetCard 2).map ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hsub : ((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges) ⊆
        (H.induce S).edges.biUnion F := fun p hp ↦ by
      obtain ⟨hp_ind, he_ind⟩ := Finset.mem_filter.mp hp
      have hpG := MultiHypergraph.mem_underlying_edges_iff.mp
        (MultiHypergraph.mem_induce_edges_iff.mp hp_ind).1
      exact Finset.mem_biUnion.mpr ⟨p.1, he_ind, Finset.mem_map.mpr
        ⟨p.2, Finset.mem_powersetCard.mpr ⟨hpG.2.1, hpG.2.2⟩, rfl⟩⟩
    have hcard_F : ∀ e ∈ (H.induce S).edges, #(F e) = 3 := fun e he ↦ by
      rw [Finset.card_map, Finset.card_powersetCard,
        hH e (MultiHypergraph.mem_induce_edges_iff.mp he).1]
      decide
    calc #((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges)
        ≤ #((H.induce S).edges.biUnion F) := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ (H.induce S).edges, #(F e) := Finset.card_biUnion_le
      _ = ∑ _ ∈ (H.induce S).edges, 3 := Finset.sum_congr rfl hcard_F
      _ = 3 * #(H.induce S).edges := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcase2 : #((G.induce S).edges.filter fun p ↦ p.1 ∈ E₂) ≤ #E₂ := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ (Finset.mem_filter.mp hp).2) ?_
    intro p₁ h₁ p₂ h₂ heq
    have hp₁' := MultiHypergraph.mem_induce_edges_iff.mp (Finset.mem_filter.mp h₁).1
    have hp₂' := MultiHypergraph.mem_induce_edges_iff.mp (Finset.mem_filter.mp h₂).1
    have hp₁G := MultiHypergraph.mem_underlying_edges_iff.mp hp₁'.1
    have hp₂G := MultiHypergraph.mem_underlying_edges_iff.mp hp₂'.1
    rw [MultiHypergraph.underlying_inc_of_mem hp₁'.1] at hp₁'
    rw [MultiHypergraph.underlying_inc_of_mem hp₂'.1] at hp₂'
    have hE₂₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).2).2
    have hE₂₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).2).2
    have hs₁ : p₁.2 = H.inc p₁.1 ∩ S := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hp₁G.2.1 hp₁'.2) (by rw [hp₁G.2.2, hE₂₁])
    have hs₂ : p₂.2 = H.inc p₂.1 ∩ S := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hp₂G.2.1 hp₂'.2) (by rw [hp₂G.2.2, hE₂₂])
    exact Prod.ext heq (hs₁.trans (heq ▸ hs₂.symm))
  have hE₂_cut : 2 * #E₂ ≤ #(G.cutEdges T) := by
    let C (e : E) : Finset (E × Finset V) := (G.cutEdges T).filter fun p ↦ p.1 = e
    have hC_sub : E₂.biUnion C ⊆ G.cutEdges T := by
      intro p hp
      obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1
    have hC_disj : (E₂ : Set E).PairwiseDisjoint C := fun e₁ _ e₂ _ hne ↦
      Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hC_two : ∀ e ∈ E₂, 2 ≤ #(C e) := fun e he ↦ by
      obtain ⟨heH, hcard2⟩ := Finset.mem_filter.mp he
      have hdiff_card : #(H.inc e \ S) = 1 := by
        have hsd := Finset.card_sdiff_add_card_inter (H.inc e) S
        rw [hH e heH, hcard2] at hsd
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hw_mem := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
      have hwT : w ∈ T := by_contra fun hnT ↦
        hw_mem.2 (Finset.mem_sdiff.mpr ⟨H.inc_subset_verts heH hw_mem.1, hnT⟩)
      obtain ⟨u₁, u₂, hu12, hS_eq⟩ := Finset.card_eq_two.mp hcard2
      have hu₁ := Finset.mem_inter.mp (hS_eq ▸ Finset.mem_insert_self u₁ {u₂})
      have hu₂ :=
        Finset.mem_inter.mp (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hu₁w : u₁ ≠ w := fun h ↦ hw_mem.2 (h ▸ hu₁.2)
      have hp_ne : (e, ({u₁, w} : Finset V)) ≠ (e, ({u₂, w} : Finset V)) := fun h ↦ by
        have hset := (Prod.mk.inj h).2
        have hmem : u₁ ∈ ({u₂, w} : Finset V) := hset ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h12 | h1w
        · exact hu12 h12
        · exact hu₁w (Finset.mem_singleton.mp h1w)
      have hmemC : ∀ u, u ∈ H.inc e → u ∈ S → (e, ({u, w} : Finset V)) ∈ C e := fun u hu huS ↦ by
        have huw : u ≠ w := fun h ↦ hw_mem.2 (h ▸ huS)
        have hep : (e, ({u, w} : Finset V)) ∈ G.edges :=
          MultiHypergraph.mem_underlying_edges_iff.mpr
            ⟨heH, Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw_mem.1⟩,
              Finset.card_pair huw⟩
        have hcut : (e, ({u, w} : Finset V)) ∈ G.cutEdges T :=
          MultiHypergraph.mem_cutEdges_iff.mpr ⟨hep,
            ⟨w, by rw [MultiHypergraph.underlying_inc_of_mem hep]; simp, hwT⟩,
            ⟨u, by rw [MultiHypergraph.underlying_inc_of_mem hep]; simp,
              (Finset.mem_sdiff.mp huS).2⟩⟩
        exact Finset.mem_filter.mpr ⟨hcut, rfl⟩
      exact (Finset.card_pair hp_ne).symm.trans_le (Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hmemC u₁ hu₁.1 hu₁.2,
          Finset.singleton_subset_iff.mpr (hmemC u₂ hu₂.1 hu₂.2)⟩))
    calc 2 * #E₂ = ∑ _ ∈ E₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E₂, #(C e) := Finset.sum_le_sum hC_two
      _ = #(E₂.biUnion C) := (Finset.card_biUnion hC_disj).symm
      _ ≤ #(G.cutEdges T) := Finset.card_le_card hC_sub
  have hle_union := Finset.card_union_le
    ((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges)
    ((G.induce S).edges.filter fun p ↦ p.1 ∈ E₂)
  rw [← hsplit] at hle_union
  omega

/-- Conditional `m ^ (2 / 3)` `3`-cut surplus bound for `3`-uniform multi-hypergraphs assuming
`RatyTomonDegreeSurplusConjecture` (Section 6, line 603). -/
theorem exists_const_surplus_three_ge_rpow_two_thirds_of_ratyTomon.{u, v}
    (hRT : RatyTomonDegreeSurplusConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E), H.IsUniform 3 →
      C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus 3 3 := by
  obtain ⟨C₀, hC₀, hbd⟩ := ratyTomonDegreeSurplusConjecture_iff_forall_type.{u, v}.mp hRT
  refine ⟨min (1 / 2400) (C₀ / 6), lt_min (by norm_num) (by positivity), fun {V E} H hH ↦ ?_⟩
  classical
  set m := #H.edges
  by_cases hm0 : m = 0
  · rw [hm0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact H.surplus_nonneg hH (by decide)
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set G := H.underlying 2
  have hG : G.IsUniform 2 := H.isUniform_underlying 2
  have hG_edges : #G.edges = 3 * m := by
    simpa using MultiHypergraph.card_edges_underlying_of_isUniform hH 2
  have hG_le_H : G.surplus 2 2 ≤ 12 * H.surplus 3 3 := by
    have h := surplus_underlying_le_four_mul_r_mul_surplus (H := H) (r := 3) le_rfl hH
    norm_num at h
    exact h
  have hsmall_H : (1 / 24 : ℝ) ≤ H.surplus 3 3 := by
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hm_pos
    let T₀ := H.inc e₀
    have hT₀_sub : T₀ ⊆ G.verts := fun v hv ↦ by
      rw [H.underlying_verts]; exact H.inc_subset_verts he₀ hv
    have hT₀_card : #T₀ = 3 := hH e₀ he₀
    have hGT₀_unif : (G.induce T₀).IsUniform 2 := fun p hp ↦ by
      rw [MultiHypergraph.induce_inc_of_mem hp]
      exact hG p (MultiHypergraph.mem_induce_edges_iff.mp hp).1
    have hGT₀_verts : #(G.induce T₀).verts = 3 := by
      have heq : (G.induce T₀).verts = T₀ := by
        ext v; rw [MultiHypergraph.mem_induce_verts_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT₀_sub h, h⟩⟩
      rw [heq, hT₀_card]
    have hGT₀_edges : 3 ≤ #(G.induce T₀).edges := by
      let φ : T₀ → E × Finset V := fun v ↦ (e₀, T₀.erase v.1)
      have hinj : Function.Injective φ := fun v₁ v₂ hEq ↦ by
        have hset := (Prod.mk.inj hEq).2
        by_contra hne
        have hv₁_mem : v₁.1 ∈ T₀.erase v₂.1 := Finset.mem_erase.mpr
          ⟨fun h ↦ hne (Subtype.ext h), v₁.2⟩
        rw [← hset] at hv₁_mem
        exact (Finset.mem_erase.mp hv₁_mem).1 rfl
      have hsub : Finset.univ.image φ ⊆ (G.induce T₀).edges := fun p hp ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
        have hep : (e₀, T₀.erase v.1) ∈ G.edges :=
          MultiHypergraph.mem_underlying_edges_iff.mpr
            ⟨he₀, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem v.2, hT₀_card]⟩
        refine MultiHypergraph.mem_induce_edges_iff.mpr ⟨hep, fun w hw ↦ ?_⟩
        rw [MultiHypergraph.underlying_inc_of_mem hep] at hw
        exact Finset.erase_subset _ _ hw
      calc 3 = #(Finset.univ : Finset T₀) := by rw [Finset.card_univ, Fintype.card_coe, hT₀_card]
        _ = #(Finset.univ.image φ) := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ #(G.induce T₀).edges := Finset.card_le_card hsub
    have hcfks := surplus_two_ge_card_edges_div_two_mul_card_verts (G.induce T₀) hGT₀_unif
    rw [hGT₀_verts] at hcfks
    norm_num at hcfks
    have hGT₀_surp : (1 / 2 : ℝ) ≤ (G.induce T₀).surplus 2 2 := by
      have h3 : (3 : ℝ) ≤ (#(G.induce T₀).edges : ℝ) := by exact_mod_cast hGT₀_edges
      linarith
    have hind_le := surplus_induce_le hG hT₀_sub
    linarith
  by_cases hm1000 : m < 1000
  · have hm_lt : (m : ℝ) ^ ((2 : ℝ) / 3) ≤ 100 := by
      have hm_le1000 : (m : ℝ) ≤ 1000 := by exact_mod_cast (by omega : m ≤ 1000)
      have h100 : (1000 : ℝ) ^ ((2 : ℝ) / 3) ≤ 100 := by
        have h1 : (1000 : ℝ) ^ ((2 : ℝ) / 3) = ((10 : ℝ) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by norm_num
        rw [h1, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le1000 (by norm_num)).trans h100
    have hm_nn : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc_le : min (1 / 2400) (C₀ / 6) ≤ 1 / 2400 := min_le_left _ _
    nlinarith
  have hm_1000 : 1000 ≤ m := by omega
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
  let Δ : ℝ := (m : ℝ) ^ ((2 : ℝ) / 3)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hm_pos_r _
  let T : Finset V := G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)
  have hT_sub : T ⊆ G.verts := Finset.filter_subset _ _
  have hm_split : (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 3) * Δ := by
    dsimp only [Δ]; rw [← Real.rpow_add hm_pos_r]; norm_num
  have hT_card : (#T : ℝ) ≤ 6 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := card_filter_degree_gt_mul_le (Δ := Δ) hG
    rw [hG_edges, Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (#T : ℝ) * Δ ≤ (6 * (m : ℝ) ^ ((1 : ℝ) / 3)) * Δ := by
      calc (#T : ℝ) * Δ ≤ 2 * (3 * (m : ℝ)) := h1
        _ = 6 * ((m : ℝ) ^ ((1 : ℝ) / 3) * Δ) := by rw [← hm_split]; ring
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hΔ_pos
  have hc_le1 : min (1 / 2400) (C₀ / 6) ≤ 1 / 2400 := min_le_left _ _
  have hm23_nn : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hm_pos_r.le _
  by_cases hGT : (1 / 10 : ℝ) * (m : ℝ) < (#(G.induce T).edges : ℝ)
  · have hGT_unif : (G.induce T).IsUniform 2 := fun e he ↦ by
      rw [MultiHypergraph.induce_inc_of_mem he]
      exact hG e (MultiHypergraph.mem_induce_edges_iff.mp he).1
    have hGT_verts : (G.induce T).verts = T := by
      ext v; rw [MultiHypergraph.mem_induce_verts_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT_sub h, h⟩⟩
    have hcfks := surplus_two_ge_card_edges_div_two_mul_card_verts (G.induce T) hGT_unif
    rw [hGT_verts] at hcfks
    have hT_pos : (0 : ℝ) < (#T : ℝ) := by
      by_contra hle
      have hT0 : #T = 0 := Nat.cast_nonpos.mp (not_lt.mp hle)
      have he0 : #(G.induce T).edges = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heG, hsub⟩ := MultiHypergraph.mem_induce_edges_iff.mp he
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hG e heG]; decide : 0 < #(G.inc e))
        exact Finset.notMem_empty v (Finset.card_eq_zero.mp hT0 ▸ hsub hv)
      rw [he0, Nat.cast_zero] at hGT; linarith
    have hGT_surp : (G.induce T).surplus 2 2 ≤ G.surplus 2 2 := surplus_induce_le hG hT_sub
    have hGT_surp_nn : 0 ≤ (G.induce T).surplus 2 2 :=
      MultiHypergraph.surplus_nonneg hGT_unif (by decide)
    have hbig : (1 / 10 : ℝ) * (m : ℝ) <
        12 * (m : ℝ) ^ ((1 : ℝ) / 3) * (G.induce T).surplus 2 2 := by
      calc (1 / 10 : ℝ) * (m : ℝ) < (#(G.induce T).edges : ℝ) := hGT
        _ ≤ 2 * (#T : ℝ) * (G.induce T).surplus 2 2 := hcfks
        _ ≤ 2 * (6 * (m : ℝ) ^ ((1 : ℝ) / 3)) * (G.induce T).surplus 2 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_card (by norm_num)) hGT_surp_nn
        _ = 12 * (m : ℝ) ^ ((1 : ℝ) / 3) * (G.induce T).surplus 2 2 := by ring
    have hm13_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos_r _
    have hG_ge : (1 / 120 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) ≤ G.surplus 2 2 := by
      have h1 : (m : ℝ) ^ ((1 : ℝ) / 3) * ((1 / 120 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3)) <
          (m : ℝ) ^ ((1 : ℝ) / 3) * (1 * (G.induce T).surplus 2 2) := by
        calc (m : ℝ) ^ ((1 : ℝ) / 3) * ((1 / 120 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3))
            = (1 / 120 : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 3) * Δ) := by dsimp only [Δ]; ring
          _ = (1 / 12 : ℝ) * ((1 / 10 : ℝ) * (m : ℝ)) := by rw [← hm_split]; ring
          _ < (1 / 12 : ℝ) * (12 * (m : ℝ) ^ ((1 : ℝ) / 3) * (G.induce T).surplus 2 2) := by
              linarith
          _ = (m : ℝ) ^ ((1 : ℝ) / 3) * (1 * (G.induce T).surplus 2 2) := by ring
      exact ((lt_of_mul_lt_mul_left h1 hm13_pos.le).le.trans_eq (one_mul _)).trans hGT_surp
    nlinarith
  have hGT_le : (#(G.induce T).edges : ℝ) ≤ (1 / 10 : ℝ) * (m : ℝ) := not_lt.mp hGT
  by_cases hcut : (8 / 5 : ℝ) * (m : ℝ) ≤ (#(G.cutEdges T) : ℝ)
  · have hs := surplus_two_ge_cutCard_sub (G := G) T
    rw [hG_edges, Nat.cast_mul, Nat.cast_ofNat] at hs
    have hG_ge : (1 / 10 : ℝ) * (m : ℝ) ≤ G.surplus 2 2 := by linarith
    have hm_ge23 : (m : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
    nlinarith
  have hcut_lt : (#(G.cutEdges T) : ℝ) < (8 / 5 : ℝ) * (m : ℝ) := not_le.mp hcut
  let W : Finset V := G.verts \ T
  have hW_sub : W ⊆ H.verts := fun v hv ↦ by
    rw [← H.underlying_verts]; exact (Finset.mem_sdiff.mp hv).1
  have hpart := induce_edges_cutEdges_partition hG T
  have hGW_ge : (13 / 10 : ℝ) * (m : ℝ) ≤ (#(G.induce W).edges : ℝ) := by
    have hpart_r : (#(G.induce W).edges : ℝ) + (#(G.induce T).edges : ℝ) +
        (#(G.cutEdges T) : ℝ) = 3 * (m : ℝ) := by exact_mod_cast hpart.trans hG_edges
    linarith
  have hHW_rel := two_mul_card_underlying_induce_edges_le hH T
  have hHW_ge : (1 / 6 : ℝ) * (m : ℝ) ≤ (#(H.induce W).edges : ℝ) := by
    have hHW_r : (2 : ℝ) * (#(G.induce W).edges : ℝ) ≤
        6 * (#(H.induce W).edges : ℝ) + (#(G.cutEdges T) : ℝ) := by exact_mod_cast hHW_rel
    linarith
  have hdeg_le : ((H.induce W).maxDegree : ℝ) ≤ Δ := by
    have hmax_le : ((H.induce W).maxDegree : ℝ) ≤ Δ := by
      have hnat : ∀ v ∈ (H.induce W).verts, ((H.induce W).degree v : ℝ) ≤ Δ := fun v hv ↦ by
        have hvW : v ∈ W := (MultiHypergraph.mem_induce_verts_iff.mp hv).2
        have hvG : v ∈ G.verts := (Finset.mem_sdiff.mp hvW).1
        have hnotT : v ∉ T := (Finset.mem_sdiff.mp hvW).2
        have hGdeg : (G.degree v : ℝ) ≤ Δ := by
          by_contra hlt
          exact hnotT (Finset.mem_filter.mpr ⟨hvG, not_le.mp hlt⟩)
        have hHdeg : (H.induce W).degree v ≤ G.degree v := by
          have h1 : (H.induce W).degree v ≤ H.degree v := (H.isSubhypergraph_induce W).degree_le v
          have h2 : G.degree v = 2 * H.degree v := by
            simpa using MultiHypergraph.degree_underlying_of_isUniform hH (by decide : 1 ≤ 2) v
          omega
        exact (Nat.cast_le.mpr hHdeg).trans hGdeg
      by_cases hne : (H.induce W).verts.Nonempty
      · obtain ⟨v, hv, hsup⟩ :=
          Finset.exists_mem_eq_sup (H.induce W).verts hne (H.induce W).degree
        rw [MultiHypergraph.maxDegree_def, hsup]
        exact hnat v hv
      · have hemp : (H.induce W).verts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp only [MultiHypergraph.maxDegree_def, hemp, Finset.sup_empty, bot_eq_zero,
          Nat.cast_zero]
        exact hΔ_pos.le
    exact hmax_le
  have hsqrt_le : Real.sqrt ((H.induce W).maxDegree : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsq : ((m : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = Δ := by
      dsimp only [Δ]; rw [sq, ← Real.rpow_add hm_pos_r]; norm_num
    exact (Real.sqrt_le_sqrt hdeg_le).trans
      (Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg hm_pos_r.le _, hsq.symm.le⟩)
  have hsqrt_pos : 0 < Real.sqrt ((H.induce W).maxDegree : ℝ) := by
    have hmW_pos : 0 < #(H.induce W).edges := by
      have hr : (0 : ℝ) < (#(H.induce W).edges : ℝ) := by
        have : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_1000
        linarith
      exact Nat.cast_pos.mp hr
    obtain ⟨e, he⟩ := Finset.card_pos.mp hmW_pos
    have heH := (MultiHypergraph.mem_induce_edges_iff.mp he).1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
      rw [MultiHypergraph.induce_inc_of_mem he, hH e heH]; decide : 0 < #((H.induce W).inc e))
    have hv_vert : v ∈ (H.induce W).verts := (H.induce W).inc_subset_verts he hv
    have hdv_pos : 1 ≤ (H.induce W).degree v := by
      rw [MultiHypergraph.degree_def]
      exact Finset.card_pos.mpr ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩⟩
    have hmax1 : 1 ≤ (H.induce W).maxDegree := hdv_pos.trans ((H.induce W).degree_le_maxDegree v)
    have hmax_r : (0 : ℝ) < ((H.induce W).maxDegree : ℝ) := by exact_mod_cast hmax1
    exact Real.sqrt_pos.mpr hmax_r
  have hRT_W := hbd H hH W hW_sub
  have hm13_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos_r _
  have hm13_ne : (m : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := hm13_pos.ne'
  have hdiv_ge : ((1 / 6 : ℝ) * (m : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / 3) ≤
      (#(H.induce W).edges : ℝ) / Real.sqrt ((H.induce W).maxDegree : ℝ) :=
    div_le_div₀ (Nat.cast_nonneg _) hHW_ge hsqrt_pos hsqrt_le
  have hdiv_eq : ((1 / 6 : ℝ) * (m : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / 3) =
      (1 / 6 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) := by
    have hm23_eq : (m : ℝ) = (m : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hm_pos_r]; norm_num
    calc ((1 / 6 : ℝ) * (m : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / 3)
        = ((1 / 6 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3))) /
            (m : ℝ) ^ ((1 : ℝ) / 3) := by nth_rw 1 [hm23_eq]
      _ = (1 / 6 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) := by field_simp [hm13_ne]
  have hstep_C : (C₀ / 6 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus 3 3 := by
    calc (C₀ / 6 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3)
        = C₀ * ((1 / 6 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = C₀ * (((1 / 6 : ℝ) * (m : ℝ)) / (m : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hdiv_eq]
      _ ≤ C₀ * ((#(H.induce W).edges : ℝ) / Real.sqrt ((H.induce W).maxDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_ge hC₀.le
      _ ≤ H.surplus 3 3 := hRT_W
  have hc_le2 : min (1 / 2400) (C₀ / 6) ≤ C₀ / 6 := min_le_right _ _
  exact (mul_le_mul_of_nonneg_right hc_le2 hm23_nn).trans hstep_C

/-- Conditional `r`-uniform `k`-cut `m ^ (2 / 3)` surplus lower bound for `r ≥ 3` and
`k ∈ {r - 1, r}` (`(r, k) ≠ (3, 2)`) assuming `RatyTomonDegreeSurplusConjecture`
(Section 6, line 603). -/
theorem cfks_rk_of_ratyTomonDegreeSurplusConjecture.{u}
    (hRT : RatyTomonDegreeSurplusConjecture) {r k : ℕ} (hr : 3 ≤ r)
    (hk : k = r - 1 ∨ k = r) (hne : ¬ (r = 3 ∧ k = 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type u} (H : MultiHypergraph V E), H.IsUniform r →
      C * (#H.edges : ℝ) ^ ((2 : ℝ) / 3) ≤ H.surplus r k := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_const_surplus_three_ge_rpow_two_thirds_of_ratyTomon.{u, u} hRT
  rcases eq_or_lt_of_le hr with rfl | hr4
  · rcases hk with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact ⟨C₃, hC₃, h3⟩
  · rcases hk with rfl | rfl
    · exact exists_const_surplus_pred_ge_rpow_of_three_uniform (by norm_num) hC₃ h3 hr4
    · exact exists_const_surplus_self_ge_rpow_of_three_uniform (by norm_num) hC₃ h3 hr

end ConcludingRemarks

end Papers.arxiv_2410_01682
