module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Preliminaries

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique MTET Symmetry and Bounds

This module proves the complete-graph MTET properties from Section 2.3 of *On Distributed
Computation of the Minimum Triangle Edge Transversal* (`arXiv:2402.13985`): Observation 1,
Claim 3, Corollary 1, and Claim 4.

## Main results

* `Papers.arxiv_2402_13985.completeGraph_edgeMap_wellDefined` (Observation 1,
  `observation:well-defined-edge-mapping`): `φ_g` and `φ_{g⁻¹}` are well-defined edge mappings on
  `K_n`.
* `Papers.arxiv_2402_13985.completeGraph_edgeMap_isTET`,
  `Papers.arxiv_2402_13985.completeGraph_edgeMap_isMTET` (Claim 3, `clm:TET_preservation`):
  `φ_g` preserves triangle edge transversals and MTETs in `K_n`.
* `Papers.arxiv_2402_13985.clique_maxIncidentInMTET_eq`,
  `Papers.arxiv_2402_13985.clique_exists_mtet_incident_eq` (Corollary 1,
  `col:complete_graph_edge_transversal`): symmetry of `μ(K_n, v) = μ_n` and realizability of any
  `μ_n`-subset of incident edges at a node by an MTET.
* `Papers.arxiv_2402_13985.cliqueMu_bounds` (Claim 4, `clm:max_edges_bounds`): for `n ≥ 3`,
  `(n - 1 : ℝ) / 6 ≤ μ_n` (in fact `n - 1 ≤ 3 * μ_n`) and `μ_n < n - 1`.

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Section 2.3.
-/

public section

namespace Papers.arxiv_2402_13985

open SimpleGraph

/-- **Observation 1 (`observation:well-defined-edge-mapping`)**: On the complete graph `K_n`,
both `φ_g` and `φ_{g⁻¹}` are well-defined edge mappings for any subset `S ⊆ E(K_n)` and bijection
`g : V ≃ V`. -/
theorem completeGraph_edgeMap_wellDefined {V : Type*} (g : V ≃ V) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, e ∈ (⊤ : SimpleGraph V).edgeSet) :
    IsWellDefinedEdgeMap (⊤ : SimpleGraph V) g S ∧
    IsWellDefinedEdgeMap (⊤ : SimpleGraph V) g.symm S := by
  rw [isWellDefinedEdgeMap_iff, isWellDefinedEdgeMap_iff]
  constructor
  · intro e he
    rcases mem_edgeMap.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj (hS s(u, v) he')
      exact g.injective.ne huv
  · intro e he
    rcases mem_edgeMap.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj (hS s(u, v) he')
      exact g.symm.injective.ne huv

/-- **Claim 3 (`clm:TET_preservation`)**: For any vertex bijection `g : V ≃ V`, if `S` is a
triangle edge transversal of `K_n`, then `φ_g(S)` is a triangle edge transversal of `K_n`. -/
theorem completeGraph_edgeMap_isTET {V : Type*} (g : V ≃ V) {S : Finset (Sym2 V)}
    (hS : IsTriangleEdgeTransversal (⊤ : SimpleGraph V) S) :
    IsTriangleEdgeTransversal (⊤ : SimpleGraph V) (edgeMap g S) := by
  classical
  rw [isTriangleEdgeTransversal_iff]
  refine ⟨isWellDefinedEdgeMap_iff.mp
    (completeGraph_edgeMap_wellDefined g S hS.subset_edgeSet).1, fun t ht => ?_⟩
  let t' : Finset V := t.image g.symm
  have ht' : (⊤ : SimpleGraph V).IsNClique 3 t' := by
    refine ⟨fun x _ y _ hxy => hxy, ?_⟩
    rw [Finset.card_image_of_injective _ g.symm.injective, ht.2]
  obtain ⟨e', he'S, he'cov⟩ := hS.covers ht'
  refine ⟨Sym2.map g e', mem_edgeMap.mpr ⟨e', he'S, rfl⟩, ?_⟩
  induction e' using Sym2.ind with
  | _ u v =>
    have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp he'cov
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    simpa [edgeCoversTriangle_mk_iff] using And.intro ha hb

/-- `φ_g` preserves MTETs on the complete graph `K_n`. -/
theorem completeGraph_edgeMap_isMTET {V : Type*} (g : V ≃ V) {S : Finset (Sym2 V)}
    (hS : IsMinTriangleEdgeTransversal (⊤ : SimpleGraph V) S) :
    IsMinTriangleEdgeTransversal (⊤ : SimpleGraph V) (edgeMap g S) := by
  rw [isMinTriangleEdgeTransversal_iff]
  refine ⟨completeGraph_edgeMap_isTET g hS.isTET, fun S' hS' => ?_⟩
  rw [card_edgeMap]
  exact hS.card_le hS'

/-- `edgeMap g` maps `incidentIn v S` bijectively to `incidentIn (g v) (edgeMap g S)`. -/
theorem card_incidentIn_edgeMap {V : Type*} (g : V ≃ V) (v : V) (S : Finset (Sym2 V)) :
    (incidentIn (g v) (edgeMap g S)).card = (incidentIn v S).card := by
  classical
  have heq : incidentIn (g v) (edgeMap g S) = edgeMap g (incidentIn v S) := by
    ext e
    simp only [mem_incidentIn, mem_edgeMap]
    constructor
    · rintro ⟨⟨e', he'S, rfl⟩, hgv⟩
      refine ⟨e', ⟨he'S, ?_⟩, rfl⟩
      rcases Sym2.mem_map.mp hgv with ⟨w, hw, hwg⟩
      exact g.injective hwg ▸ hw
    · rintro ⟨e', ⟨he'S, hv⟩, rfl⟩
      exact ⟨⟨e', he'S, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩
  rw [heq, card_edgeMap]

/-- **Corollary 1, Part 1 (`col:complete_graph_edge_transversal`)**: In `K_n`,
`μ(K_n, u) = μ(K_n, v)` for all vertices `u, v`. -/
theorem clique_maxIncidentInMTET_eq {V : Type*} [Finite V] (u v : V) :
    maxIncidentInMTET (⊤ : SimpleGraph V) u = maxIncidentInMTET (⊤ : SimpleGraph V) v := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_mtet_card_incidentIn_eq (⊤ : SimpleGraph V) u
    have hS' := completeGraph_edgeMap_isMTET (Equiv.swap u v) hS
    have hle := card_incidentIn_le_maxIncidentInMTET (v := v) hS'
    have hswap : Equiv.swap u v u = v := Equiv.swap_apply_left u v
    have hcard' : (incidentIn v (edgeMap (Equiv.swap u v) S)).card = (incidentIn u S).card := by
      simpa [hswap] using card_incidentIn_edgeMap (Equiv.swap u v) u S
    omega
  · obtain ⟨S, hS, hcard⟩ := exists_mtet_card_incidentIn_eq (⊤ : SimpleGraph V) v
    have hS' := completeGraph_edgeMap_isMTET (Equiv.swap v u) hS
    have hle := card_incidentIn_le_maxIncidentInMTET (v := u) hS'
    have hswap : Equiv.swap v u v = u := Equiv.swap_apply_left v u
    have hcard' : (incidentIn u (edgeMap (Equiv.swap v u) S)).card = (incidentIn v S).card := by
      simpa [hswap] using card_incidentIn_edgeMap (Equiv.swap v u) v S
    omega

/-- On `Fin n`, `maxIncidentInMTET (⊤ : SimpleGraph (Fin n)) v = cliqueMu n`. -/
theorem maxIncidentInMTET_fin_eq_cliqueMu {n : ℕ} (v : Fin n) :
    maxIncidentInMTET (⊤ : SimpleGraph (Fin n)) v = cliqueMu n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 v)
  rw [cliqueMu_of_pos hn]
  exact clique_maxIncidentInMTET_eq v ⟨0, hn⟩

/-- **Corollary 1, Part 2 (`col:complete_graph_edge_transversal`)**: For any vertex `v : Fin n`
and any subset `U : Finset (Fin n)` of `μ_n` vertices not containing `v`, there exists an MTET
`S` of `K_n` whose edges incident to `v` are exactly `{s(v, u) | u ∈ U}`. -/
theorem clique_exists_mtet_incident_eq {n : ℕ} (v : Fin n) (U : Finset (Fin n))
    (hvU : v ∉ U) (hU : U.card = cliqueMu n) :
    ∃ S : Finset (Sym2 (Fin n)),
      IsMinTriangleEdgeTransversal (⊤ : SimpleGraph (Fin n)) S ∧
      incidentIn v S = U.image (fun u => s(v, u)) := by
  classical
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_mtet_card_incidentIn_eq (⊤ : SimpleGraph (Fin n)) v
  rw [maxIncidentInMTET_fin_eq_cliqueMu] at hcard₀
  let U₀ : Finset (Fin n) := Finset.univ.filter fun u => s(v, u) ∈ S₀
  have hvU₀ : v ∉ U₀ := by
    simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hmem
    exact (⊤ : SimpleGraph (Fin n)).ne_of_adj (hS₀.isTET.subset_edgeSet s(v, v) hmem) rfl
  have hinc_eq : incidentIn v S₀ = U₀.image (fun u => s(v, u)) := by
    ext e
    simp only [mem_incidentIn, Finset.mem_image, U₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heS, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, heS, rfl⟩
        · exact ⟨a, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, by simp⟩
  have hpair_inj : Set.InjOn (fun u : Fin n => s(v, u)) (Finset.univ : Finset (Fin n)) := by
    intro a _ b _ h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hU₀_card : U₀.card = cliqueMu n := by
    rw [← Finset.card_image_of_injOn (fun a _ b _ h => hpair_inj (Finset.mem_univ a)
      (Finset.mem_univ b) h), ← hinc_eq, hcard₀]
  let R₀ : Finset (Fin n) := (Finset.univ.erase v) \ U₀
  let R : Finset (Fin n) := (Finset.univ.erase v) \ U
  have hU₀_sub : U₀ ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => hvU₀ (h ▸ hu), Finset.mem_univ u⟩
  have hU_sub : U ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => hvU (h ▸ hu), Finset.mem_univ u⟩
  have hR_card : R₀.card = R.card := by
    rw [Finset.card_sdiff_of_subset hU₀_sub, Finset.card_sdiff_of_subset hU_sub, hU₀_card, hU]
  obtain ⟨eU⟩ := Fintype.card_eq.mp (by simpa [Fintype.card_coe] using hU₀_card.trans hU.symm :
    Fintype.card {x // x ∈ U₀} = Fintype.card {x // x ∈ U})
  obtain ⟨eR⟩ := Fintype.card_eq.mp (by simpa [Fintype.card_coe] using hR_card :
    Fintype.card {x // x ∈ R₀} = Fintype.card {x // x ∈ R})
  let gFun : Fin n → Fin n := fun x =>
    if hx : x = v then v
    else if hxU : x ∈ U₀ then (eU ⟨x, hxU⟩).1
    else (eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, hxU⟩⟩).1
  have hg_inj : Function.Injective gFun := by
    intro x y hxy
    dsimp [gFun] at hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hyU : y ∈ U₀
      · simp only [hyU, ↓reduceDIte] at hxy
        exact (hvU (hxy ▸ (eU ⟨y, hyU⟩).2)).elim
      · simp only [hyU, ↓reduceDIte] at hxy
        have hmem := (eR ⟨y, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, hyU⟩⟩).2
        exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1 hxy.symm).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hxU : x ∈ U₀
      · simp only [hxU, ↓reduceDIte] at hxy
        exact (hvU (hxy.symm ▸ (eU ⟨x, hxU⟩).2)).elim
      · simp only [hxU, ↓reduceDIte] at hxy
        have hmem := (eR ⟨x, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, hxU⟩⟩).2
        exact ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1 hxy).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hxU : x ∈ U₀ <;> by_cases hyU : y ∈ U₀
      · simp only [hxU, hyU, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (eU.injective (Subtype.ext hxy))
      · simp only [hxU, hyU, ↓reduceDIte] at hxy
        have hmem := (eR ⟨y, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, hyU⟩⟩).2
        exact ((Finset.mem_sdiff.mp hmem).2 (hxy ▸ (eU ⟨x, hxU⟩).2)).elim
      · simp only [hxU, hyU, ↓reduceDIte] at hxy
        have hmem := (eR ⟨x, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, hxU⟩⟩).2
        exact ((Finset.mem_sdiff.mp hmem).2 (hxy.symm ▸ (eU ⟨y, hyU⟩).2)).elim
      · simp only [hxU, hyU, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (eR.injective (Subtype.ext hxy))
  let g : Fin n ≃ Fin n := Equiv.ofBijective gFun (Finite.injective_iff_bijective.mp hg_inj)
  have hgv : g v = v := by simp [g, gFun]
  have hgU : U₀.image g = U := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxv : x ≠ v := fun h => hvU₀ (h ▸ hx)
      simp [g, gFun, hxv, hx]
    · intro hy
      refine ⟨(eU.symm ⟨y, hy⟩).1, (eU.symm ⟨y, hy⟩).2, ?_⟩
      have hxv : (eU.symm ⟨y, hy⟩).1 ≠ v := fun h => hvU₀ (h ▸ (eU.symm ⟨y, hy⟩).2)
      simp [g, gFun, hxv, (eU.symm ⟨y, hy⟩).2]
  refine ⟨edgeMap g S₀, completeGraph_edgeMap_isMTET g hS₀, ?_⟩
  ext e
  simp only [mem_incidentIn, mem_edgeMap, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he'S₀, rfl⟩, hve⟩
    have hve' : v ∈ e' := by
      rcases Sym2.mem_map.mp hve with ⟨w, hw, hwg⟩
      exact g.injective (hgv ▸ hwg) ▸ hw
    have he'_inc : e' ∈ U₀.image (fun u => s(v, u)) := hinc_eq ▸ mem_incidentIn.mpr ⟨he'S₀, hve'⟩
    rcases Finset.mem_image.mp he'_inc with ⟨u, hu, rfl⟩
    refine ⟨g u, hgU ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    simp [hgv]
  · rintro ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp (hgU.symm ▸ hu) with ⟨u₀, hu₀, rfl⟩
    have hu₀_mem : s(v, u₀) ∈ S₀ := (Finset.mem_filter.mp hu₀).2
    refine ⟨⟨s(v, u₀), hu₀_mem, ?_⟩, by simp⟩
    simp [hgv]

/-- **Claim 4 (`clm:max_edges_bounds`)**: For every `n ≥ 3`, the clique MTET incidence maximum
`μ_n = cliqueMu n` satisfies `(n - 1 : ℝ) / 6 ≤ μ_n` (in fact `n - 1 ≤ 3 * μ_n`) and `μ_n < n - 1`.
-/
theorem cliqueMu_bounds {n : ℕ} (hn : 3 ≤ n) :
    ((n - 1 : ℕ) : ℝ) / 6 ≤ (cliqueMu n : ℝ) ∧ cliqueMu n < n - 1 := by
  classical
  have hn0 : 0 < n := by omega
  have hlb_nat : n - 1 ≤ 3 * cliqueMu n := by
    obtain ⟨S, hS, _⟩ := exists_isMinTriangleEdgeTransversal (⊤ : SimpleGraph (Fin n))
    have hcov : ∀ e ∈ S, (((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).filter
        (EdgeCoversTriangle e)).card ≤ n - 2 := by
      intro e heS
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (⊤ : SimpleGraph (Fin n)).ne_of_adj
          (hS.isTET.subset_edgeSet s(u, v) heS)
        have hsub : (((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).filter
            (EdgeCoversTriangle s(u, v))) ⊆
            ((Finset.univ.erase u).erase v).image (fun w => ({u, v, w} : Finset (Fin n))) := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htcl, htcov⟩
          have hcard3 : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp htcl).2
          have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp htcov
          have hrem : ((t.erase u).erase v).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
              Finset.card_erase_of_mem hu, hcard3]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
          have hwm : w ∈ (t.erase u).erase v := hw ▸ Finset.mem_singleton_self w
          have hwv : w ≠ v := (Finset.mem_erase.mp hwm).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
          have hwt : w ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).2
          refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
            ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩, ?_⟩
          have hsub' : ({u, v, w} : Finset (Fin n)) ⊆ t := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          refine Finset.eq_of_subset_of_card_le hsub' ?_
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
            hcard3]
          · simp [hwv.symm]
          · simp [huv, hwu.symm]
        calc (((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).filter
              (EdgeCoversTriangle s(u, v))).card
            ≤ (((Finset.univ.erase u).erase v).image
                (fun w => ({u, v, w} : Finset (Fin n)))).card := Finset.card_le_card hsub
          _ ≤ ((Finset.univ.erase u).erase v).card := Finset.card_image_le
          _ = n - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
              omega
    have htri_card : ((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).card = n.choose 3 := by
      have heq : (⊤ : SimpleGraph (Fin n)).cliqueFinset 3 = Finset.powersetCard 3 Finset.univ := by
        ext t
        simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun _ _ _ _ hne => hne, h⟩⟩
      rw [heq, Finset.card_powersetCard, Finset.card_fin]
    have hcount := card_cliqueFinset_le_mul_of_tet hS.isTET hcov
    rw [htri_card] at hcount
    have hchoose : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have hdesc : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        have hfac : Nat.factorial 3 = 6 := by decide
        rw [hfac]
        have hdvd : 6 ∣ n.descFactorial 3 := Nat.factorial_dvd_descFactorial n 3
        rw [Nat.div_mul_cancel hdvd]
        simp [Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm]
      omega
    have hS_lb : n * (n - 1) ≤ 6 * S.card := by
      have h1 : 6 * n.choose 3 ≤ 6 * ((n - 2) * S.card) := Nat.mul_le_mul_left 6 hcount
      rw [hchoose] at h1
      have hpos : 0 < n - 2 := by omega
      have h2 : n * (n - 1) * (n - 2) ≤ (6 * S.card) * (n - 2) := by
        calc n * (n - 1) * (n - 2) ≤ 6 * ((n - 2) * S.card) := h1
          _ = (6 * S.card) * (n - 2) := by ring
      exact Nat.le_of_mul_le_mul_right h2 hpos
    have hhand : ∑ v : Fin n, (incidentIn v S).card = 2 * S.card := by
      calc ∑ v : Fin n, (incidentIn v S).card
          = ∑ v : Fin n, ∑ e ∈ S, if v ∈ e then 1 else 0 :=
              Finset.sum_congr rfl fun v _ => card_incidentIn_eq_sum v S
        _ = ∑ e ∈ S, ∑ v : Fin n, if v ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ S, 2 := by
              refine Finset.sum_congr rfl fun e heS => ?_
              induction e using Sym2.ind with
              | _ u v =>
                have huv : u ≠ v := (⊤ : SimpleGraph (Fin n)).ne_of_adj
                  (hS.isTET.subset_edgeSet s(u, v) heS)
                have hfilt : (Finset.univ.filter fun w : Fin n => w ∈ s(u, v)) = {u, v} := by
                  ext w; simp [Sym2.mem_iff]
                rw [← Finset.card_filter, hfilt, Finset.card_pair huv]
        _ = 2 * S.card := by simp [Nat.mul_comm]
    have hsum_ub : ∑ v : Fin n, (incidentIn v S).card ≤ n * cliqueMu n := by
      calc ∑ v : Fin n, (incidentIn v S).card
          ≤ ∑ _v : Fin n, cliqueMu n := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [← maxIncidentInMTET_fin_eq_cliqueMu v]
              exact card_incidentIn_le_maxIncidentInMTET hS
        _ = n * cliqueMu n := by simp
    have hmul : n * (n - 1) ≤ n * (3 * cliqueMu n) := by
      calc n * (n - 1) ≤ 6 * S.card := hS_lb
        _ = 3 * (2 * S.card) := by ring
        _ = 3 * ∑ v : Fin n, (incidentIn v S).card := by rw [hhand]
        _ ≤ 3 * (n * cliqueMu n) := Nat.mul_le_mul_left 3 hsum_ub
        _ = n * (3 * cliqueMu n) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hn0
  have hub : cliqueMu n < n - 1 := by
    let v₀ : Fin n := ⟨0, hn0⟩
    obtain ⟨S, hS, hcard⟩ := exists_mtet_card_incidentIn_eq (⊤ : SimpleGraph (Fin n)) v₀
    rw [maxIncidentInMTET_fin_eq_cliqueMu v₀] at hcard
    have hsub_all : incidentIn v₀ S ⊆ (Finset.univ.erase v₀).image (fun u => s(v₀, u)) := by
      intro e he
      rcases mem_incidentIn.mp he with ⟨heS, hv₀e⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := (⊤ : SimpleGraph (Fin n)).ne_of_adj
          (hS.isTET.subset_edgeSet s(a, b) heS)
        rcases Sym2.mem_iff.mp hv₀e with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, Sym2.eq_swap⟩
    have hle_all : (incidentIn v₀ S).card ≤ n - 1 := by
      calc (incidentIn v₀ S).card
          ≤ ((Finset.univ.erase v₀).image (fun u => s(v₀, u))).card :=
            Finset.card_le_card hsub_all
        _ ≤ (Finset.univ.erase v₀).card := Finset.card_image_le
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
    by_contra hge
    have heq_n1 : (incidentIn v₀ S).card = n - 1 := by omega
    have hall_inc : ∀ u : Fin n, u ≠ v₀ → s(v₀, u) ∈ S := by
      have himg_card : ((Finset.univ.erase v₀).image (fun u => s(v₀, u))).card = n - 1 := by
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
        · intro a _ b _ h
          simp only [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · exact h2.trans h1
      have hEq := Finset.eq_of_subset_of_card_le hsub_all (by omega)
      intro u hu
      have hmem : s(v₀, u) ∈ incidentIn v₀ S :=
        hEq.symm ▸ Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, rfl⟩
      exact (mem_incidentIn.mp hmem).1
    let w : Fin n := ⟨1, by omega⟩
    have hw_ne : w ≠ v₀ := by simp [w, v₀, Fin.ext_iff]
    have hw_mem : s(v₀, w) ∈ S := hall_inc w hw_ne
    let S' := S.erase s(v₀, w)
    have hS'_tet : IsTriangleEdgeTransversal (⊤ : SimpleGraph (Fin n)) S' := by
      rw [isTriangleEdgeTransversal_iff]
      refine ⟨fun e he => hS.isTET.subset_edgeSet e (Finset.mem_of_mem_erase he), fun t ht => ?_⟩
      by_cases hv₀t : v₀ ∈ t
      · have hrem : ((t.erase v₀).erase w).Nonempty := by
          apply Finset.card_pos.mp
          have h1 : (t.erase v₀).card = 2 := by rw [Finset.card_erase_of_mem hv₀t, ht.2]
          have h2 : (t.erase v₀).card - 1 ≤ ((t.erase v₀).erase w).card :=
            Finset.pred_card_le_card_erase
          omega
        obtain ⟨x, hx⟩ := hrem
        have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
        have hxv₀ : x ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxt : x ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        refine ⟨s(v₀, x), Finset.mem_erase.mpr ⟨?_, hall_inc x hxv₀⟩,
          edgeCoversTriangle_mk_iff.mpr ⟨hv₀t, hxt⟩⟩
        simp only [ne_eq, Sym2.eq_iff]
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hxw rfl
        · exact hw_ne h1.symm
      · obtain ⟨e, heS, hecov⟩ := hS.isTET.covers ht
        have hene : e ≠ s(v₀, w) := by
          intro heq
          exact hv₀t (hecov v₀ (heq ▸ by simp))
        exact ⟨e, Finset.mem_erase.mpr ⟨hene, heS⟩, hecov⟩
    have hle_S := hS.card_le hS'_tet
    have hcard_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hw_mem
    omega
  refine ⟨?_, hub⟩
  have hreal : ((n - 1 : ℕ) : ℝ) ≤ 6 * (cliqueMu n : ℝ) := by
    exact_mod_cast (by omega : n - 1 ≤ 6 * cliqueMu n)
  linarith

/-- Integer lower bound form of Claim 4: `n - 1 ≤ 6 * cliqueMu n` for `n ≥ 3`. -/
theorem cliqueMu_ge_div_six_nat {n : ℕ} (hn : 3 ≤ n) : n - 1 ≤ 6 * cliqueMu n := by
  have h := (cliqueMu_bounds hn).1
  have hreal : ((n - 1 : ℕ) : ℝ) ≤ ((6 * cliqueMu n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hreal

end Papers.arxiv_2402_13985
