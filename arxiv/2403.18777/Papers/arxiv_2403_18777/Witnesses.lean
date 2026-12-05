module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.SatContainer
public import Papers.arxiv_2403_18777.IndepSetStarContainer
import Mathlib.Tactic

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2403.18777`)

This module supplies concrete, non-degenerate intended-domain witnesses verifying that the
definitions, predicates, and theorem hypotheses throughout `Papers.arxiv_2403_18777` are jointly
inhabited without degenerating to empty, singleton, empty-graph, or complete-graph objects:

* `(q, k)`-SAT satisfiable and `ε`-far CSPs (`Fin 4`, `q = 2`, `k = 2`), jointly witnessing
  `UniformCSP`, `UniformCSP.IsSatisfiable`, `UniformCSP.IsFar`, and all hypotheses of
  `hypergraph_container_lemma_sat` / `hypergraph_container_family_sat` / `sat_sample_complexity`.
* `3`-uniform hypergraph `2`-colorability witnesses (`Fin 5` and `Fin 6`), jointly witnessing
  `IsHyperColorable`, `IsHyperFar`, and `kCol_sample_complexity`.
* Semi-homogeneous `2`-partition property (`2`-colorability, non-homogeneous) on `Fin 4`
  (`C_4` positive witness and `K_3 ⊔ K_1` `ε`-far witness), witnessing `shpp_sample_complexity`.
* Independent set stars (`Fin 6`, genuinely non-independent `I ∪ J`), `ρ`-IndepSet positive (`C_6`)
  and `ε`-far (`K_9̄ ∨ K_{11}` on `Fin 20`) witnesses jointly inhabiting all hypotheses of
  `outerContainer_shrinking`, `graph_container_lemma_indepset`,
  `graph_container_lemma_indepset_of_int`, `graph_container_family_indepset`,
  `graph_container_lemma_indepset_queries`, `graph_container_lemma_indepset_queries_of_int`,
  `indepSetStar_container_family_indexed`, and `indepSet_query_complexity`.
-/

namespace Papers.arxiv_2403_18777

open Cslib.DenseGraphTesting
open TauCeti
open Finset
open scoped symmDiff

public section

/-! ### 1. `(q, k)`-SAT & Hypergraph Container Witnesses -/

/-- Non-degenerate joint witness for `UniformCSP`, `IsSatisfiable`, `IsFar`,
`hypergraph_container_lemma_sat`, `hypergraph_container_family_sat`, and `sat_sample_complexity`:
on `Fin 4` (`q = 2`, `k = 2`), the `2`-coloring CSP of path `P_4` is satisfiable, while the
`2`-coloring CSP of `K_3 ⊔ K_1` is `exp (-9)`-far from satisfiable and has a non-degenerate
independent set `I` of size `2` in `cspHypergraph φ_far`. -/
theorem witness_sat_and_container :
    ∃ (φ_sat φ_far : UniformCSP 2 (Fin 4) 2) (I : Finset (Fin 4 × Fin 2)),
      φ_sat.IsSatisfiable ∧
      φ_far.IsFar (Real.exp (-9)) ∧
      Real.exp (-9) ≤ Real.exp (-8) ∧
      2 * 2 ≤ Fintype.card (Fin 4) ∧
      IsHyperIndepSet (cspHypergraph φ_far) I ∧
      #I = 2 := by
  let E_sat : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}
  let E_far : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {0, 2}}
  let mkColCSP (E : Finset (Finset (Fin 4))) (hE : ∀ e ∈ E, e.card = 2) :
      UniformCSP 2 (Fin 4) 2 :=
    { accepts := fun e a => e ∈ E → ∃ u ∈ e, ∃ v ∈ e, a u ≠ a v
      local_ext := fun e a b hab => by
        refine imp_congr_right fun _ => ?_
        constructor <;> rintro ⟨u, hu, v, hv, huv⟩
        · exact ⟨u, hu, v, hv, by rw [← hab u hu, ← hab v hv]; exact huv⟩
        · exact ⟨u, hu, v, hv, by rw [hab u hu, hab v hv]; exact huv⟩
      uniform := fun e he _ hmem => absurd (hE e hmem) he }
  let φ_sat : UniformCSP 2 (Fin 4) 2 := mkColCSP E_sat (by
    intro e he
    simp only [E_sat, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide)
  let φ_far : UniformCSP 2 (Fin 4) 2 := mkColCSP E_far (by
    intro e he
    simp only [E_far, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide)
  let I : Finset (Fin 4 × Fin 2) := {(0, 0), (1, 1)}
  have hsat : φ_sat.IsSatisfiable := by
    rw [UniformCSP.isSatisfiable_iff]
    refine ⟨fun v => if v.val % 2 = 0 then 0 else 1, UniformCSP.satisfies_iff.mpr fun e he => ?_⟩
    simp only [E_sat, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · exact ⟨1, by simp, 2, by simp, by decide⟩
    · exact ⟨2, by simp, 3, by simp, by decide⟩
  have hfar : φ_far.IsFar (Real.exp (-9)) := by
    rw [UniformCSP.isFar_iff_forall_falsified]
    intro a
    have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
    rw [hch]
    have hge1 : 1 ≤ #(φ_far.falsified a) := by
      have hex : ∃ e ∈ φ_far.falsified a, True := by
        by_cases h01 : a 0 = a 1
        · refine ⟨{0, 1}, UniformCSP.mem_falsified.mpr ⟨by decide, ?_⟩, trivial⟩
          intro hacc
          rcases hacc (by simp [E_far]) with ⟨u, hu, v, hv, huv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
        · by_cases h12 : a 1 = a 2
          · refine ⟨{1, 2}, UniformCSP.mem_falsified.mpr ⟨by decide, ?_⟩, trivial⟩
            intro hacc
            rcases hacc (by simp [E_far]) with ⟨u, hu, v, hv, huv⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
          · have h02 : a 0 = a 2 := by
              have ha0 := (a 0).isLt; have ha1 := (a 1).isLt; have ha2 := (a 2).isLt
              exact Fin.ext (by omega)
            refine ⟨{0, 2}, UniformCSP.mem_falsified.mpr ⟨by decide, ?_⟩, trivial⟩
            intro hacc
            rcases hacc (by simp [E_far]) with ⟨u, hu, v, hv, huv⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
      rcases hex with ⟨e, he, _⟩
      exact Finset.one_le_card.mpr ⟨e, he⟩
    have h6e : Real.exp (-9) * (6 : ℝ) ≤ 1 := by
      have he9 : (6 : ℝ) ≤ Real.exp 9 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp 9 := Real.exp_pos 9
      calc (Real.exp 9)⁻¹ * 6 = 6 / Real.exp 9 := by ring
        _ ≤ 1 := (div_le_one hpos).mpr he9
    have h1 : (1 : ℝ) ≤ (#(φ_far.falsified a) : ℝ) := by exact_mod_cast hge1
    push_cast
    linarith
  have hI : IsHyperIndepSet (cspHypergraph φ_far) I := by
    rw [isHyperIndepSet_iff]
    intro e he hsub
    have he2 : e.card = 2 := (cspHypergraph φ_far).edge_card e he
    have heq : e = I := Finset.eq_of_subset_of_card_le hsub (by simp [I, he2])
    subst heq
    have hmem := mem_cspHypergraph_edges.mp he
    rcases hmem.2.2 with ⟨a, ha, hnacc⟩
    apply hnacc
    have ha0 : a 0 = 0 := ha (0, 0) (by simp [I])
    have ha1 : a 1 = 1 := ha (1, 1) (by simp [I])
    have hvars : varsOf I = {0, 1} := by
      ext v
      simp only [mem_varsOf, I, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨c, h | h⟩
        · left; exact (Prod.mk.inj h).1
        · right; exact (Prod.mk.inj h).1
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl⟩
        · exact ⟨1, Or.inr rfl⟩
    rw [hvars]
    intro _
    exact ⟨0, by simp, 1, by simp, by simp [ha0, ha1]⟩
  refine ⟨φ_sat, φ_far, I, hsat, hfar, Real.exp_le_exp.mpr (by norm_num), by decide, hI,
    by decide⟩

/-! ### 2. `3`-Uniform Hypergraph `2`-Colorability Witness -/

/-- Non-degenerate `3`-uniform hypergraph witness (`q = 3`, `k = 2`, `Fin 6`): `H_sat` (two
`3`-edges) is `2`-colorable, while `H_far` (all `3`-subsets of `{0, 1, 2, 3, 4}`, with isolated
vertex `5`) is `(1 / 20)`-far from `2`-colorable. -/
theorem witness_hypergraph_kcol :
    ∃ (H_sat H_far : UniformHypergraph 3 (Fin 6)),
      H_sat.edges.Nonempty ∧
      IsHyperColorable H_sat 2 ∧
      IsHyperFar H_far (fun H => IsHyperColorable H 2) (1 / 20 : ℝ) := by
  let H_sat : UniformHypergraph 3 (Fin 6) :=
    { edges := {{0, 1, 2}, {2, 3, 4}}
      edge_card := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> decide }
  let S5 : Finset (Fin 6) := Finset.univ.erase 5
  let H_far : UniformHypergraph 3 (Fin 6) :=
    { edges := S5.powersetCard 3
      edge_card := fun e he => (Finset.mem_powersetCard.mp he).2 }
  have hsat : IsHyperColorable H_sat 2 := by
    rw [isHyperColorable_iff]
    refine ⟨fun v => if v = 2 then 1 else 0, fun e he => ?_⟩
    simp only [H_sat, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨0, by simp, 2, by simp, by decide⟩
    · exact ⟨2, by simp, 3, by simp, by decide⟩
  have hfar : IsHyperFar H_far (fun H => IsHyperColorable H 2) (1 / 20 : ℝ) := by
    rw [isHyperFar_iff]
    intro H' hH'
    rcases isHyperColorable_iff.mp hH' with ⟨c, hc⟩
    have hch : (Fintype.card (Fin 6)).choose 3 = 20 := by decide
    rw [hch]
    have hpart : #(S5.filter fun v => c v = 0) + #(S5.filter fun v => c v = 1) = 5 := by
      have hdisj : Disjoint (S5.filter fun v => c v = 0) (S5.filter fun v => c v = 1) := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        have h0 := (Finset.mem_filter.mp hv0).2
        have h1 := (Finset.mem_filter.mp hv1).2
        rw [h0] at h1
        exact absurd h1 (by decide)
      have hunion : (S5.filter fun v => c v = 0) ∪ (S5.filter fun v => c v = 1) = S5 := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv
          have hlt := (c v).isLt
          have h01 : c v = 0 ∨ c v = 1 := by
            rcases (show (c v).val = 0 ∨ (c v).val = 1 by omega) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          rcases h01 with h0 | h1
          · exact Or.inl ⟨hv, h0⟩
          · exact Or.inr ⟨hv, h1⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      decide
    have hmono : ∃ e ∈ H_far.edges, e ∉ H'.edges := by
      have hbig : 3 ≤ #(S5.filter fun v => c v = 0) ∨ 3 ≤ #(S5.filter fun v => c v = 1) := by
        omega
      rcases hbig with h0 | h1
      · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h0
        refine ⟨e, Finset.mem_powersetCard.mpr ⟨hesub.trans (Finset.filter_subset _ _), hecard⟩,
          fun heH' => ?_⟩
        rcases hc e heH' with ⟨u, hu, v, hv, huv⟩
        have hcu := (Finset.mem_filter.mp (hesub hu)).2
        have hcv := (Finset.mem_filter.mp (hesub hv)).2
        exact huv (hcu.trans hcv.symm)
      · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h1
        refine ⟨e, Finset.mem_powersetCard.mpr ⟨hesub.trans (Finset.filter_subset _ _), hecard⟩,
          fun heH' => ?_⟩
        rcases hc e heH' with ⟨u, hu, v, hv, huv⟩
        have hcu := (Finset.mem_filter.mp (hesub hu)).2
        have hcv := (Finset.mem_filter.mp (hesub hv)).2
        exact huv (hcu.trans hcv.symm)
    rcases hmono with ⟨e, heF, heH'⟩
    have h1 : 1 ≤ hyperEditDist H_far H' := by
      rw [hyperEditDist_eq_card]
      exact Finset.one_le_card.mpr ⟨e, Finset.mem_symmDiff.mpr (Or.inl ⟨heF, heH'⟩)⟩
    have h1r : (1 : ℝ) ≤ (hyperEditDist H_far H' : ℝ) := by exact_mod_cast h1
    norm_num
    linarith
  exact ⟨H_sat, H_far, ⟨{0, 1, 2}, by simp [H_sat]⟩, hsat, hfar⟩

/-! ### 3. Semi-Homogeneous `2`-Partition Property (`2`-SHPP) Witness -/

/-- Non-degenerate witness for `SemiHomogeneousPartitionProp 2` (`2`-colorability, which is
semi-homogeneous and not homogeneous): on `Fin 4`, `C_4` satisfies `Φ`, while `K_3 ⊔ K_1` is
`(1 / 32)`-far from `Φ.Satisfies`. -/
theorem witness_shpp :
    ∃ (Φ : SemiHomogeneousPartitionProp 2) (G_sat G_far : SimpleGraph (Fin 4)),
      Φ.Satisfies G_sat ∧
      IsFar G_far Φ.Satisfies (1 / 32 : ℝ) := by
  let Φ : SemiHomogeneousPartitionProp 2 :=
    { lower := fun _ _ => false
      upper := fun i j => i != j
      le_upper := fun _ _ h => Bool.noConfusion h
      lower_symm := fun _ _ => rfl
      upper_symm := fun i j => by
        by_cases h : i = j
        · subst h; simp
        · simp [bne, h, Ne.symm h] }
  let G_sat : SimpleGraph (Fin 4) :=
    { Adj := fun u v => (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩ }
  let G_far : SimpleGraph (Fin 4) :=
    { Adj := fun u v => u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hsat : Φ.Satisfies G_sat := by
    rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring]
    refine ⟨fun v => if v.val % 2 = 0 then 0 else 1, fun u v _ => ?_⟩
    constructor
    · intro hadj
      have hpar : u.val % 2 ≠ v.val % 2 := by rcases hadj with h | h <;> omega
      dsimp only [Φ]
      split_ifs with h1 h2
      · omega
      · decide
      · decide
      · omega
    · intro _; rfl
  have hfar : IsFar G_far Φ.Satisfies (1 / 32 : ℝ) := by
    classical
    rw [isFar_iff]
    intro H hH
    rw [SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring] at hH
    rcases hH with ⟨c, hc⟩
    have hge1 : 1 ≤ editDist G_far H := by
      have hex : ∃ u v : Fin 4, G_far.Adj u v ∧ ¬ H.Adj u v := by
        by_cases h01 : c 0 = c 1
        · refine ⟨0, 1, by decide, fun hadj => ?_⟩
          have hu := (hc 0 1 (by decide)).1 hadj
          simp [Φ, h01] at hu
        · by_cases h12 : c 1 = c 2
          · refine ⟨1, 2, by decide, fun hadj => ?_⟩
            have hu := (hc 1 2 (by decide)).1 hadj
            simp [Φ, h12] at hu
          · have h02 : c 0 = c 2 := by
              have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
              exact Fin.ext (by omega)
            refine ⟨0, 2, by decide, fun hadj => ?_⟩
            have hu := (hc 0 2 (by decide)).1 hadj
            simp [Φ, h02] at hu
      rcases hex with ⟨u, v, hG, hnH⟩
      rw [editDist_eq_card]
      refine Finset.one_le_card.mpr ⟨s(u, v), Finset.mem_symmDiff.mpr (Or.inl ⟨?_, ?_⟩)⟩
      · exact SimpleGraph.mem_edgeFinset.mpr hG
      · exact fun hm => hnH (SimpleGraph.mem_edgeFinset.mp hm)
    rw [Fintype.card_fin]
    have h1 : (1 : ℝ) ≤ (editDist G_far H : ℝ) := by exact_mod_cast hge1
    norm_num
    linarith
  exact ⟨Φ, G_sat, G_far, hsat, hfar⟩

/-! ### 4. `ρ`-IndepSet, Independent Set Stars & Container Lemma Witnesses -/

/-- Non-degenerate witness distinguishing independent set stars from independent sets (`Fin 6`)
and witnessing `HasRhoIndepSet (1 / 2)` on `C_6`. -/
theorem witness_indepSetStar_and_hasRhoIndepSet :
    ∃ (G_pos G_star : SimpleGraph (Fin 6)) (I J : Finset (Fin 6)),
      HasRhoIndepSet (1 / 2 : ℝ) G_pos ∧
      IsIndepSetStar G_star I J ∧
      #I = 2 ∧ #J = 2 ∧
      ¬ G_star.IsIndepSet ((I ∪ J : Finset (Fin 6)) : Set (Fin 6)) := by
  let G_pos : SimpleGraph (Fin 6) :=
    { Adj := fun u v => (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩ }
  let G_star : SimpleGraph (Fin 6) :=
    { Adj := fun u v =>
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
      symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
          exact absurd h1 (by decide)⟩ }
  let I : Finset (Fin 6) := {0, 1}
  let J : Finset (Fin 6) := {2, 3}
  have hpos : HasRhoIndepSet (1 / 2 : ℝ) G_pos := by
    rw [hasRhoIndepSet_iff]
    refine ⟨{0, 2, 4}, ?_, ?_⟩
    · intro u hu v hv huv hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [G_pos] at hadj huv
    · rw [Fintype.card_fin]
      have hc : #({0, 2, 4} : Finset (Fin 6)) = 3 := by decide
      rw [hc]; norm_num
  have hstar : IsIndepSetStar G_star I J := by
    rw [isIndepSetStar_iff]
    refine ⟨?_, by decide, ?_⟩
    · intro u hu v hv huv hadj
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [G_star] at hadj huv
    · intro u hu v hv hadj
      simp only [I, J, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [G_star] at hadj
  have hnot : ¬ G_star.IsIndepSet ((I ∪ J : Finset (Fin 6)) : Set (Fin 6)) := by
    intro hind
    exact hind (show (2 : Fin 6) ∈ ((I ∪ J : Finset (Fin 6)) : Set (Fin 6)) by simp [I, J])
      (show (3 : Fin 6) ∈ ((I ∪ J : Finset (Fin 6)) : Set (Fin 6)) by simp [I, J])
      (by decide) (by simp [G_star])
  exact ⟨G_pos, G_star, I, J, hpos, hstar, by decide, by decide, hnot⟩

/-- Non-degenerate joint witness for `outerContainer_shrinking`, `graph_container_lemma_indepset`,
`graph_container_lemma_indepset_of_int`, `graph_container_family_indepset`,
`graph_container_lemma_indepset_queries`, `graph_container_lemma_indepset_queries_of_int`, and
`indepSetStar_container_family_indexed`: on `Fin 20`, `G = K_9̄ ∨ K_{11}` is `(1 / 50)`-far from
`HasRhoIndepSet (1 / 2)` (with exact integer `ρ * n = 10`), and `I = D = {v | v.val < 9}` with
`t = 0`, `α = 1 / 20` jointly satisfies every hypothesis of `outerContainer_shrinking`. -/
theorem witness_outerContainer_shrinking_and_gcl :
    ∃ (G : SimpleGraph (Fin 20)) (I D : Finset (Fin 20)),
      IsFar G (HasRhoIndepSet (1 / 2 : ℝ)) (1 / 50 : ℝ) ∧
      G.IsIndepSet (I : Set (Fin 20)) ∧
      2 * 0 < #I ∧
      (1 / 2 : ℝ) * (Fintype.card (Fin 20) : ℝ) ≤ (#(starOuterContainer G I 0) : ℝ) ∧
      (1 / 20 : ℝ) ≤ Real.sqrt (1 / 50 : ℝ) / 2 ∧
      D ⊆ starOuterContainer G I 1 ∧
      (#D : ℝ) = ((1 / 2 : ℝ) - (1 / 20 : ℝ)) * (Fintype.card (Fin 20) : ℝ) ∧
      (∃ M : ℕ, (M : ℝ) = (1 / 2 : ℝ) * (Fintype.card (Fin 20) : ℝ)) ∧
      (SemiHomogeneousPartitionProp.inducedEdgeCount G D : ℝ) ≤
        3 / 8 * (1 / 50 : ℝ) * ((Fintype.card (Fin 20) : ℝ) ^ 2) ∧
      ((1 / 2 : ℝ) - Real.sqrt (1 / 50 : ℝ) / 2) * (Fintype.card (Fin 20) : ℝ) ≤
        (#(D ∩ starInnerContainer G I 1) : ℝ) := by
  classical
  let G : SimpleGraph (Fin 20) :=
    { Adj := fun u v => u ≠ v ∧ ¬ (u.val < 9 ∧ v.val < 9)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun ⟨a, b⟩ => h2 ⟨b, a⟩⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  let I : Finset (Fin 20) := Finset.univ.filter fun v => v.val < 9
  have hIcard : #I = 9 := by decide
  have hIind : G.IsIndepSet (I : Set (Fin 20)) := by
    intro u hu v hv _ hadj
    have hu9 : u.val < 9 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv9 : v.val < 9 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact hadj.2 ⟨hu9, hv9⟩
  have hfar : IsFar G (HasRhoIndepSet (1 / 2 : ℝ)) (1 / 50 : ℝ) := by
    rw [isFar_iff]
    intro H hH
    rcases hasRhoIndepSet_iff.mp hH with ⟨S, hSind, hScard⟩
    rw [Fintype.card_fin] at hScard
    have hS10 : 10 ≤ #S := by
      have : (10 : ℝ) ≤ (#S : ℝ) := by linarith
      exact_mod_cast this
    -- Since `#I = 9 < 10 ≤ #S`, some `w ∈ S` has `w.val ≥ 9`, so `w` is adjacent in `G` to all
    -- other `≥ 9` vertices of `S`, giving `≥ 9` edges of `G` inside `S` missing from `H`.
    have hnot_sub : ¬ S ⊆ I := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hwS, hwI⟩ := Finset.not_subset.mp hnot_sub
    have hw9 : ¬ w.val < 9 := fun hlt => hwI (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt⟩)
    let T : Finset (Sym2 (Fin 20)) := (S.erase w).image fun u => s(w, u)
    have hTcard : 9 ≤ #T := by
      have hinj : Set.InjOn (fun u : Fin 20 => s(w, u)) (S.erase w : Set (Fin 20)) := by
        intro u₁ _ u₂ hu₂ heq
        dsimp only at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd h1.symm (Finset.mem_erase.mp hu₂).1
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hwS]
      omega
    have hTsub : T ⊆ G.edgeFinset ∆ H.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
      have huw : u ≠ w := (Finset.mem_erase.mp hu).1
      have huS : u ∈ S := (Finset.mem_erase.mp hu).2
      have hadjG : G.Adj w u := ⟨huw.symm, fun h => hw9 h.1⟩
      refine Finset.mem_symmDiff.mpr (Or.inl ⟨SimpleGraph.mem_edgeFinset.mpr hadjG, ?_⟩)
      intro hmemH
      exact hSind hwS huS huw.symm (SimpleGraph.mem_edgeFinset.mp hmemH)
    have hge9 : 9 ≤ editDist G H := by
      rw [editDist_eq_card]
      exact hTcard.trans (Finset.card_le_card hTsub)
    rw [Fintype.card_fin]
    have h9r : (9 : ℝ) ≤ (editDist G H : ℝ) := by exact_mod_cast hge9
    norm_num
    linarith
  have hα_le : (1 / 20 : ℝ) ≤ Real.sqrt (1 / 50 : ℝ) / 2 := by
    have hsq : ((1 / 10 : ℝ)) ^ 2 ≤ (1 / 50 : ℝ) := by norm_num
    have hrt : (1 / 10 : ℝ) ≤ Real.sqrt (1 / 50 : ℝ) := by
      calc (1 / 10 : ℝ) = Real.sqrt ((1 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 / 50 : ℝ) := Real.sqrt_le_sqrt hsq
    linarith
  have hI_in_C1 : I ⊆ starInnerContainer G I 1 := core_subset_starInnerContainer G hIind 1
  have hI_in_D1 : I ⊆ starOuterContainer G I 1 :=
    hI_in_C1.trans (starInnerContainer_subset_outer G hIind 1)
  have hD_edges : SemiHomogeneousPartitionProp.inducedEdgeCount G I = 0 :=
    inducedEdgeCount_eq_zero_of_isIndepSet G hIind
  have hinter : I ∩ starInnerContainer G I 1 = I := Finset.inter_eq_left.mpr hI_in_C1
  refine ⟨G, I, I, hfar, hIind, by omega, ?_, hα_le, hI_in_D1, ?_,
    ⟨10, by rw [Fintype.card_fin]; norm_num⟩, ?_, ?_⟩
  · rw [(starContainers_zero G I).2.2, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [hIcard, Fintype.card_fin]; norm_num
  · rw [hD_edges, Nat.cast_zero, Fintype.card_fin]; norm_num
  · rw [hinter, hIcard, Fintype.card_fin]
    have h1 : (9 : ℝ) = ((1 / 2 : ℝ) - (1 / 20 : ℝ)) * (20 : ℝ) := by norm_num
    linarith

end

end Papers.arxiv_2403_18777
