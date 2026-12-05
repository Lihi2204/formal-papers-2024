module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVSKernelExec
import Mathlib.Tactic.Linarith

/-!
# Soundness and Vertex Bounds for `ucevsKernelRaw` and `ucivsKernelRaw` (`arXiv:2404.10023`, §3)
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Finset

private lemma minDegNat_pos_of_no_isolated {G : Graph}
    (hno : ∀ v : {x // x ∈ G.vertices}, ∃ w, G.induced.Adj v w)
    {v₀ : {x // x ∈ G.vertices}} (hv₀ : G.induced.degree v₀ = minDegNat G) :
    1 ≤ minDegNat G := by
  obtain ⟨w, hvw⟩ := hno v₀
  have hpos : 0 < G.induced.degree v₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G.induced _ _).mpr hvw⟩
  omega

/-- Soundness of `ucevsKernelRaw`: `(ucevsKernelRaw x) ∈ UCEVS ↔ x ∈ UCEVS`. -/
theorem ucevsKernelRaw_sound (x : Graph × ℕ) :
    ucevsKernelRaw x ∈ UCEVS ↔ x ∈ UCEVS := by
  rcases x with ⟨G_in, k⟩
  rw [ucevsKernelRaw_def]
  dsimp only
  set G := normalizeGraph G_in
  have hnd : G.vertices.Nodup := by
    rw [show G = normalizeGraph G_in from rfl, normalizeGraph_vertices]; exact List.nodup_range
  have hiso_in : (G, k) ∈ UCEVS ↔ (G_in, k) ∈ UCEVS :=
    UCEVS_iso_invariant G G_in k ⟨normalizeGraphIso G_in⟩
  rw [← hiso_in]
  by_cases hiso : hasIsolatedBool G = true
  · simp only [hiso, ↓reduceIte]
    have hiso' := (hasIsolatedBool_eq_true_iff G).mp hiso
    rw [show ((G, k) ∈ UCEVS) ↔ ∀ x y, ¬ G.induced.Adj x y from
      hasExclusiveSplitSeq_isolated_iff hiso']
    by_cases hedg : isEdgelessBool G = true
    · simp only [hedg, ↓reduceIte, graphK2_mem_UCEVS, true_iff]
      exact (isEdgelessBool_eq_true_iff G).mp hedg
    · simp only [hedg, Bool.false_eq_true, ↓reduceIte, graphP3_notMem_UCEVS,
        false_iff]
      intro h; exact hedg ((isEdgelessBool_eq_true_iff G).mpr h)
  · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
    have hno : ∀ v : {x // x ∈ G.vertices}, ∃ w, G.induced.Adj v w := by
      intro v
      by_contra hnone
      push Not at hnone
      exact hiso ((hasIsolatedBool_eq_true_iff G).mpr ⟨v, hnone⟩)
    by_cases hlen : G.vertices.length ≤ 2 * k
    · simp only [hlen, ↓reduceIte]
    · simp only [hlen, ↓reduceIte]
      have hcardV : Fintype.card {x // x ∈ G.vertices} = G.vertices.length := by
        rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin, Graph.length_distinctVertices,
          List.toFinset_card_of_nodup hnd]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        change (if isUniformClusterBool G = true then (graphK2, 0) else (graphP3, 0)) ∈ UCEVS ↔
          IsUniformClusterGraph G.induced
        by_cases hu : isUniformClusterBool G = true
        · simp only [hu, ↓reduceIte, graphK2_mem_UCEVS, true_iff]
          exact (isUniformClusterBool_eq_true_iff G).mp hu
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, graphP3_notMem_UCEVS,
            false_iff]
          intro h; exact hu ((isUniformClusterBool_eq_true_iff G).mpr h)
      · simp only [hk0, ↓reduceIte]
        have hne : G.vertices ≠ [] := fun h => by simp [h] at hlen
        obtain ⟨hmin, v₀, hv₀⟩ := minDegNat_spec G hnd hne
        set d := minDegNat G
        have hd1 : 1 ≤ d := minDegNat_pos_of_no_isolated hno hv₀
        have hhigh_card : (G.vertices.filter fun v => decide (d < degreeNat G v)).length =
            (Finset.univ.filter fun v : {x // x ∈ G.vertices} => d < G.induced.degree v).card := by
          have h1 := list_sum_map_eq_finset_sum hnd (fun v => decide (d < degreeNat G v))
            (fun _ => 1)
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const,
            decide_eq_true_eq] at h1
          rw [h1]
          congr 1; ext v; simp [degreeNat_eq_degree G v]
        have hallL_iff : (G.vertices.all fun v =>
            decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) = true ↔
            ∀ v : {x // x ∈ G.vertices}, G.induced.degree v = d →
              G.induced.IsNClique (d + 1) (closedNbhd G.induced v) := by
          simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
          constructor
          · intro hall v hdv
            rcases hall v.1 v.2 with hne' | hcl
            · rw [degreeNat_eq_degree G v] at hne'; exact absurd hdv hne'
            · rw [← hdv]; exact (isClosedNbhdCliqueBool_iff G v.2).mp hcl
          · intro hall v hv
            by_cases hdv : G.induced.degree ⟨v, hv⟩ = d
            · right; exact (isClosedNbhdCliqueBool_iff G hv).mpr (hdv.symm ▸ hall ⟨v, hv⟩ hdv)
            · left; rw [degreeNat_eq_degree G ⟨v, hv⟩]; exact hdv
        rw [show ((G, k) ∈ UCEVS) ↔ ∃ s P, IsKdEdgePartition G.induced s P ∧
            cliqueFamilyCost P ≤ k from ucevs_iff_weightedKdEdgePartition hno]
        have hRR1_s : ∀ s P, IsKdEdgePartition G.induced s P → cliqueFamilyCost P ≤ k →
            s = d + 1 ∧
            (Finset.univ.filter fun v : {x // x ∈ G.vertices} => d < G.induced.degree v).card ≤ k ∧
            (∀ v : {x // x ∈ G.vertices}, G.induced.degree v = d →
              G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) := by
          intro s P hP hcost
          obtain ⟨d', hs, _, hmin', ⟨v', hv'⟩, hU', hL', _⟩ :=
            ucvs_reductionRule1_sound hno (by omega) hP.toSigmaUniformCliqueCover hcost
          have hdeq : d' = d := by
            have h1 := hmin' v₀
            have h2 := hmin v'
            omega
          subst hdeq
          exact ⟨hs, hU', hL'⟩
        by_cases hbad : (decide (k < (G.vertices.filter fun v => decide (d < degreeNat G v)).length)
            || !(G.vertices.all fun v =>
              decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v)) = true
        · simp only [hbad, ↓reduceIte, graphP3_notMem_UCEVS, false_iff]
          rintro ⟨s, P, hP, hcost⟩
          obtain ⟨_, hU', hL'⟩ := hRR1_s s P hP hcost
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
          rcases hbad with hgt | hfal
          · omega
          · rw [hallL_iff.mpr hL'] at hfal; cases hfal
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hbad' : ¬ (k < (G.vertices.filter fun v => decide (d < degreeNat G v)).length) ∧
              (G.vertices.all fun v =>
                decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hbad
            cases ha : G.vertices.all (fun v =>
                decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) with
            | true => exact ⟨hbad.1, rfl⟩
            | false => exact absurd ha hbad.2
          have hU_le : (Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
              d < G.induced.degree v).card ≤ k := by omega
          have hLcl := hallL_iff.mp hbad'.2
          by_cases hdk : k ≤ d
          · simp only [hdk, ↓reduceIte]
            have hcase1 : (∃ s P, IsKdEdgePartition G.induced s P ∧ cliqueFamilyCost P ≤ k) ↔
                (forcedEdgeDisjBool G d && forcedCoversAllEdgesBool G d &&
                  decide (forcedCost G d ≤ k)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, forcedEdgeDisjBool_iff G hnd hLcl,
                forcedCoversAllEdgesBool_iff G hnd hLcl, forcedCost_eq_cliqueFamilyCost G hnd hLcl]
              constructor
              · rintro ⟨s, P, hP, hcost⟩
                obtain ⟨rfl, _, _⟩ := hRR1_s s P hP hcost
                have hPeq := ucvs_case1_unique_cover hdk hno hmin hU_le
                  hP.toSigmaUniformCliqueCover
                subst hPeq
                exact ⟨⟨hP.edge_disjoint, hP.covers_edges⟩, hcost⟩
              · rintro ⟨⟨hdisj, hcov⟩, hcost⟩
                refine ⟨d + 1, forcedCliques G.induced d, ⟨?_, hdisj, hcov⟩, hcost⟩
                intro Q hQ
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
                exact hLcl v (Finset.mem_filter.mp hv).2
            rw [hcase1]
            cases hchk : forcedEdgeDisjBool G d && forcedCoversAllEdgesBool G d &&
                decide (forcedCost G d ≤ k) with
            | true => simp [graphK2_mem_UCEVS]
            | false => simp [graphP3_notMem_UCEVS]
          · simp only [hdk, ↓reduceIte]
            have hdecomp := ucevs_residual_decomposition (k := k) hd1 hmin hLcl
            dsimp only at hdecomp
            have hfix_s : (∃ s P, IsKdEdgePartition G.induced s P ∧ cliqueFamilyCost P ≤ k) ↔
                ∃ P, IsKdEdgePartition G.induced (d + 1) P ∧ cliqueFamilyCost P ≤ k :=
              ⟨fun ⟨s, P, hP, hc⟩ => ⟨P, (hRR1_s s P hP hc).1 ▸ hP, hc⟩,
               fun ⟨P, hP, hc⟩ => ⟨d + 1, P, hP, hc⟩⟩
            rw [hfix_s, hdecomp]
            -- Match `nonActOk` and `c₀`
            let CL := forcedCliques G.induced d
            let remAdj : {x // x ∈ G.vertices} → {x // x ∈ G.vertices} → Prop :=
              fun u w => G.induced.Adj u w ∧ ∀ Q ∈ CL, ¬ (u ∈ Q ∧ w ∈ Q)
            let UactF : Finset {x // x ∈ G.vertices} := Finset.univ.filter fun u => ∃ w, remAdj u w
            have hUact_mem : ∀ u : {x // x ∈ G.vertices},
                (activeHighVerts G d).contains u.1 = true ↔ u ∈ UactF := by
              intro u
              rw [List.contains_eq_mem, decide_eq_true_eq]
              simp_rw [activeHighVerts_def]
              simp only [List.mem_filter, List.any_eq_true, UactF, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, w, hw, hrem⟩
                exact ⟨⟨w, hw⟩, (remAdjBool_iff G hnd hLcl u.2 hw).mp hrem⟩
              · rintro ⟨⟨w, hw⟩, hrem⟩
                exact ⟨u.2, w, hw, (remAdjBool_iff G hnd hLcl u.2 hw).mpr hrem⟩
            have hc0_eq : ucevsForcedBaseCost G d =
                (∑ u ∈ Finset.univ.filter (fun u : {x // x ∈ G.vertices} =>
                  u ∉ UactF ∧ d < G.induced.degree u), (cliqueFreq CL u - 1)) +
                (∑ u ∈ UactF, cliqueFreq CL u) := by
              rw [ucevsForcedBaseCost_def]
              dsimp only
              congr 1
              · rw [list_sum_map_eq_finset_sum hnd]
                refine Finset.sum_bij (fun a _ => a) ?_ (fun _ _ _ _ h => h) ?_ ?_
                · intro a ha
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                    Bool.not_eq_true', decide_eq_true_eq] at ha ⊢
                  refine ⟨fun h => ?_, by rw [← degreeNat_eq_degree G a]; exact ha.2⟩
                  have h1 := ha.1; rw [(hUact_mem a).mpr h] at h1; cases h1
                · intro a ha
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                    Bool.not_eq_true', decide_eq_true_eq] at ha ⊢
                  refine ⟨a, ⟨?_, (by rw [degreeNat_eq_degree G a]; exact ha.2)⟩, rfl⟩
                  cases hc : (activeHighVerts G d).contains a.1 with
                  | false => rfl
                  | true => exact absurd ((hUact_mem a).mp hc) ha.1
                · intro a _; exact congrArg (· - 1) (forcedFreq_eq_cliqueFreq G hnd hLcl a)
              · simp_rw [activeHighVerts_def]
                rw [list_sum_map_eq_finset_sum hnd]
                refine Finset.sum_bij (fun a _ => a) ?_ (fun _ _ _ _ h => h) ?_ ?_
                · intro a ha
                  have h1 := (Finset.mem_filter.mp ha).2
                  have h2 : a.1 ∈ activeHighVerts G d := List.mem_filter.mpr ⟨a.2, h1⟩
                  exact (hUact_mem a).mp (by rw [List.contains_eq_mem, decide_eq_true_eq]; exact h2)
                · intro a ha
                  have h2 : a.1 ∈ activeHighVerts G d := by
                    have := (hUact_mem a).mpr ha
                    rwa [List.contains_eq_mem, decide_eq_true_eq] at this
                  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (List.mem_filter.mp h2).2⟩,
                    rfl⟩
                · intro a _; exact forcedFreq_eq_cliqueFreq G hnd hLcl a
            have hnonAct_iff : (G.vertices.all fun u =>
                decide (degreeNat G u ≤ d) || (activeHighVerts G d).contains u ||
                  decide (1 ≤ forcedFreq G d u)) = true ↔
                ∀ u : {x // x ∈ G.vertices}, d < G.induced.degree u → u ∉ UactF →
                  1 ≤ cliqueFreq CL u := by
              simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · intro hall u hdeg hnot
                rcases hall u.1 u.2 with (hle | hact) | hfreq
                · rw [degreeNat_eq_degree G u] at hle; omega
                · exact absurd ((hUact_mem u).mp hact) hnot
                · rwa [← forcedFreq_eq_cliqueFreq G hnd hLcl u]
              · intro hall u hu
                by_cases hle : G.induced.degree ⟨u, hu⟩ ≤ d
                · left; left; rw [degreeNat_eq_degree G ⟨u, hu⟩]; exact hle
                · by_cases hact : (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∈ UactF
                  · left; right; exact (hUact_mem ⟨u, hu⟩).mpr hact
                  · right; rw [forcedFreq_eq_cliqueFreq G hnd hLcl ⟨u, hu⟩]
                    exact hall ⟨u, hu⟩ (by omega) hact
            by_cases hfail : (!forcedEdgeDisjBool G d ||
                !(G.vertices.all fun u => decide (degreeNat G u ≤ d) ||
                  (activeHighVerts G d).contains u || decide (1 ≤ forcedFreq G d u)) ||
                decide (k < ucevsForcedBaseCost G d)) = true
            · simp only [hfail, ↓reduceIte, graphP3_notMem_UCEVS, false_iff]
              rintro ⟨h1, h2, h3, _⟩
              simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hfail
              rcases hfail with (hf1 | hf2) | hf3
              · rw [(forcedEdgeDisjBool_iff G hnd hLcl).mpr h1] at hf1; cases hf1
              · rw [hnonAct_iff.mpr h2] at hf2; cases hf2
              · have hc0_le' : ucevsForcedBaseCost G d ≤ k := by
                  rw [hc0_eq]; exact h3
                omega
            · simp only [hfail, Bool.false_eq_true, ↓reduceIte]
              have hok : (∀ Q₁ ∈ CL, ∀ Q₂ ∈ CL, Q₁ ≠ Q₂ → (Q₁ ∩ Q₂).card ≤ 1) ∧
                  (∀ u : {x // x ∈ G.vertices}, d < G.induced.degree u → u ∉ UactF →
                    1 ≤ cliqueFreq CL u) ∧
                  ucevsForcedBaseCost G d ≤ k := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hfail
                refine ⟨(forcedEdgeDisjBool_iff G hnd hLcl).mp ?_, hnonAct_iff.mp ?_,
                  Nat.le_of_not_lt hfail.2⟩
                · cases h : forcedEdgeDisjBool G d with
                  | true => rfl
                  | false => exact absurd h hfail.1.1
                · cases h : G.vertices.all (fun u => decide (degreeNat G u ≤ d) ||
                      (activeHighVerts G d).contains u || decide (1 ≤ forcedFreq G d u)) with
                  | true => rfl
                  | false => exact absurd h hfail.1.2
              have hc0_le : (∑ u ∈ Finset.univ.filter (fun u : {x // x ∈ G.vertices} =>
                  u ∉ UactF ∧ d < G.induced.degree u), (cliqueFreq CL u - 1)) +
                  (∑ u ∈ UactF, cliqueFreq CL u) ≤ k := hc0_eq ▸ hok.2.2
              by_cases hemp : (activeHighVerts G d).isEmpty = true
              · simp only [hemp, ↓reduceIte, graphK2_mem_UCEVS, true_iff]
                refine ⟨hok.1, hok.2.1, hc0_le, ∅, ⟨fun _ h => by simp at h,
                  fun _ h => by simp at h, fun a _ _ => ?_⟩,
                  by simp_rw [cliqueFamilyCost_def, cliqueFreq_def]; simp⟩
                have haM : a.1.1 ∈ activeHighVerts G d := by
                  have := (hUact_mem a.1).mpr a.2
                  rwa [List.contains_eq_mem, decide_eq_true_eq] at this
                rw [List.isEmpty_iff.mp hemp] at haM; cases haM
              · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                let k_rem := k - ucevsForcedBaseCost G d
                let t := k_rem / (d + 1) + 1
                have ht : k_rem + 1 ≤ t * (d + 1) := by
                  have hmod := Nat.div_add_mod k_rem (d + 1)
                  have hlt := Nat.mod_lt k_rem (by omega : 0 < d + 1)
                  dsimp only [t]; nlinarith
                obtain ⟨isoRem⟩ := ucevsRemGraph_iso G hnd hLcl
                obtain ⟨isoSum⟩ := disjointUnionCliquesGraph_iso (ucevsRemGraph G d) t (d + 1)
                have hnoRem : ∀ a : {v // v ∈ (ucevsRemGraph G d).vertices},
                    ∃ b, (ucevsRemGraph G d).induced.Adj a b := by
                  intro a
                  have hact : (isoRem a).1 ∈ UactF := (isoRem a).2
                  obtain ⟨w, hrem⟩ := (Finset.mem_filter.mp hact).2
                  have hwAct : w ∈ UactF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isoRem a).1,
                    hrem.1.symm, fun Q hQ ⟨h1, h2⟩ => hrem.2 Q hQ ⟨h2, h1⟩⟩
                  refine ⟨isoRem.symm ⟨w, hwAct⟩, ?_⟩
                  rw [← isoRem.map_rel_iff, isoRem.apply_symm_apply]
                  exact hrem
                have hgad := disjoint_union_cliques_ucevs_iff (H := (ucevsRemGraph G d).induced)
                  (d := d) (t := t) (k := k_rem) hd1 ht hnoRem
                dsimp only at hgad
                have hisoU : (disjointUnionCliquesGraph (ucevsRemGraph G d) t (d + 1), k_rem) ∈
                    UCEVS ↔ ∃ P, IsKdEdgePartition (ucevsRemGraph G d).induced (d + 1) P ∧
                      cliqueFamilyCost P ≤ k_rem := by
                  refine Iff.trans ⟨hasExclusiveSplitSeq_of_iso
                      { toEquiv := isoSum.toEquiv
                        map_rel_iff' := by
                          intro a b
                          refine Iff.trans ?_ (isoSum.map_rel_iff (a := a) (b := b))
                          cases isoSum a <;> cases isoSum b <;> rfl },
                    hasExclusiveSplitSeq_of_iso
                      { toEquiv := isoSum.toEquiv.symm
                        map_rel_iff' := by
                          intro a b
                          refine (isoSum.symm.map_rel_iff (a := a) (b := b)).trans ?_
                          cases a <;> cases b <;> rfl }⟩ hgad
                rw [hisoU]
                have hpart_iso : (∃ P, IsKdEdgePartition (ucevsRemGraph G d).induced (d + 1) P ∧
                    cliqueFamilyCost P ≤ k_rem) ↔
                    ∃ P, IsKdEdgePartition
                      ({ Adj := fun a b : {u : {x // x ∈ G.vertices} // u ∈ UactF} =>
                          remAdj a.1 b.1
                         symm := ⟨fun _ _ ⟨h1, h2⟩ =>
                          ⟨h1.symm, fun Q hQ ⟨hb, ha⟩ => h2 Q hQ ⟨ha, hb⟩⟩⟩
                         loopless := ⟨fun a ⟨h1, _⟩ => G.induced.loopless.irrefl a.1 h1⟩ } :
                        SimpleGraph _) (d + 1) P ∧ cliqueFamilyCost P ≤ k_rem := by
                  have hmap : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
                      {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂),
                      (∃ P, IsKdEdgePartition G₁ (d + 1) P ∧ cliqueFamilyCost P ≤ k_rem) →
                      (∃ P, IsKdEdgePartition G₂ (d + 1) P ∧ cliqueFamilyCost P ≤ k_rem) := by
                    intro V W _ _ _ _ G₁ G₂ e ⟨P, hP, hcost⟩
                    refine ⟨P.image (Finset.image e), ⟨?_, ?_, ?_⟩, ?_⟩
                    · intro Q' hQ'
                      obtain ⟨Q, hQP, rfl⟩ := Finset.mem_image.mp hQ'
                      refine ⟨?_, by rw [Finset.card_image_of_injective _ e.injective,
                        (hP.isNClique Q hQP).2]⟩
                      intro a ha b hb hab
                      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
                      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
                      exact e.map_rel_iff.mpr ((hP.isNClique Q hQP).1 hx hy
                        (fun h => hab (congrArg e h)))
                    · intro Q₁' h₁ Q₂' h₂ hne
                      obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp h₁
                      obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp h₂
                      have hne' : Q₁ ≠ Q₂ := fun h => hne (congrArg (Finset.image e) h)
                      have heq : Q₁.image e ∩ Q₂.image e = (Q₁ ∩ Q₂).image e := by
                        ext z; simp only [Finset.mem_inter, Finset.mem_image]
                        constructor
                        · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
                          exact ⟨x, ⟨hx, e.injective hxy ▸ hy⟩, rfl⟩
                        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
                      rw [heq, Finset.card_image_of_injective _ e.injective]
                      exact hP.edge_disjoint Q₁ hQ₁ Q₂ hQ₂ hne'
                    · intro a b hab
                      obtain ⟨Q, hQP, haQ, hbQ⟩ := hP.covers_edges (e.symm a) (e.symm b)
                        (e.symm.map_rel_iff.mpr hab)
                      exact ⟨Q.image e, Finset.mem_image.mpr ⟨Q, hQP, rfl⟩,
                        Finset.mem_image.mpr ⟨e.symm a, haQ, by simp⟩,
                        Finset.mem_image.mpr ⟨e.symm b, hbQ, by simp⟩⟩
                    · have hfreq : ∀ w : W, cliqueFreq (P.image (Finset.image e)) w =
                          cliqueFreq P (e.symm w) := fun w => by
                        simp_rw [cliqueFreq_def]
                        refine (Finset.card_bij (fun Q _ => Q.image e) ?_ ?_ ?_).symm
                        · intro Q hQ
                          obtain ⟨hQP, hwQ⟩ := Finset.mem_filter.mp hQ
                          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Q, hQP, rfl⟩,
                            Finset.mem_image.mpr ⟨e.symm w, hwQ, by simp⟩⟩
                        · intro Q₁ _ Q₂ _ heq
                          ext x
                          have h1 : e x ∈ Q₁.image e ↔ e x ∈ Q₂.image e := by rw [heq]
                          simpa [e.injective.eq_iff] using h1
                        · intro Q' hQ'
                          obtain ⟨hQ'P, hwQ'⟩ := Finset.mem_filter.mp hQ'
                          obtain ⟨Q, hQP, rfl⟩ := Finset.mem_image.mp hQ'P
                          obtain ⟨x, hxQ, hxw⟩ := Finset.mem_image.mp hwQ'
                          have hx : x = e.symm w := by rw [← hxw]; simp
                          exact ⟨Q, Finset.mem_filter.mpr ⟨hQP, hx ▸ hxQ⟩, rfl⟩
                      simp_rw [cliqueFamilyCost_def]
                      simp_rw [hfreq]
                      have hsum := Equiv.sum_comp e.symm.toEquiv (fun v => cliqueFreq P v - 1)
                      exact hsum.le.trans hcost
                  exact ⟨hmap isoRem, hmap isoRem.symm⟩
                rw [hpart_iso]
                have hk_eq : k_rem = k - ((∑ u ∈ Finset.univ.filter
                    (fun u : {x // x ∈ G.vertices} => u ∉ UactF ∧ d < G.induced.degree u),
                    (cliqueFreq CL u - 1)) + ∑ u ∈ UactF, cliqueFreq CL u) := by
                  dsimp only [k_rem]; rw [hc0_eq]
                rw [hk_eq]
                exact ⟨fun h => ⟨hok.1, hok.2.1, hc0_le, h⟩, fun h => h.2.2.2⟩

/-- Soundness of `ucivsKernelRaw`: `(ucivsKernelRaw x) ∈ UCIVS ↔ x ∈ UCIVS`. -/
theorem ucivsKernelRaw_sound (x : Graph × ℕ) :
    ucivsKernelRaw x ∈ UCIVS ↔ x ∈ UCIVS := by
  rcases x with ⟨G_in, k⟩
  rw [ucivsKernelRaw_def]
  dsimp only
  set G := normalizeGraph G_in
  have hnd : G.vertices.Nodup := by
    rw [show G = normalizeGraph G_in from rfl, normalizeGraph_vertices]; exact List.nodup_range
  have hiso_in : (G, k) ∈ UCIVS ↔ (G_in, k) ∈ UCIVS :=
    UCIVS_iso_invariant G G_in k ⟨normalizeGraphIso G_in⟩
  rw [← hiso_in]
  by_cases hiso : hasIsolatedBool G = true
  · simp only [hiso, ↓reduceIte]
    have hiso' := (hasIsolatedBool_eq_true_iff G).mp hiso
    rw [show ((G, k) ∈ UCIVS) ↔ ∀ x y, ¬ G.induced.Adj x y from
      hasInclusiveSplitSeq_isolated_iff hiso']
    by_cases hedg : isEdgelessBool G = true
    · simp only [hedg, ↓reduceIte, graphK2_mem_UCIVS, true_iff]
      exact (isEdgelessBool_eq_true_iff G).mp hedg
    · simp only [hedg, Bool.false_eq_true, ↓reduceIte, graphP3_notMem_UCIVS,
        false_iff]
      intro h; exact hedg ((isEdgelessBool_eq_true_iff G).mpr h)
  · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
    have hno : ∀ v : {x // x ∈ G.vertices}, ∃ w, G.induced.Adj v w := by
      intro v; by_contra hnone; push Not at hnone
      exact hiso ((hasIsolatedBool_eq_true_iff G).mpr ⟨v, hnone⟩)
    by_cases hlen : G.vertices.length ≤ 2 * k
    · simp only [hlen, ↓reduceIte]
    · simp only [hlen, ↓reduceIte]
      have hcardV : Fintype.card {x // x ∈ G.vertices} = G.vertices.length := by
        rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin, Graph.length_distinctVertices,
          List.toFinset_card_of_nodup hnd]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        change (if isUniformClusterBool G = true then (graphK2, 0) else (graphP3, 0)) ∈ UCIVS ↔
          IsUniformClusterGraph G.induced
        by_cases hu : isUniformClusterBool G = true
        · simp only [hu, ↓reduceIte, graphK2_mem_UCIVS, true_iff]
          exact (isUniformClusterBool_eq_true_iff G).mp hu
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, graphP3_notMem_UCIVS,
            false_iff]
          intro h; exact hu ((isUniformClusterBool_eq_true_iff G).mpr h)
      · simp only [hk0, ↓reduceIte]
        have hne : G.vertices ≠ [] := fun h => by simp [h] at hlen
        obtain ⟨hmin, v₀, hv₀⟩ := minDegNat_spec G hnd hne
        set d := minDegNat G
        have hd1 : 1 ≤ d := minDegNat_pos_of_no_isolated hno hv₀
        have hhigh_card : (G.vertices.filter fun v => decide (d < degreeNat G v)).length =
            (Finset.univ.filter fun v : {x // x ∈ G.vertices} => d < G.induced.degree v).card := by
          have h1 := list_sum_map_eq_finset_sum hnd (fun v => decide (d < degreeNat G v))
            (fun _ => 1)
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const,
            decide_eq_true_eq] at h1
          rw [h1]; congr 1; ext v; simp [degreeNat_eq_degree G v]
        have hallL_iff : (G.vertices.all fun v =>
            decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) = true ↔
            ∀ v : {x // x ∈ G.vertices}, G.induced.degree v = d →
              G.induced.IsNClique (d + 1) (closedNbhd G.induced v) := by
          simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
          constructor
          · intro hall v hdv
            rcases hall v.1 v.2 with hne' | hcl
            · rw [degreeNat_eq_degree G v] at hne'; exact absurd hdv hne'
            · rw [← hdv]; exact (isClosedNbhdCliqueBool_iff G v.2).mp hcl
          · intro hall v hv
            by_cases hdv : G.induced.degree ⟨v, hv⟩ = d
            · right; exact (isClosedNbhdCliqueBool_iff G hv).mpr (hdv.symm ▸ hall ⟨v, hv⟩ hdv)
            · left; rw [degreeNat_eq_degree G ⟨v, hv⟩]; exact hdv
        rw [show ((G, k) ∈ UCIVS) ↔ ∃ s C, IsSigmaUniformCliqueCover G.induced s C ∧
            cliqueFamilyCost C ≤ k from ucivs_iff_sigmaUniformCliqueCover_cost hno]
        have hRR1_s : ∀ s C, IsSigmaUniformCliqueCover G.induced s C → cliqueFamilyCost C ≤ k →
            s = d + 1 ∧
            (Finset.univ.filter fun v : {x // x ∈ G.vertices} => d < G.induced.degree v).card ≤ k ∧
            (∀ v : {x // x ∈ G.vertices}, G.induced.degree v = d →
              G.induced.IsNClique (d + 1) (closedNbhd G.induced v)) ∧
            forcedCliques G.induced d ⊆ C := by
          intro s C hC hcost
          obtain ⟨d', hs, _, hmin', ⟨v', hv'⟩, hU', hL', hsub'⟩ :=
            ucvs_reductionRule1_sound hno (by omega) hC hcost
          have hdeq : d' = d := by have h1 := hmin' v₀; have h2 := hmin v'; omega
          subst hdeq
          exact ⟨hs, hU', hL', hsub'⟩
        by_cases hbad : (decide (k < (G.vertices.filter fun v => decide (d < degreeNat G v)).length)
            || !(G.vertices.all fun v =>
              decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v)) = true
        · simp only [hbad, ↓reduceIte, graphP3_notMem_UCIVS, false_iff]
          rintro ⟨s, C, hC, hcost⟩
          obtain ⟨_, hU', hL', _⟩ := hRR1_s s C hC hcost
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
          rcases hbad with hgt | hfal
          · omega
          · rw [hallL_iff.mpr hL'] at hfal; cases hfal
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hbad' : ¬ (k < (G.vertices.filter fun v => decide (d < degreeNat G v)).length) ∧
              (G.vertices.all fun v =>
                decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hbad
            cases ha : G.vertices.all (fun v =>
                decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) with
            | true => exact ⟨hbad.1, rfl⟩
            | false => exact absurd ha hbad.2
          have hU_le : (Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
              d < G.induced.degree v).card ≤ k := by omega
          have hLcl := hallL_iff.mp hbad'.2
          by_cases hdk : k ≤ d
          · simp only [hdk, ↓reduceIte]
            have hcase1 : (∃ s C, IsSigmaUniformCliqueCover G.induced s C ∧
              cliqueFamilyCost C ≤ k) ↔
                (forcedCoversAllEdgesBool G d && decide (forcedCost G d ≤ k)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq,
                forcedCoversAllEdgesBool_iff G hnd hLcl, forcedCost_eq_cliqueFamilyCost G hnd hLcl]
              constructor
              · rintro ⟨s, C, hC, hcost⟩
                obtain ⟨rfl, _, _, _⟩ := hRR1_s s C hC hcost
                have hCeq := ucvs_case1_unique_cover hdk hno hmin hU_le hC
                subst hCeq
                exact ⟨hC.covers_edges, hcost⟩
              · rintro ⟨hcov, hcost⟩
                refine ⟨d + 1, forcedCliques G.induced d, ⟨?_, hcov⟩, hcost⟩
                intro Q hQ
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
                exact hLcl v (Finset.mem_filter.mp hv).2
            rw [hcase1]
            cases hchk : forcedCoversAllEdgesBool G d && decide (forcedCost G d ≤ k) with
            | true => simp [graphK2_mem_UCIVS]
            | false => simp [graphP3_notMem_UCIVS]
          · simp only [hdk, ↓reduceIte]
            by_cases hfc : k < forcedCost G d
            · simp only [hfc, decide_true, ↓reduceIte, graphP3_notMem_UCIVS,
              false_iff]
              rintro ⟨s, C, hC, hcost⟩
              obtain ⟨_, _, _, hsub⟩ := hRR1_s s C hC hcost
              have hmono : cliqueFamilyCost (forcedCliques G.induced d) ≤ cliqueFamilyCost C := by
                simp_rw [cliqueFamilyCost_def, cliqueFreq_def]
                exact Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right
                  (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) 1
              rw [forcedCost_eq_cliqueFamilyCost G hnd hLcl] at hfc
              omega
            · simp only [hfc, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hfix_s : (∃ s C, IsSigmaUniformCliqueCover G.induced s C ∧
                  cliqueFamilyCost C ≤ k) ↔
                  ∃ C, IsSigmaUniformCliqueCover G.induced (d + 1) C ∧ cliqueFamilyCost C ≤ k :=
                ⟨fun ⟨s, C, hC, hc⟩ => ⟨C, (hRR1_s s C hC hc).1 ▸ hC, hc⟩,
                 fun ⟨C, hC, hc⟩ => ⟨d + 1, C, hC, hc⟩⟩
              obtain ⟨hnoCore, hdecomp⟩ := ucivs_core_decomposition (k := k) hd1 hmin hLcl
              rw [hfix_s, hdecomp]
              obtain ⟨isoCore⟩ := inducedSubgraphList_core_iso G d
              by_cases hemp : (ucivsCoreVerts G d).isEmpty = true
              · simp only [hemp, ↓reduceIte, graphK2_mem_UCIVS, true_iff]
                refine ⟨∅, ⟨fun _ h => by simp at h, fun a _ _ => ?_⟩,
                  by simp_rw [cliqueFamilyCost_def, cliqueFreq_def]; simp⟩
                let x : ℕ := (isoCore.symm a).1
                have hx : x ∈ ucivsCoreVerts G d := (isoCore.symm a).2
                rw [List.isEmpty_iff.mp hemp] at hx; cases hx
              · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                let t := k / (d + 1) + 1
                have ht : k + 1 ≤ t * (d + 1) := by
                  have hmod := Nat.div_add_mod k (d + 1)
                  have hlt := Nat.mod_lt k (by omega : 0 < d + 1)
                  dsimp only [t]; nlinarith
                obtain ⟨isoSum⟩ :=
                  disjointUnionCliquesGraph_iso (inducedSubgraphList G (ucivsCoreVerts G d)) t (d +
                    1)
                have hnoSub :
                    ∀ a : {v // v ∈ (inducedSubgraphList G (ucivsCoreVerts G d)).vertices},
                    ∃ b, (inducedSubgraphList G (ucivsCoreVerts G d)).induced.Adj a b := fun a => by
                  obtain ⟨b, hab⟩ := hnoCore (isoCore a)
                  exact ⟨isoCore.symm b, by rw [← isoCore.map_rel_iff]; simpa using hab⟩
                have hgad := disjoint_union_cliques_ucivs_iff
                  (H := (inducedSubgraphList G (ucivsCoreVerts G d)).induced)
                  (d := d) (t := t) (k := k) hd1 ht hnoSub
                dsimp only at hgad
                have hisoU : (disjointUnionCliquesGraph
                    (inducedSubgraphList G (ucivsCoreVerts G d)) t (d + 1), k) ∈ UCIVS ↔
                    ∃ C, IsSigmaUniformCliqueCover
                      (inducedSubgraphList G (ucivsCoreVerts G d)).induced (d + 1) C ∧
                      cliqueFamilyCost C ≤ k := by
                  refine Iff.trans ⟨hasInclusiveSplitSeq_of_iso
                      { toEquiv := isoSum.toEquiv
                        map_rel_iff' := by
                          intro a b
                          refine Iff.trans ?_ (isoSum.map_rel_iff (a := a) (b := b))
                          cases isoSum a <;> cases isoSum b <;> rfl },
                    hasInclusiveSplitSeq_of_iso
                      { toEquiv := isoSum.toEquiv.symm
                        map_rel_iff' := by
                          intro a b
                          refine (isoSum.symm.map_rel_iff (a := a) (b := b)).trans ?_
                          cases a <;> cases b <;> rfl }⟩ hgad
                rw [hisoU]
                have hcov_iso : ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
                  [DecidableEq W]
                    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂),
                    (∃ C, IsSigmaUniformCliqueCover G₁ (d + 1) C ∧ cliqueFamilyCost C ≤ k) →
                    (∃ C, IsSigmaUniformCliqueCover G₂ (d + 1) C ∧ cliqueFamilyCost C ≤ k) := by
                  intro V W _ _ _ _ G₁ G₂ e ⟨C, hC, hcost⟩
                  refine ⟨C.image (Finset.image e), ⟨?_, ?_⟩, ?_⟩
                  · intro Q' hQ'
                    obtain ⟨Q, hQC, rfl⟩ := Finset.mem_image.mp hQ'
                    refine ⟨?_, by rw [Finset.card_image_of_injective _ e.injective,
                      (hC.isNClique Q hQC).2]⟩
                    intro a ha b hb hab
                    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
                    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
                    exact e.map_rel_iff.mpr ((hC.isNClique Q hQC).1 hx hy
                      (fun h => hab (congrArg e h)))
                  · intro a b hab
                    obtain ⟨Q, hQC, haQ, hbQ⟩ := hC.covers_edges (e.symm a) (e.symm b)
                      (e.symm.map_rel_iff.mpr hab)
                    exact ⟨Q.image e, Finset.mem_image.mpr ⟨Q, hQC, rfl⟩,
                      Finset.mem_image.mpr ⟨e.symm a, haQ, by simp⟩,
                      Finset.mem_image.mpr ⟨e.symm b, hbQ, by simp⟩⟩
                  · have hfreq : ∀ w : W, cliqueFreq (C.image (Finset.image e)) w =
                        cliqueFreq C (e.symm w) := fun w => by
                      simp_rw [cliqueFreq_def]
                      refine (Finset.card_bij (fun Q _ => Q.image e) ?_ ?_ ?_).symm
                      · intro Q hQ
                        obtain ⟨hQC, hwQ⟩ := Finset.mem_filter.mp hQ
                        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Q, hQC, rfl⟩,
                          Finset.mem_image.mpr ⟨e.symm w, hwQ, by simp⟩⟩
                      · intro Q₁ _ Q₂ _ heq
                        ext x
                        have h1 : e x ∈ Q₁.image e ↔ e x ∈ Q₂.image e := by rw [heq]
                        simpa [e.injective.eq_iff] using h1
                      · intro Q' hQ'
                        obtain ⟨hQ'C, hwQ'⟩ := Finset.mem_filter.mp hQ'
                        obtain ⟨Q, hQC, rfl⟩ := Finset.mem_image.mp hQ'C
                        obtain ⟨x, hxQ, hxw⟩ := Finset.mem_image.mp hwQ'
                        have hx : x = e.symm w := by rw [← hxw]; simp
                        exact ⟨Q, Finset.mem_filter.mpr ⟨hQC, hx ▸ hxQ⟩, rfl⟩
                    simp_rw [cliqueFamilyCost_def]
                    simp_rw [hfreq]
                    have hsum := Equiv.sum_comp e.symm.toEquiv (fun v => cliqueFreq C v - 1)
                    exact hsum.le.trans hcost
                exact ⟨hcov_iso isoCore, hcov_iso isoCore.symm⟩

/-! ### Section 7: Parameter Non-Increase and Vertex Bounds -/

theorem distinctVertices_length_disjointUnionCliques (H : Graph) (t s : ℕ) :
    (disjointUnionCliquesGraph H t s).distinctVertices.length =
      H.distinctVertices.length + t * s := by
  simp_rw [disjointUnionCliquesGraph_def]
  rw [Graph.length_distinctVertices, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range, normalizeGraph_vertices, List.length_range]

theorem ucevsKernelRaw_param_le (x : Graph × ℕ) : (ucevsKernelRaw x).2 ≤ x.2 := by
  rw [ucevsKernelRaw_def]
  dsimp only
  split_ifs <;> omega

theorem ucivsKernelRaw_param_le (x : Graph × ℕ) : (ucivsKernelRaw x).2 ≤ x.2 := by
  rw [ucivsKernelRaw_def]
  dsimp only
  split_ifs <;> omega

/-- **Linear vertex bound for `UCEVS`**: `(ucevsKernelRaw x).1` has at most `3k + 3 ≤ 4k + 3`
vertices unconditionally, and at most `max (3 * k) 3 ≤ 4 * k` vertices whenever `k ≥ 1`. -/
theorem ucevsKernelRaw_verts_le (x : Graph × ℕ) :
    (ucevsKernelRaw x).1.distinctVertices.length ≤ max (3 * x.2) 3 := by
  rcases x with ⟨G_in, k⟩
  rw [ucevsKernelRaw_def]
  dsimp only
  set G := normalizeGraph G_in
  have hnd : G.vertices.Nodup := by
    rw [show G = normalizeGraph G_in from rfl, normalizeGraph_vertices]; exact List.nodup_range
  have hK2 : graphK2.distinctVertices.length = 2 := by
    rw [Graph.length_distinctVertices]; decide
  have hP3 : graphP3.distinctVertices.length = 3 := by
    rw [Graph.length_distinctVertices]; decide
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · rw [hK2]; omega
  · rw [hP3]; omega
  · rw [Graph.length_distinctVertices, List.toFinset_card_of_nodup hnd]; omega
  · rw [hK2]; omega
  · rw [hP3]; omega
  · rw [hP3]; omega
  · rw [hK2]; omega
  · rw [hP3]; omega
  · rw [hP3]; omega
  · rw [hK2]; omega
  · rw [distinctVertices_length_disjointUnionCliques]
    set d := minDegNat G
    set k_rem := k - ucevsForcedBaseCost G d
    set t := k_rem / (d + 1) + 1
    have hne : G.vertices ≠ [] := fun h => by rw [h] at h3; simp at h3
    obtain ⟨hmin, v₀, hv₀⟩ := minDegNat_spec G hnd hne
    have hno : ∀ v : {x // x ∈ G.vertices}, ∃ w, G.induced.Adj v w := fun v => by
      by_contra hn; push Not at hn; exact h1 ((hasIsolatedBool_eq_true_iff G).mpr ⟨v, hn⟩)
    have hd1 : 1 ≤ d := minDegNat_pos_of_no_isolated hno hv₀
    have hbad' : ¬ (k < (G.vertices.filter fun v => decide (d < degreeNat G v)).length) ∧
        (G.vertices.all fun v =>
          decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at h6
      cases ha : G.vertices.all (fun v =>
          decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) with
      | true => exact ⟨h6.1, rfl⟩
      | false => exact absurd ha h6.2
    have hLcl : ∀ v : {x // x ∈ G.vertices}, G.induced.degree v = d →
        G.induced.IsNClique (d + 1) (closedNbhd G.induced v) := by
      intro v hdv
      have ha := List.all_eq_true.mp hbad'.2 v.1 v.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq] at ha
      rcases ha with hne' | hcl
      · rw [degreeNat_eq_degree G v] at hne'; exact absurd hdv hne'
      · rw [← hdv]; exact (isClosedNbhdCliqueBool_iff G v.2).mp hcl
    have hUact_le : (ucevsRemGraph G d).distinctVertices.length ≤ k := by
      have hsub : (activeHighVerts G d).toFinset ⊆
          (G.vertices.filter fun v => decide (d < degreeNat G v)).toFinset := by
        intro u hu
        rw [List.mem_toFinset] at hu ⊢
        obtain ⟨huV, hwAny⟩ := List.mem_filter.mp hu
        obtain ⟨w, hwV, hrem⟩ := List.any_eq_true.mp hwAny
        have hrem' := (remAdjBool_iff G hnd hLcl huV hwV).mp hrem
        refine List.mem_filter.mpr ⟨huV, decide_eq_true_eq.mpr ?_⟩
        rw [degreeNat_eq_degree G ⟨u, huV⟩]
        by_contra hle
        have hdeg : G.induced.degree ⟨u, huV⟩ = d := by have := hmin ⟨u, huV⟩; omega
        exact hrem'.2 (closedNbhd G.induced ⟨u, huV⟩)
          (Finset.mem_image.mpr ⟨⟨u, huV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩, rfl⟩)
          ⟨Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G.induced _ _).mpr hrem'.1)⟩
      have hlen_le : (activeHighVerts G d).length ≤
          (G.vertices.filter fun v => decide (d < degreeNat G v)).length := by
        simp_rw [activeHighVerts_def] at hsub ⊢
        rw [← List.toFinset_card_of_nodup (hnd.filter _),
          ← List.toFinset_card_of_nodup (hnd.filter _)]
        exact Finset.card_le_card hsub
      have hrem_v : (ucevsRemGraph G d).distinctVertices.length = (activeHighVerts G d).length := by
        simp_rw [ucevsRemGraph_def]
        rw [Graph.length_distinctVertices]
        exact List.toFinset_card_of_nodup (hnd.filter _)
      omega
    have ht_le : t * (d + 1) ≤ 2 * k := by
      have hmul : (k_rem / (d + 1)) * (d + 1) ≤ k_rem := Nat.div_mul_le_self k_rem (d + 1)
      have hdk_lt : d < k := by omega
      have hkr_le : k_rem ≤ k := Nat.sub_le _ _
      have ht_eq : t = k_rem / (d + 1) + 1 := rfl
      rw [ht_eq]
      nlinarith
    omega

/-- **Quadratic vertex bound for `UCIVS`**: `(ucivsKernelRaw x).1` has at most
`max (2 * k ^ 2 + k) 3` vertices (hence `≤ 2 * k ^ 2 + k` whenever `k ≥ 1`). -/
theorem ucivsKernelRaw_verts_le (x : Graph × ℕ) :
    (ucivsKernelRaw x).1.distinctVertices.length ≤ max (2 * x.2 * x.2 + x.2) 3 := by
  rcases x with ⟨G_in, k⟩
  rw [ucivsKernelRaw_def]
  dsimp only
  set G := normalizeGraph G_in
  have hnd : G.vertices.Nodup := by
    rw [show G = normalizeGraph G_in from rfl, normalizeGraph_vertices]; exact List.nodup_range
  have hK2 : graphK2.distinctVertices.length = 2 := by
    rw [Graph.length_distinctVertices]; decide
  have hP3 : graphP3.distinctVertices.length = 3 := by
    rw [Graph.length_distinctVertices]; decide
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · rw [hK2]; omega
  · rw [hP3]; omega
  · rw [Graph.length_distinctVertices, List.toFinset_card_of_nodup hnd]
    have h2k : 2 * k ≤ max (2 * k * k + k) 3 := by
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := by omega
        have : k ≤ 2 * k * k := by nlinarith
        omega
    omega
  · rw [hK2]; omega
  · rw [hP3]; omega
  · rw [hP3]; omega
  · rw [hK2]; omega
  · rw [hP3]; omega
  · rw [hP3]; omega
  · rw [hK2]; omega
  · rw [distinctVertices_length_disjointUnionCliques]
    set d := minDegNat G
    set t := k / (d + 1) + 1
    have hne : G.vertices ≠ [] := fun h => by rw [h] at h3; simp at h3
    obtain ⟨hmin, v₀, hv₀⟩ := minDegNat_spec G hnd hne
    have hno : ∀ v : {x // x ∈ G.vertices}, ∃ w, G.induced.Adj v w := fun v => by
      by_contra hn; push Not at hn; exact h1 ((hasIsolatedBool_eq_true_iff G).mpr ⟨v, hn⟩)
    have hd1 : 1 ≤ d := minDegNat_pos_of_no_isolated hno hv₀
    have hbad' : ¬ (k < (G.vertices.filter fun v => decide (d < degreeNat G v)).length) ∧
        (G.vertices.all fun v =>
          decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at h6
      cases ha : G.vertices.all (fun v =>
          decide (degreeNat G v ≠ d) || isClosedNbhdCliqueBool G v) with
      | true => exact ⟨h6.1, rfl⟩
      | false => exact absurd ha h6.2
    have hLcl : ∀ v : {x // x ∈ G.vertices}, G.induced.degree v = d →
        G.induced.IsNClique (d + 1) (closedNbhd G.induced v) := by
      intro v hdv
      have ha := List.all_eq_true.mp hbad'.2 v.1 v.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq] at ha
      rcases ha with hne' | hcl
      · rw [degreeNat_eq_degree G v] at hne'; exact absurd hdv hne'
      · rw [← hdv]; exact (isClosedNbhdCliqueBool_iff G v.2).mp hcl
    have hU_le : (Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
        d < G.induced.degree v).card ≤ k := by
      have h1' := list_sum_map_eq_finset_sum hnd (fun v => decide (d < degreeNat G v)) (fun _ => 1)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const,
        decide_eq_true_eq] at h1'
      have heq : (G.vertices.filter fun v => decide (d < degreeNat G v)).length =
          (Finset.univ.filter fun v : {x // x ∈ G.vertices} => d < G.induced.degree v).card := by
        rw [h1']; congr 1; ext v; simp [degreeNat_eq_degree G v]
      omega
    have hCL_le : cliqueFamilyCost (forcedCliques G.induced d) ≤ k := by
      rw [← forcedCost_eq_cliqueFamilyCost G hnd hLcl]
      simp only [decide_eq_true_eq] at h9
      omega
    have hcore_le := ucivs_core_card_le hd1 (by omega : d < k) hmin hU_le hCL_le
    dsimp only at hcore_le
    obtain ⟨isoCore⟩ := inducedSubgraphList_core_iso G d
    have hsub_len : (inducedSubgraphList G (ucivsCoreVerts G d)).distinctVertices.length =
        (Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
          d < G.induced.degree v ∨ ∃ u ∈ closedNbhd G.induced v, d < G.induced.degree u).card := by
      rw [← Fintype.card_coe]
      have h1' : (inducedSubgraphList G (ucivsCoreVerts G d)).distinctVertices.length =
          Fintype.card {v // v ∈ (inducedSubgraphList G (ucivsCoreVerts G d)).vertices} := by
        rw [Fintype.card_congr (inducedSubgraphList G (ucivsCoreVerts G d)).vertexEquiv.symm,
          Fintype.card_fin]
      rw [h1']
      exact Fintype.card_congr isoCore.toEquiv
    have ht_le : t * (d + 1) ≤ 2 * k := by
      have hmul : (k / (d + 1)) * (d + 1) ≤ k := Nat.div_mul_le_self k (d + 1)
      have hdk_lt : d < k := by omega
      have ht_eq : t = k / (d + 1) + 1 := rfl
      rw [ht_eq]
      nlinarith
    have hk_le : k ≤ 2 * k * k := by
      have hk1 : 1 ≤ k := by omega
      nlinarith
    omega

end Papers.arxiv_2404_10023
